"""Top-level `bikeshed2lean` SpecCompiler orchestrating Pass 1 discovery, Pass 2 code generation, manifests, and `--check`."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
import difflib
import heapq
import json
from pathlib import Path
import re
import sys
from typing import Any

from bikeshed import lean as bs_lean
from bikeshed.h.tree import Element
from bikeshed.metadata.parsers import LeanImport

from .codegen import (
    AssertInfo,
    ImperativeCompiler,
    _infer_declarative_subject_type,
    _infer_params_from_toks,
    _resolve_plain_type_phrase,
    _resolve_sym_as_lean_type,
    _resolve_this_slot,
    compile_assert_prop,
    compile_declarative_definition,
    compile_state_machine_algorithm,
    format_def_body,
    try_lower_collect_while,
)
from .dom import (
    CompileError,
    LoadedSpec,
    ScopedUnit,
    Tok,
    check_html_reflection_parity,
    clean_ws,
    collect_opted_in_units,
    dfn_names,
    dfn_old_ids,
    direct_children,
    el_attr,
    el_has_attr,
    el_has_lean_attr,
    el_line,
    el_text,
    extract_data_lean_attrs,
    find_all,
    is_ignored,
    load_spec,
    sanitize_ident,
    tokenize_inline,
)
from .expr import ExprCompiler
from .grammar import GrammarCompiler
from .lake import (
    BEGIN_DEPS_MARKER,
    END_DEPS_MARKER,
    check_lake_manifest_coherence,
    discover_lake_manifests,
    resolve_lakefile_path,
    update_lakefile_text,
)
from .sets import (
    LookupTableMeta,
    compile_alias,
    compile_const,
    compile_enum,
    compile_lookup_table,
    compile_set,
    compile_set_family,
    compile_struct,
    compile_sum,
    compile_type_invariant,
    compile_unit,
    emit_refinement_struct,
    find_invariant_subject,
    infer_field_spec,
    infer_lookup_table_meta,
    parse_sum_ctors,
)
from .stmt import ImperativeParser, Stmt
from .theorems import (
    CompiledTheorem,
    build_comparator_config,
    compile_theorems,
    render_challenge_lean,
)
from .symbols import (
    CtorSpec,
    FieldSpec,
    ParamSpec,
    Symbol,
    SymbolRegistry,
    explicit_params,
    extract_text_typeclasses,
    format_fn_type,
    init_text_tc_env,
    is_proof_param,
    make_symbol_from_dfn,
    parse_lean_params,
    uint_bound,
)


def _is_param_dfn(dfn: Element) -> bool:
    if el_has_lean_attr(dfn):
        return False
    only = dfn.hasOnlyChild()
    return only is not None and only.tag == "var"


def _dfn_list(el: Element, ignored: frozenset[str]) -> list[Element]:
    return [
        d
        for d in find_all(el, "dfn", ignored, stop_tags=frozenset({"ol", "ul", "dl", "table"}))
        if not _is_param_dfn(d)
    ]


@dataclass
class _AlgoEntry:
    """Pass-1 record for a non-manual algorithm, predicate, or state machine."""

    sym: Symbol
    header_p: Element
    dfn_el: Element
    container_el: Element
    ol_el: Element | None
    inline_toks: list[Tok] | None
    unit: ScopedUnit
    line: int
    explicit_params: bool
    explicit_effect: bool
    explicit_ret: bool
    explicit_ctx_params: bool
    state_type: str | None
    parsed_stmts: list[Stmt] | None = None


class SpecCompiler:
    """Two-pass spec-agnostic Bikeshed -> Lean 4 compiler."""

    def __init__(
        self,
        source_path: Path | None = None,
        *,
        content: str | None = None,
        source_name: str = "<string>",
        import_manifests: list[Path] | None = None,
        extra_text_macros: list[tuple[str, str]] | None = None,
        output_path: Path | None = None,
        include_prelude_module: bool | None = None,
        lakefile_path: Path | None = None,
        auto_discover_manifests: bool = True,
        env: Mapping[str, str] | None = None,
    ) -> None:
        self.source_path = source_path
        self.loaded: LoadedSpec = load_spec(
            source_path,
            content=content,
            source_name=source_name,
            extra_text_macros=extra_text_macros,
        )
        md = self.loaded.spec.md
        self.namespace: str | None = md.leanNamespace
        self.aliasing: str | None = (md.leanAliasing or "").strip() or None
        self.lean_root: str = md.leanRoot
        self.lean_root_dir: Path | None = (
            (self.source_path.parent / self.lean_root).resolve() if self.source_path is not None else None
        )
        self.lean_imports: list[LeanImport] = list(md.leanImports)
        self.module: str | None = bs_lean.derivedLeanModule(self.namespace)
        resolved_output = output_path.resolve() if output_path is not None else None
        if resolved_output is None and self.lean_root_dir is not None and self.namespace:
            resolved_output = (
                self.lean_root_dir / Path(*self.namespace.split(".")) / "Generated.lean"
            ).resolve()
        self.output_path: Path | None = resolved_output
        self.lakefile_path: Path | None = resolve_lakefile_path(
            resolved_output, lakefile_path, lean_root_dir=self.lean_root_dir
        )
        has_prelude = (
            include_prelude_module
            if include_prelude_module is not None
            else (resolved_output is not None and (resolved_output.parent / "Prelude.lean").is_file())
        )
        self.imports: list[str] = list(
            dict.fromkeys(
                [
                    "Bikeshed2Lean",
                    *(imp.module for imp in self.lean_imports),
                    *([f"{self.namespace}.Prelude"] if (self.namespace and has_prelude) else []),
                ]
            )
        )
        self.source_name = self.loaded.source_name
        self.ignored = self.loaded.ignored_classes

        discovered_manifests = (
            discover_lake_manifests(
                self.lean_imports,
                lakefile_path=self.lakefile_path,
                output_path=resolved_output,
                env=env,
            )
            if auto_discover_manifests
            else []
        )
        merged_manifests: list[Path] = []
        seen_mpaths: set[Path] = set()
        for mp in [*(import_manifests or []), *discovered_manifests]:
            rmp = mp.resolve()
            if rmp not in seen_mpaths:
                seen_mpaths.add(rmp)
                merged_manifests.append(rmp)
        self.import_manifests: list[Path] = merged_manifests

        self.reg = SymbolRegistry(self.loaded.shortname, self.namespace, self.source_name)
        self.reg.set_loaded_spec(self.loaded)
        self._loaded_manifests: list[dict[str, Any]] = []
        for mp in self.import_manifests:
            self._loaded_manifests.append(self.reg.load_manifest(mp))

        self.units: list[ScopedUnit] = collect_opted_in_units(
            self.loaded.root,
            self.ignored,
            invariant_class=self.loaded.invariant_class,
        )
        self.out_lines: list[str] = []
        self._blocks: list[list[str]] = []

        # Discovered structures for Pass 2
        self._struct_fields: dict[str, list[tuple[Element, Element]]] = {}  # struct_name -> [(p_el, dfn_el)]
        self._struct_els: dict[str, tuple[Element, Element, Symbol]] = {}
        self._sum_els: dict[str, tuple[Element, Element, Symbol]] = {}  # sum_name -> (p_el, dfn_el, sym)
        self._invariant_units: list[ScopedUnit] = []
        self._type_invariants: dict[str, tuple[Symbol, list[Element]]] = {}  # type_local_name -> (sym, [inv_el])
        self._all_dfn_p_map: dict[str, tuple[Element, Element]] = {}  # dfn_id -> (dfn_el, p_el)
        self._manual_sum_candidates: list[tuple[Symbol, Element, Element]] = []
        self._set_families: dict[str, list[tuple[Symbol, str, str]]] = {}  # family -> [(sym, ctor, elem_ty)]
        self._set_family_decls: dict[str, Symbol] = {}  # family -> family-declaration <dfn> Symbol
        self._set_family_deriving: dict[str, str] = {}
        self._grammar_comp = GrammarCompiler(self.reg, self.ignored, self.source_name)
        self._consumed_elements: set[int] = set()
        self._dfn_p_map: dict[str, Element] = {}
        self._lookup_tables: list[tuple[ScopedUnit, Element | None]] = []
        self._lookup_table_meta: dict[int, LookupTableMeta] = {}
        self._wrapper_type_els: list[tuple[Symbol, Element, Element]] = []
        self._potential_measure_ps: list[tuple[Symbol, Element, Element]] = []
        self._deferred_set_family_members: list[tuple[Symbol, Element, Element, ScopedUnit]] = []
        self._deferred_ctor_value_types: list[tuple[Symbol, Element, Element]] = []
        self._manual_slot_els: list[tuple[Symbol, Element, Element]] = []
        self._slot_inferred_types: dict[str, str] = {}
        self._inferred_state_types: dict[str, str] = {}
        self._ctx_origin_lines: dict[str, int] = {}
        self._algo_entries: list[_AlgoEntry] = []
        self._equality_algo_divs: dict[str, Element] = {}  # anon algo sym.id -> header <p>
        self._pred_dep_els: list[tuple[Symbol, Element]] = []
        self.compiled_theorems: list[CompiledTheorem] = []

    def close(self) -> None:
        self.loaded.spec.close()

    def _emit(self, line: str = "") -> None:
        self.out_lines.append(line)

    def _emit_block(self, lines: list[str]) -> None:
        if lines:
            self._blocks.append(list(lines))
            self._update_pred_deps_from_emitted(lines)

    def _update_pred_deps_from_emitted(self, lines: list[str]) -> None:
        """Replace heuristic HTML `pred_deps` with exact body-referenced `set`/`predicate`/`alias`/`lookup-table` deps."""
        def_re = re.compile(r"^(?:@\[[^\]]*\]\s*)*def\s+([A-Za-z_][A-Za-z0-9_'.]*)\b(.*)")
        known_preds: set[str] = set()
        for sym in self.reg.local_symbols.values():
            if sym.kind in ("set", "predicate", "alias", "lookup-table"):
                known_preds.add(sym.local_name)
        for sym in self.reg.by_lean_name.values():
            if sym.kind in ("set", "predicate", "alias", "lookup-table"):
                known_preds.add(self.reg.ref_for_lean(sym))

        idx = 0
        while idx < len(lines):
            m = def_re.match(lines[idx].strip())
            if not m:
                idx += 1
                continue
            nm = m.group(1)
            lsym = self.reg.by_local_name.get(nm)
            is_trackable = (
                (lsym is not None and lsym.kind in ("set", "predicate", "alias", "lookup-table"))
                or nm.endswith(".Invariant")
            )
            if not is_trackable:
                idx += 1
                continue
            # Collect RHS body text strictly AFTER `:=` (or after `=>` for pattern-matching `def`s)
            body_parts: list[str] = []
            seen_assign = ":=" in lines[idx]
            if seen_assign:
                body_parts.append(lines[idx].split(":=", 1)[1])
            j = idx + 1
            while j < len(lines) and lines[j].strip() != "" and (lines[j].startswith(" ") or lines[j].startswith("\t") or lines[j].startswith("|")):
                if seen_assign:
                    body_parts.append(lines[j])
                elif ":=" in lines[j]:
                    seen_assign = True
                    body_parts.append(lines[j].split(":=", 1)[1])
                elif lines[j].lstrip().startswith("|") and "=>" in lines[j]:
                    body_parts.append(lines[j].split("=>", 1)[1])
                j += 1
            body_text = "\n".join(body_parts)
            exact_deps: list[str] = []
            for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", body_text):
                if tok != nm and tok in known_preds and tok not in exact_deps:
                    exact_deps.append(tok)
            self.reg.pred_deps[nm] = exact_deps
            idx = j

    def _flush_blocks_topologically(self) -> None:
        """Emit collected top-level Lean blocks in dependency order, keeping document order as tie-breaker."""
        n = len(self._blocks)
        if n == 0:
            return
        decl_re = re.compile(
            r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:def|abbrev|structure|inductive|theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
        )
        beq_inst_re = re.compile(
            r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?instance\b[^:]*:\s*BEq\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
        )
        ident_re = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*)\b")

        block_defs: list[set[str]] = []
        name_to_owner: dict[str, int] = {}
        beq_owner: dict[str, int] = {}
        block_idents: list[set[str]] = []
        block_has_beq_op: list[bool] = []
        for i, blk in enumerate(self._blocks):
            defs_i: set[str] = set()
            idents_i: set[str] = set()
            has_beq_i = False
            for ln in blk:
                s = ln.strip()
                m = decl_re.match(s)
                if m:
                    nm = m.group(1)
                    defs_i.add(nm)
                    if nm not in name_to_owner:
                        name_to_owner[nm] = i
                    # Type/struct/inductive names may be referenced by bare head before `.`
                    if "." not in nm and nm not in name_to_owner:
                        name_to_owner[nm] = i
                m_beq = beq_inst_re.match(s)
                if m_beq:
                    bt = m_beq.group(1)
                    if self.namespace and bt.startswith(self.namespace + "."):
                        bt = bt[len(self.namespace) + 1 :]
                    beq_owner.setdefault(bt, i)
                if s and not s.startswith("/--") and not s.startswith("--"):
                    if "==" in s or "!=" in s or "BEq" in s:
                        has_beq_i = True
                    for tok in ident_re.findall(s):
                        idents_i.add(tok)
            block_defs.append(defs_i)
            block_idents.append(idents_i)
            block_has_beq_op.append(has_beq_i)

        # Build dependency edges `owner -> i` (owner must precede i)
        adj: list[list[int]] = [[] for _ in range(n)]
        indeg: list[int] = [0] * n
        deps_per_block: list[set[int]] = [set() for _ in range(n)]
        for i, blk in enumerate(self._blocks):
            deps_i: set[int] = set()
            for ln in blk:
                s = ln.strip()
                if not s or s.startswith("/--") or s.startswith("--"):
                    continue
                # Check dotted identifiers first (`Foo.bar`) and bare identifiers (`foo`)
                for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", s):
                    # Strip leading `self.namespace.` if present
                    cand = tok
                    if self.namespace and cand.startswith(self.namespace + "."):
                        cand = cand[len(self.namespace) + 1 :]
                    owner = name_to_owner.get(cand)
                    if owner is not None and owner != i and cand not in block_defs[i]:
                        deps_i.add(owner)
                    if "." in cand:
                        head = cand.split(".", 1)[0]
                        h_owner = name_to_owner.get(head)
                        if h_owner is not None and h_owner != i and head not in block_defs[i]:
                            deps_i.add(h_owner)
                for tok in ident_re.findall(s):
                    owner = name_to_owner.get(tok)
                    if owner is not None and owner != i and tok not in block_defs[i]:
                        deps_i.add(owner)
            deps_per_block[i] = deps_i

        # Ensure `instance : BEq <T>` precedes any later block (outside its own dependencies) that uses `==`/`!=` on `<T>`
        # or defines `instance : BEq <Outer>` for a struct referencing `<T>`.
        if beq_owner:
            def _ancestors(node: int) -> set[int]:
                seen_a: set[int] = set()
                stack_a = list(deps_per_block[node])
                while stack_a:
                    cur_a = stack_a.pop()
                    if cur_a not in seen_a:
                        seen_a.add(cur_a)
                        stack_a.extend(deps_per_block[cur_a])
                return seen_a

            for bt_name, beq_idx in beq_owner.items():
                anc = _ancestors(beq_idx)
                bt_owner = name_to_owner.get(bt_name)
                for j in range(n):
                    if j == beq_idx or j in anc or beq_idx in deps_per_block[j]:
                        continue
                    if not block_has_beq_op[j]:
                        continue
                    # Direct mention of `bt_name` OR transitive type dependency (e.g. outer struct with field of type `bt_name`).
                    mentions_bt = bt_name in block_idents[j] or (bt_owner is not None and bt_owner in _ancestors(j))
                    if mentions_bt:
                        deps_per_block[j].add(beq_idx)

        for i in range(n):
            for dep in sorted(deps_per_block[i]):
                adj[dep].append(i)
                indeg[i] += 1

        # Kahn's algorithm with min-heap on original document index for stable document-order tie-breaking
        heap: list[int] = [i for i in range(n) if indeg[i] == 0]
        heapq.heapify(heap)
        order: list[int] = []
        emitted = [False] * n
        while len(order) < n:
            if heap:
                u = heapq.heappop(heap)
            else:
                # Cycle fallback: emit earliest remaining block in document order
                u = next(i for i in range(n) if not emitted[i])
            if emitted[u]:
                continue
            emitted[u] = True
            order.append(u)
            for v in adj[u]:
                indeg[v] -= 1
                if indeg[v] == 0 and not emitted[v]:
                    heapq.heappush(heap, v)

        for idx in order:
            blk = self._blocks[idx]
            for ln in blk:
                self.out_lines.append(ln)
            if blk and blk[-1] != "":
                self.out_lines.append("")
        self._blocks.clear()

    def _validate_normative_imports(self) -> None:
        """Verify every declared `Lean-Import` spec appears in Bikeshed's normative references."""
        if not self.lean_imports:
            return
        norm_refs = self.loaded.spec.normativeRefs
        norm_keys: set[str] = set()
        norm_urls: set[str] = set()
        for key, entry in norm_refs.items():
            if key.strip():
                norm_keys.add(key.strip().lower())
            if entry.linkText.strip():
                norm_keys.add(entry.linkText.strip().lower())
            if entry.originalLinkText and entry.originalLinkText.strip():
                norm_keys.add(entry.originalLinkText.strip().lower())
            for raw_url in (entry.url, entry.currentURL, entry.snapshotURL):
                if raw_url and raw_url.strip():
                    norm_urls.add(raw_url.strip().split("#", 1)[0].rstrip("/"))

        for imp in self.lean_imports:
            pkg = imp.module.split(".", 1)[0]
            matched_manifests: list[dict[str, Any]] = []
            for mdata in self._loaded_manifests:
                m_ns = str(mdata.get("namespace") or "")
                m_mod = str(mdata.get("module") or "")
                if (
                    m_ns == imp.module
                    or m_ns.split(".", 1)[0] == pkg
                    or m_mod == imp.module
                    or m_mod.split(".", 1)[0] == pkg
                ):
                    matched_manifests.append(mdata)
                    continue
                syms = mdata.get("symbols") or {}
                if isinstance(syms, dict) and any(
                    str(sd.get("lean_name") or "").startswith((f"{imp.module}.", f"{pkg}."))
                    for sd in syms.values()
                    if isinstance(sd, dict)
                ):
                    matched_manifests.append(mdata)

            cand_specs: set[str] = set()
            cand_urls: set[str] = set()
            if matched_manifests:
                for mdata in matched_manifests:
                    sp = str(mdata.get("spec") or "").strip().lower()
                    if sp:
                        cand_specs.add(sp)
                    for bu in mdata.get("base_urls") or []:
                        if bu and str(bu).strip():
                            cand_urls.add(str(bu).strip().split("#", 1)[0].rstrip("/"))
            else:
                cand_specs.add(pkg.lower())

            if (cand_specs & norm_keys) or (cand_urls & norm_urls):
                continue

            spec_desc = ", ".join(sorted(cand_specs)) if cand_specs else pkg.lower()
            raise CompileError(
                f"Lean-Import '{imp.module}' (spec '{spec_desc}') is not cited as a normative reference in '{self.source_name}'. "
                "Add a normative citation (e.g. `[[!...]]`) or a normative link to that specification.",
                source=self.source_name,
            )

    def _has_normative_aliasing_note(self) -> bool:
        heading_levels = {"h2": 2, "h3": 3, "h4": 4, "h5": 5, "h6": 6}

        def walk(container: Element, parent_ignored: bool = False) -> bool:
            if is_ignored(container, self.ignored):
                return False
            if (
                not parent_ignored
                and el_has_attr(container, "data-lean-aliasing-note")
                and el_text(container, self.ignored).strip()
            ):
                return True
            heading_stack: list[tuple[int, bool]] = []
            for ch in container.children:
                if not isinstance(ch, Element):
                    continue
                lvl = heading_levels.get(ch.tag)
                if lvl is not None:
                    while heading_stack and heading_stack[-1][0] >= lvl:
                        heading_stack.pop()
                    base_ign = heading_stack[-1][1] if heading_stack else parent_ignored
                    if el_has_attr(ch, "data-lean-ignore"):
                        heading_stack.append((lvl, True))
                    elif base_ign and el_has_lean_attr(ch):
                        heading_stack.append((lvl, False))
                    cur_ign = heading_stack[-1][1] if heading_stack else parent_ignored
                    if (
                        not cur_ign
                        and not is_ignored(ch, self.ignored)
                        and el_has_attr(ch, "data-lean-aliasing-note")
                        and el_text(ch, self.ignored).strip()
                    ):
                        return True
                    continue
                cur_ign = heading_stack[-1][1] if heading_stack else parent_ignored
                if walk(ch, cur_ign):
                    return True
            return False

        return walk(self.loaded.root)

    def _validate_aliasing(self) -> None:
        if self.aliasing is None:
            raise CompileError(
                "Missing required 'Lean-Aliasing' metadata. Expected one of: "
                "alias-via-store, explicit-in-place-algorithms, no-aliasing.",
                source=self.source_name,
            )
        if self.aliasing == "alias-via-store":
            raise CompileError(
                "Lean-Aliasing: alias-via-store is not yet implemented (see ADR 0012).",
                source=self.source_name,
            )
        if self.aliasing == "no-aliasing":
            if not self._has_normative_aliasing_note():
                raise CompileError(
                    "Specs with 'Lean-Aliasing: no-aliasing' must contain at least one non-empty, "
                    "normative (non-ignored) element marked with 'lean-aliasing-note'.",
                    source=self.source_name,
                )
            for mdata in self._loaded_manifests:
                mspec = str(mdata.get("spec") or "<unknown>")
                if mdata.get("aliasing") == "alias-via-store":
                    raise CompileError(
                        f"Imported manifest '{mspec}' declares 'aliasing: alias-via-store', "
                        "which cannot be imported into a 'Lean-Aliasing: no-aliasing' spec.",
                        source=self.source_name,
                    )
                for sym_id, sym_dict in (mdata.get("symbols") or {}).items():
                    if isinstance(sym_dict, dict) and sym_dict.get("aliasing") == "alias-via-store":
                        raise CompileError(
                            f"Imported symbol '{mspec}#{sym_id}' declares 'aliasing: alias-via-store', "
                            "which cannot be imported into a 'Lean-Aliasing: no-aliasing' spec.",
                            source=self.source_name,
                        )

    def compile(self) -> tuple[str, dict[str, Any]]:
        self._validate_aliasing()
        self._validate_normative_imports()
        self._pass1_discover()
        self._emit_header()
        self._pass2_emit()
        self._flush_blocks_topologically()
        self._emit_footer()
        self.compiled_theorems = compile_theorems(
            self.loaded.root,
            self.reg,
            self.ignored,
            theorem_class=self.loaded.theorem_class,
            source_name=self.source_name,
            namespace=self.namespace,
        )
        lean_code = "\n".join(self.out_lines).rstrip() + "\n"
        manifest = self.reg.build_manifest(
            base_urls=self.loaded.base_urls,
            module=self.module,
            imports=self.imports,
            aliasing=self.aliasing,
        )
        check_html_reflection_parity(
            self.loaded.spec.serialize() or "",
            manifest,
            source_name=self.source_name,
            theorem_class=self.loaded.theorem_class,
        )
        return lean_code, manifest

    def default_output_paths(self) -> tuple[Path, Path, Path, Path]:
        """Derive default `(generated, manifest, challenge, comparator)` paths from `Lean-Root`, `Lean-Namespace`, and `Shortname`."""
        if self.lean_root_dir is None or self.source_path is None:
            raise CompileError(
                "`--output` is required when compiling from in-memory source.",
                source=self.source_name,
            )
        if not self.namespace:
            raise CompileError(
                "`--output` is required when `Lean-Namespace` metadata is not set.",
                source=self.source_name,
            )
        ns_path = Path(*self.namespace.split("."))
        shortname = self.loaded.shortname or self.source_path.stem
        return (
            self.lean_root_dir / ns_path / "Generated.lean",
            self.lean_root_dir / f"{shortname}.lean-manifest.json",
            self.lean_root_dir / ns_path / "Challenge.lean",
            self.lean_root_dir / "comparator.json",
        )

    def render_challenge(self, *, spec_module: str | None = None) -> str:
        """Render `<NS>/Challenge.lean` from compiled opted-in `.theorem` blocks."""
        if not self.namespace:
            raise CompileError(
                "`--challenge-out` requires `Lean-Namespace` metadata.",
                source=self.source_name,
            )
        return render_challenge_lean(
            self.compiled_theorems,
            namespace=self.namespace,
            source_name=self.source_name,
            spec_module=spec_module,
        )

    def build_comparator(self) -> dict[str, Any]:
        """Build `comparator.json` (`Lake.Check.Config`) from compiled opted-in `.theorem` blocks."""
        if not self.namespace:
            raise CompileError(
                "`--comparator-out` requires `Lean-Namespace` metadata.",
                source=self.source_name,
            )
        return build_comparator_config(self.compiled_theorems, namespace=self.namespace)

    def _emit_header(self) -> None:
        self._emit("module")
        self._emit()
        for imp in self.imports:
            self._emit(f"public import {imp}")
        if self.imports:
            self._emit()
        self._emit("/-!")
        self._emit("AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.")
        self._emit(f"Compiled mechanically by `bikeshed2lean.py` from `{self.source_name}`.")
        self._emit("-/")
        self._emit()
        self._emit("@[expose] public section")
        self._emit()
        if self.namespace:
            self._emit(f"namespace {self.namespace}")
            self._emit()
        self._emit("open Bikeshed2Lean")
        self._emit()

    def _emit_footer(self) -> None:
        if self.namespace:
            self._emit(f"end {self.namespace}")
            self._emit()
        self._emit("end")

    # --- Pass 1: Discover all opted-in symbols so forward references resolve ---

    def _container_kind(self, unit: ScopedUnit) -> str | None:
        el = unit.el
        explicit = el_attr(el, "data-lean-kind")
        if explicit:
            return explicit
        if el.tag == "div" and el_has_attr(el, "data-algorithm"):
            return unit.scope.kind or bs_lean.inferContainerKind(el, self.ignored)
        if el.tag in ("table", "dl", "ul"):
            return bs_lean.inferContainerKind(el, self.ignored) or unit.scope.kind
        return unit.scope.kind

    def _effective_kind(self, dfn: Element, unit: ScopedUnit, *, has_ol: bool = False) -> str:
        k = el_attr(dfn, "data-lean-kind") or el_attr(unit.el, "data-lean-kind") or unit.scope.kind
        if k:
            return k
        if el_has_attr(dfn, "data-lean-field"):
            return "field"
        if el_has_attr(dfn, "data-lean-manual"):
            return "type" if unit.scope.kind == "type" else "algorithm"
        if unit.el.tag == "div" and el_has_attr(unit.el, "data-algorithm"):
            return bs_lean.inferContainerKind(unit.el, self.ignored) or "algorithm"
        if has_ol or (unit.el.tag in ("h2", "h3", "h4", "h5", "h6") and el_has_attr(unit.el, "data-algorithm")):
            return "algorithm"
        p_el = unit.el if unit.el.tag == "p" else None
        inferred = bs_lean.inferDfnKind(dfn, p_el, hasOl=has_ol, informativeClasses=self.ignored)
        return inferred or "predicate"

    def _is_invariant_el(self, el: Element) -> bool:
        return bool(el.classes and self.loaded.invariant_class in el.classes)

    def _pass1_discover(self) -> None:
        # Index all `<dfn id=...>` inside `<p>` blocks (including non-Lean intermediate union concepts)
        for p_all in find_all(self.loaded.root, "p", self.ignored):
            for d_all in _dfn_list(p_all, self.ignored):
                fid = (d_all.get("id") or "").strip()
                if fid and fid not in self._all_dfn_p_map:
                    self._all_dfn_p_map[fid] = (d_all, p_all)

        prev_p: Element | None = None
        for unit in self.units:
            el = unit.el
            tag = el.tag
            if id(el) in self._consumed_elements:
                continue

            # 0. Normative `.invariant` block
            if self._is_invariant_el(el):
                self._invariant_units.append(unit)
                prev_p = None
                continue

            # 0b. Heading-hosted `<hN dfn>` / `<hN dfn algorithm>`
            if tag in ("h2", "h3", "h4", "h5", "h6") and el_has_attr(el, "data-dfn-type"):
                self._discover_heading_dfn(unit)
                prev_p = None
                continue

            # 1. Enum table / `<dl>` / `<ul>`
            u_kind = self._container_kind(unit)
            if tag in ("table", "dl", "ul") and u_kind == "enum":
                self._discover_enum(unit)
                prev_p = None
                continue

            # 1b. Struct `<dl lean-kind="struct" lean-name="...">`
            if tag == "dl" and u_kind == "struct":
                self._discover_struct_dl(unit)
                prev_p = None
                continue

            # 2. Lookup table (`<table>`)
            if tag == "table" and u_kind == "lookup-table":
                self._discover_lookup_table(unit, prev_p)
                prev_p = None
                continue

            # 3. `<div algorithm>` (with or without inner `<dfn>`)
            if tag == "div" and el_has_attr(el, "data-algorithm"):
                self._discover_algo_div(unit)
                prev_p = None
                continue

            # 4. Paragraph `<p>` (may define 1 or more `<dfn>`s, optionally followed by `<ol>`/`<ul>`)
            if tag == "p":
                self._discover_paragraph(unit)
                prev_p = el
                continue

            # 5. Opted-in `<dfn>`s directly inside `<ul>` / `<dl>` in an opt-out section (e.g. manual object slots)
            if tag in ("ul", "dl"):
                for d in find_all(el, "dfn", self.ignored, stop_tags=frozenset({"ol", "ul", "dl", "table"})):
                    if el_has_lean_attr(d):
                        host_p = d.parent if d.parent is not None else el
                        self._register_dfn_symbol(d, host_p, unit, has_ol=False, container_el=el)
                prev_p = None
                continue

            prev_p = None

        # Pass 1a0: Infer wrapper-type `refined_base` and nominal `SeqLike` element types from prose
        for wsym, wp_el, wd_el in self._wrapper_type_els:
            self._infer_wrapper_refined_base(wsym, wp_el, wd_el)
            self._infer_nominal_seq_elem_type(wsym, wp_el, wd_el)

        # Pass 1a0a: Infer constructors for manual sum types (`A <T> is a <V1>, ..., or a <Vk>.`)
        self._infer_manual_sum_ctors()

        # Pass 1a0b: Fallback set-family membership resolution (`is a(n) <set-family-ref>`) for forward/cross links
        for msym, mp_el, md_el, munit in self._deferred_set_family_members:
            if msym.member_of:
                continue
            fam = self._infer_set_family_member_of(mp_el, md_el)
            if fam:
                msym.member_of = fam
                ctor = msym.ctor or bs_lean.deriveLeanName(
                    msym.link_texts[0] if msym.link_texts else msym.local_name, "const"
                )
                elem_ty = el_attr(md_el, "data-lean-type") or el_attr(mp_el, "data-lean-type") or munit.scope.elem_type or "Char"
                self._set_families.setdefault(fam, []).append((msym, ctor, elem_ty))
                der = el_attr(md_el, "data-lean-deriving") or el_attr(mp_el, "data-lean-deriving")
                if der:
                    self._set_family_deriving[fam] = der

        # Pass 1a0c: Resolve lookup-table columns, symbols, types, and fallback values from `<th><a>`, prose, and cells
        for t_unit, t_prev_p in self._lookup_tables:
            t_el = t_unit.el
            meta = infer_lookup_table_meta(t_el, self.reg, self.ignored, self.source_name, self._dfn_p_map, t_prev_p)
            if meta.key_sym is not None:
                meta.key_sym.kind = "lookup-table"
                meta.key_sym.params = [ParamSpec(name="key", type=meta.key_type)]
                meta.key_sym.return_type = "Bool"
                meta.key_sym.type = f"{meta.key_type} → Bool"
            if meta.val_sym is not None:
                meta.val_sym.kind = "lookup-table"
                meta.val_sym.params = [ParamSpec(name="key", type=meta.key_type)]
                meta.val_sym.return_type = meta.val_type
                meta.val_sym.type = f"{meta.key_type} → {meta.val_type}"
            elif meta.key_sym is None:
                tname = el_attr(t_el, "data-lean-name")
                if tname:
                    tid = (t_el.get("id") or f"lean-lookup-{tname.lower()}").strip()
                    tsym = Symbol(
                        spec=self.loaded.shortname,
                        id=tid,
                        lean_name=bs_lean.qualifyLeanName(tname, self.namespace),
                        local_name=tname,
                        kind="lookup-table",
                        module=self.module,
                        link_texts=[tname],
                        params=[ParamSpec(name="key", type=meta.key_type)],
                        return_type=meta.val_type,
                        type=f"{meta.key_type} → {meta.val_type}",
                        data_lean_attrs=extract_data_lean_attrs(t_el),
                    )
                    self.reg.register(tsym, is_local=True)
                    meta.val_sym = tsym
            self._lookup_table_meta[id(t_el)] = meta

        # Pass 1a0d: Auto-detect grammar piece-count measure paragraphs (`The <dfn>...</dfn> of a <rule> is the number of ...`)
        if self._grammar_comp.order_added:
            for _, mp_el, md_el in self._potential_measure_ps:
                if self._grammar_comp.is_measure_paragraph(mp_el, md_el):
                    self._grammar_comp.register_measure_paragraph(mp_el, md_el)

        # Pass 1a: Parse prose sum-type alternatives now that all local & imported types are registered
        for p_el, d_el, ssym in self._sum_els.values():
            parse_sum_ctors(p_el, d_el, ssym, self.reg, self.ignored, self.source_name)

        # Pass 1a2: Resolve `.invariant` blocks to their subject `struct` or `sum` (compiled or manual)
        for inv_unit in self._invariant_units:
            subj = find_invariant_subject(inv_unit.el, self.reg, self.ignored)
            if subj is not None:
                entry = self._type_invariants.get(subj.local_name)
                if entry is None:
                    self._type_invariants[subj.local_name] = (subj, [inv_unit.el])
                else:
                    entry[1].append(inv_unit.el)
                subj.invariant_fn = f"{subj.local_name}.Invariant"
            elif inv_unit.scope.opted_in:
                raise CompileError(
                    f"Opted-in `.{self.loaded.invariant_class}` block does not reference a local `struct` or `sum` type: "
                    f"{clean_ws(el_text(inv_unit.el, self.ignored))[:100]!r}",
                    source=self.source_name,
                    line=el_line(inv_unit.el),
                )

        # Pass 1a8: Infer `value_type` for constructor `<dfn lean-ctor="...">` followed by `optionally with a(n) <type-ref>`
        for csym, cp_el, cd_el in self._deferred_ctor_value_types:
            if csym.value_type:
                continue
            inferred_vt = self._infer_ctor_value_type(csym, cp_el, cd_el)
            if inferred_vt:
                csym.value_type = inferred_vt

        # Pass 1a8b: Infer types for manual object-slot `const` definitions (e.g. `<li><dfn lean-manual="r0">record</dfn>: a <a>record</a>.`)
        self._infer_slot_types()

        # Pass 1a9: Infer `state_type` for algorithms associated with a local struct `<dl>` or bare struct fields
        self._infer_state_types()

        # Pass 1b0: Infer `params` for algorithms, predicates, state machines, and Web IDL setters
        self._infer_algo_params()

        # Pass 1b1: Infer `effect` (`except`/`parse`/`option`/`mut-pos`/`mut-self`/`pure`) via call-graph fixpoint
        self._infer_effects()

        # Pass 1b2: Infer `error_type` for `parse`, `state-machine`, and `except` algorithms (with transitive call propagation)
        self._infer_error_types()

        # Pass 1b3: Infer `return_type` from header prose, effects, and `<ol>` return statements (via fixpoint)
        self._infer_return_types()

        # Pass 1b4: Propagate `context_params` across ALL algorithms, state machines, setters, and grammar rules
        self._propagate_all_context_params()

        # Pass 1b5: Pre-register leading `Assert:` proof parameters on regular `<ol>` algorithms so forward callers see them
        for ent in self._algo_entries:
            sym = ent.sym
            if ent.ol_el is None or sym.kind == "state-machine" or sym.effect == "state-machine":
                continue
            if sym.kind not in ("algorithm", "predicate"):
                continue
            imp_p = ImperativeParser(self.reg, self.ignored, self.source_name, active_error_type=sym.error_type)
            try:
                ol_stmts = imp_p.parse_ol(ent.ol_el)
            except CompileError:
                continue
            lead_asserts = []
            for st in ol_stmts:
                if st.kind == "assert":
                    lead_asserts.append(st)
                else:
                    break
            if not lead_asserts:
                continue
            a_env: dict[str, str] = {}
            for p in sym.params:
                if not p.implicit and not p.instance and not is_proof_param(p):
                    a_env[p.name] = p.name
                    a_env[f"_ty_{p.name}"] = p.type
            ec_tmp = ExprCompiler(self.reg, self.source_name)
            existing_val_ps = [p for p in sym.params if not is_proof_param(p)]
            existing_proof_ps = [p for p in sym.params if is_proof_param(p)]
            existing_proof_norm = {p.type.replace(" ", "") for p in existing_proof_ps}
            new_proof_ps: list[ParamSpec] = []
            used_pnames = {p.name for p in sym.params}
            for idx_a, st_a in enumerate(lead_asserts):
                info = compile_assert_prop(st_a.data["toks"], a_env, ec_tmp, self.reg, st_a.line, self.source_name)
                if info.prop.replace(" ", "") not in existing_proof_norm:
                    pnm = "precondition" if len(lead_asserts) == 1 else f"precondition{idx_a + 1}"
                    if pnm in used_pnames:
                        pnm = f"precondition{idx_a + 1}"
                    used_pnames.add(pnm)
                    new_proof_ps.append(ParamSpec(name=pnm, type=info.prop))
                    existing_proof_norm.add(info.prop.replace(" ", ""))
            sym.params = existing_val_ps + existing_proof_ps + new_proof_ps

        # Pass 1c: Initial set/predicate deps (later refined to exact Lean-body deps in `_update_pred_deps_from_emitted`)
        for psym, pel in self._pred_dep_els:
            deps: list[str] = []
            for a_el in find_all(pel, "a", self.ignored):
                href = a_el.get("href") or ""
                rs = self.reg.resolve_href(href)
                if rs is not None and rs.kind in ("set", "predicate") and not rs.refined_type:
                    dep_nm = self.reg.ref_for_lean(rs)
                    if dep_nm != psym.local_name and dep_nm not in deps:
                        deps.append(dep_nm)
            if deps:
                self.reg.record_pred_deps(psym.local_name, deps)

    def _discover_heading_dfn(self, unit: ScopedUnit) -> None:
        h_el = unit.el
        if el_has_attr(h_el, "data-algorithm"):
            header_p: Element | None = None
            ol_el: Element | None = None
            for nxt in unit.following:
                if nxt.tag == "ol":
                    ol_el = nxt
                    break
                if nxt.tag == "p":
                    header_p = nxt
            self._register_dfn_symbol(
                h_el,
                header_p if header_p is not None else h_el,
                unit,
                has_ol=ol_el is not None,
                container_el=h_el,
                ol_el=ol_el,
            )
            return
        self._register_dfn_symbol(h_el, h_el, unit, has_ol=False, container_el=h_el)

    def _discover_struct_dl(self, unit: ScopedUnit) -> None:
        dl = unit.el
        line = el_line(dl)
        struct_name = el_attr(dl, "data-lean-name")
        if not struct_name:
            raise CompileError('`lean-kind=struct` `<dl>` requires `lean-name="..."`.', source=self.source_name, line=line)
        struct_id = (dl.get("id") or f"lean-struct-{struct_name.lower()}").strip()
        ssym = Symbol(
            spec=self.loaded.shortname,
            id=struct_id,
            lean_name=bs_lean.qualifyLeanName(struct_name, self.namespace),
            local_name=struct_name,
            kind="struct",
            module=self.module,
            link_texts=[struct_name],
            type="Type",
            data_lean_attrs=extract_data_lean_attrs(dl),
        )
        self.reg.register(ssym, is_local=True)

        pending_dts: list[Element] = []
        for ch in dl.children:
            if not isinstance(ch, Element):
                continue
            if ch.tag == "dt":
                pending_dts.append(ch)
            elif ch.tag == "dd":
                for dt in pending_dts:
                    for d in find_all(dt, "dfn", self.ignored):
                        if el_has_attr(d, "data-lean-ignore"):
                            continue
                        names = dfn_names(d, self.ignored)
                        primary = names[0] if names else clean_ws(el_text(d, self.ignored))
                        field_nm = el_attr(d, "data-lean-field") or bs_lean.deriveLeanName(primary, "const")
                        frag = (d.get("id") or "").strip()
                        if frag:
                            fsym = make_symbol_from_dfn(
                                d,
                                spec=self.loaded.shortname,
                                namespace=self.namespace,
                                module=self.module,
                                kind="field",
                                local_name=f"{struct_name}.{sanitize_ident(field_nm)}",
                                link_texts=names,
                                old_ids=dfn_old_ids(d),
                                type=el_attr(d, "data-lean-type") or "",
                                return_type=el_attr(d, "data-lean-type") or "",
                            )
                            fsym.member_of = struct_name
                            fsym.field_name = sanitize_ident(field_nm)
                            self.reg.register(fsym, is_local=True)
                        self._struct_fields.setdefault(struct_name, []).append((ch, d))
                pending_dts = []

    def _discover_enum(self, unit: ScopedUnit) -> None:
        el = unit.el
        line = el_line(el)
        enum_name = el_attr(el, "data-lean-name")
        if not enum_name:
            raise CompileError("`lean-kind=enum` container requires `lean-name=\"...\"`.", source=self.source_name, line=line)
        dfns = find_all(el, "dfn", self.ignored)
        ctors: list[CtorSpec] = []
        for d in dfns:
            names = dfn_names(d, self.ignored)
            primary = names[0] if names else clean_ws(el_text(d, self.ignored))
            ctor = el_attr(d, "data-lean-ctor") or bs_lean.deriveLeanName(primary, "const")
            frag = (d.get("id") or "").strip()
            ctors.append(CtorSpec(spec_id=frag, text=primary, ctor=ctor, rank=None))
            if frag:
                csym = make_symbol_from_dfn(
                    d,
                    spec=self.loaded.shortname,
                    namespace=self.namespace,
                    module=self.module,
                    kind="enum",
                    local_name=f"{enum_name}.{ctor}",
                    link_texts=names,
                    old_ids=dfn_old_ids(d),
                    return_type=enum_name,
                    type=enum_name,
                )
                csym.member_of = enum_name
                csym.ctor = ctor
                self.reg.register(csym, is_local=True)
        enum_id = (el.get("id") or f"lean-enum-{enum_name.lower()}").strip()
        esym = Symbol(
            spec=self.loaded.shortname,
            id=enum_id,
            lean_name=bs_lean.qualifyLeanName(enum_name, self.namespace),
            local_name=enum_name,
            kind="enum",
            module=self.module,
            link_texts=[enum_name],
            ctors=ctors,
            type="Type",
            data_lean_attrs=extract_data_lean_attrs(el),
        )
        self.reg.register(esym, is_local=True)

    def _discover_lookup_table(self, unit: ScopedUnit, prev_p: Element | None) -> None:
        self._lookup_tables.append((unit, prev_p))

    def _discover_algo_div(self, unit: ScopedUnit) -> None:
        div = unit.el
        line = el_line(div)
        header_ps: list[Element] = []
        for ch in div.children:
            if not isinstance(ch, Element):
                continue
            if ch.tag == "p" and not (ch.classes and (ch.classes & self.ignored)):
                header_ps.append(ch)
            elif ch.tag in ("ol", "ul", "dl"):
                break
        dfns: list[Element] = []
        for hp in header_ps:
            dfns.extend(_dfn_list(hp, self.ignored))

        # Register state-machine `<dt><dfn>` state constructors in Pass 1 (named or anonymous) so transitions resolve anywhere.
        div_kind = self._container_kind(unit) or ""
        div_eff = el_attr(div, "data-lean-effect") or unit.scope.effect or ""
        if div_kind == "state-machine" or div_eff == "state-machine":
            self._discover_state_machine_ctors(div)

        if not dfns:
            # Anonymous `<div algorithm="..." lean-name="...">`
            if not el_has_lean_attr(div):
                return
            frag = (div.get("id") or sanitize_ident(el_attr(div, "data-algorithm") or f"algo-{line}")).strip()
            manual = el_attr(div, "data-lean-manual")
            kind = div_kind or "algorithm"
            effect = el_attr(div, "data-lean-effect") or unit.scope.effect or "pure"
            aliasing = (
                el_attr(div, "data-lean-aliasing") or unit.scope.aliasing
                if kind in ("algorithm", "predicate", "alias", "state-machine")
                else None
            )
            qual = el_attr(div, "data-lean-name") or (manual if manual else bs_lean.qualifyLeanName(sanitize_ident(frag), self.namespace))
            loc = qual[len(self.namespace) + 1 :] if (self.namespace and manual is None and qual.startswith(self.namespace + ".")) else qual.split(".")[-1]
            params_str = el_attr(div, "data-lean-params")
            ctx_str = el_attr(div, "data-lean-context-params") or unit.scope.context_params
            params = parse_lean_params(params_str) if params_str else []
            ctx_params = parse_lean_params(ctx_str) if ctx_str else []
            ret_ty = el_attr(div, "data-lean-ret") or ""
            sym = Symbol(
                spec=self.loaded.shortname,
                id=frag,
                lean_name=qual,
                local_name=loc,
                kind=kind,
                module=None if manual else self.module,
                link_texts=[el_attr(div, "data-algorithm") or frag],
                params=params,
                context_params=ctx_params,
                return_type=ret_ty,
                effect=effect,
                aliasing=aliasing,
                error_type=None,
                manual=manual,
                data_lean_attrs=extract_data_lean_attrs(div),
            )
            self.reg.register(sym, is_local=True)
            for cp in ctx_params:
                prev_ln = self._ctx_origin_lines.get(cp.name)
                if prev_ln is None or line < prev_ln:
                    self._ctx_origin_lines[cp.name] = line
            div_ols = direct_children(div, "ol", self.ignored)
            if manual is None and header_ps and self._looks_like_type_equality_header(header_ps[0]):
                self._equality_algo_divs[sym.id] = header_ps[0]
                if not sym.return_type:
                    sym.return_type = "Bool"
            if manual is None:
                inline_toks: list[Tok] | None = None
                if not div_ols and header_ps:
                    p_toks = tokenize_inline(header_ps[0], self.ignored)
                    p_txt = " ".join(t.val.lower() for t in p_toks if t.kind == "text")
                    if "steps are to" in p_txt:
                        inline_toks = ExprCompiler._toks_after_re(p_toks, r"\bsteps\s+are\s+to\b")
                self._algo_entries.append(
                    _AlgoEntry(
                        sym=sym,
                        header_p=header_ps[0] if header_ps else div,
                        dfn_el=div,
                        container_el=div,
                        ol_el=div_ols[0] if div_ols else None,
                        inline_toks=inline_toks,
                        unit=unit,
                        line=line,
                        explicit_params=bool(params_str),
                        explicit_effect=bool(el_attr(div, "data-lean-effect") or unit.scope.effect),
                        explicit_ret=bool(ret_ty),
                        explicit_ctx_params=bool(ctx_params),
                        state_type=el_attr(div, "data-lean-state-type"),
                    )
                )
            return

        div_ols = direct_children(div, "ol", self.ignored)
        for d in dfns:
            self._register_dfn_symbol(d, header_ps[0] if header_ps else div, unit, has_ol=bool(div_ols), container_el=div, ol_el=div_ols[0] if div_ols else None)

    def _discover_state_machine_ctors(self, div: Element) -> None:
        state_type = el_attr(div, "data-lean-state-type") or "MachineState"
        ctors: list[CtorSpec] = []
        for dl in find_all(div, "dl", self.ignored):
            for dt in direct_children(dl, "dt", self.ignored):
                for d in find_all(dt, "dfn", self.ignored):
                    names = dfn_names(d, self.ignored)
                    primary = names[0] if names else clean_ws(el_text(d, self.ignored))
                    ctor = (
                        el_attr(d, "data-lean-ctor")
                        or bs_lean.deriveSumCtorName(primary, "state")
                        or bs_lean.deriveLeanName(primary, "const")
                    )
                    frag = (d.get("id") or "").strip()
                    ctors.append(CtorSpec(spec_id=frag, text=primary, ctor=ctor, rank=None))
                    if frag:
                        csym = make_symbol_from_dfn(
                            d,
                            spec=self.loaded.shortname,
                            namespace=self.namespace,
                            module=self.module,
                            kind="enum",
                            local_name=f"{state_type}.{ctor}",
                            link_texts=names,
                            old_ids=dfn_old_ids(d),
                            return_type=state_type,
                            type=state_type,
                        )
                        csym.member_of = state_type
                        csym.ctor = ctor
                        self.reg.register(csym, is_local=True)
        if ctors and self.reg.find_by_type_name(state_type) is None:
            esym = Symbol(
                spec=self.loaded.shortname,
                id=f"sm-enum-{state_type.lower()}",
                lean_name=bs_lean.qualifyLeanName(state_type, self.namespace),
                local_name=state_type,
                kind="enum",
                module=self.module,
                link_texts=[state_type],
                ctors=ctors,
                type="Type",
            )
            self.reg.register(esym, is_local=True)

    def _discover_paragraph(self, unit: ScopedUnit) -> None:
        p = unit.el
        dfns = _dfn_list(p, self.ignored)
        if not dfns:
            return
        ol_el = unit.following[0] if (unit.following and unit.following[0].tag == "ol") else None
        for d in dfns:
            self._register_dfn_symbol(d, p, unit, has_ol=ol_el is not None, container_el=p, ol_el=ol_el)

    def _register_dfn_symbol(
        self,
        d: Element,
        p_el: Element,
        unit: ScopedUnit,
        *,
        has_ol: bool,
        container_el: Element,
        ol_el: Element | None = None,
    ) -> None:
        if el_has_attr(d, "data-lean-ignore"):
            return
        if not el_has_lean_attr(d):
            return

        kind = self._effective_kind(d, unit, has_ol=has_ol)
        manual = el_attr(d, "data-lean-manual")
        effect = el_attr(d, "data-lean-effect") or el_attr(container_el, "data-lean-effect") or unit.scope.effect or "pure"
        aliasing = (
            el_attr(d, "data-lean-aliasing") or el_attr(container_el, "data-lean-aliasing") or unit.scope.aliasing
            if kind in ("algorithm", "predicate", "alias", "state-machine")
            else None
        )
        params_str = (
            el_attr(d, "data-lean-params")
            or el_attr(container_el, "data-lean-params")
            or (unit.scope.params if kind == unit.scope.kind else None)
        )
        ctx_str = el_attr(d, "data-lean-context-params") or el_attr(container_el, "data-lean-context-params") or unit.scope.context_params
        ret_ty = el_attr(d, "data-lean-ret") or el_attr(container_el, "data-lean-ret") or ""
        if not ret_ty and kind == "predicate":
            ret_ty = "Bool"
        elem_fn = el_attr(d, "data-lean-elem-fn") or el_attr(container_el, "data-lean-elem-fn")
        list_helper = el_attr(d, "data-lean-list-helper") or el_attr(container_el, "data-lean-list-helper")

        params = parse_lean_params(params_str) if params_str else []
        ctx_params = parse_lean_params(ctx_str) if ctx_str else []
        fixed_len: int | None = None
        if kind == "type":
            m_flen = re.search(r"\blist\s+of\s+(\d+)\b", clean_ws(el_text(p_el, self.ignored)), flags=re.I)
            if m_flen:
                fixed_len = int(m_flen.group(1))

        sym = make_symbol_from_dfn(
            d,
            spec=self.loaded.shortname,
            namespace=self.namespace,
            module=self.module,
            kind=kind,
            link_texts=dfn_names(d, self.ignored),
            old_ids=dfn_old_ids(d),
            params=params,
            context_params=ctx_params,
            return_type=ret_ty,
            effect=effect,
            aliasing=aliasing,
            error_type=None,
            elem_fn=bs_lean.qualifyLeanName(elem_fn, self.namespace) if elem_fn else None,
            list_helper=bs_lean.qualifyLeanName(list_helper, self.namespace) if list_helper else None,
            fixed_len=fixed_len,
        )
        if sym.id:
            self._dfn_p_map[sym.id] = p_el
        sym_line = el_line(d) or el_line(p_el)
        for cp in ctx_params:
            prev_ln = self._ctx_origin_lines.get(cp.name)
            if prev_ln is None or sym_line < prev_ln:
                self._ctx_origin_lines[cp.name] = sym_line
        if sym.refined_type and not sym.value_type:
            sym.value_type = bs_lean.qualifyLeanName(sym.refined_type, self.namespace)
        if sym.ctor and not sym.value_type and p_el.tag == "p":
            self._deferred_ctor_value_types.append((sym, p_el, d))
        if manual is not None and kind == "const" and not sym.type:
            self._manual_slot_els.append((sym, p_el, d))
        if sym.refined_type and not sym.refined_base and params:
            sl_m, _ = extract_text_typeclasses(params)
            exp_p = explicit_params(params)
            if exp_p and exp_p[-1].type in sl_m:
                sym.refined_base = "String"
            elif exp_p and exp_p[-1].type:
                sym.refined_base = exp_p[-1].type
            else:
                sym.refined_base = "String"
        if manual is not None and kind == "type" and sym.member_of and sym.member_of == self.namespace:
            # Bikeshed derives `data-lean-member-of` from `Ns.Type` when `lean-ctor` is set; drop namespace-only parent.
            sym.member_of = None
        if manual is not None and kind == "type" and not sym.refined_type:
            self._wrapper_type_els.append((sym, p_el, d))
        if manual is not None and kind in ("type", "sum") and not sym.refined_type and p_el.tag == "p":
            self._manual_sum_candidates.append((sym, p_el, d))
        if manual is None and kind in ("set", "predicate"):
            self._pred_dep_els.append((sym, p_el))
        st_ty = (
            el_attr(d, "data-lean-state-type")
            or el_attr(container_el, "data-lean-state-type")
            or el_attr(unit.el, "data-lean-state-type")
        )
        explicit_eff = bool(el_attr(d, "data-lean-effect") or el_attr(container_el, "data-lean-effect") or unit.scope.effect)
        explicit_ret = bool(el_attr(d, "data-lean-ret") or el_attr(container_el, "data-lean-ret"))
        if manual is None and kind in ("algorithm", "predicate", "state-machine"):
            self._algo_entries.append(
                _AlgoEntry(
                    sym=sym,
                    header_p=p_el,
                    dfn_el=d,
                    container_el=container_el,
                    ol_el=ol_el,
                    inline_toks=None,
                    unit=unit,
                    line=sym_line,
                    explicit_params=bool(params_str),
                    explicit_effect=explicit_eff,
                    explicit_ret=explicit_ret,
                    explicit_ctx_params=bool(ctx_params),
                    state_type=st_ty,
                )
            )
        if manual is None and p_el.tag == "p" and kind in ("predicate", "grammar"):
            self._potential_measure_ps.append((sym, p_el, d))

        # Sum type root registration (`lean-kind="sum"` without derived `member_of`)
        if kind == "sum" and manual is None and not sym.member_of:
            self._sum_els[sym.local_name] = (p_el, d, sym)

        # Struct field registration
        if el_has_attr(d, "data-lean-field") or kind == "field":
            member_of = sym.member_of
            if not member_of:
                # Try matching `data-dfn-for` against registered local structs
                for df in sym.dfn_for:
                    cand = next((sname for sname, (_, _, ssym) in self._struct_els.items() if df.lower() in [lt.lower() for lt in ssym.link_texts] or df.lower() == sname.lower()), None)
                    if cand:
                        member_of = cand
                        break
            if not member_of:
                raise CompileError(
                    f"Struct field `<dfn id={sym.id}>` could not resolve its parent struct (use `for=\"<struct>\"`).",
                    source=self.source_name,
                    line=el_line(d),
                )
            sym.member_of = member_of
            sym.field_name = sanitize_ident(
                el_attr(d, "data-lean-field")
                or bs_lean.deriveLeanName(sym.link_texts[0] if sym.link_texts else "field", "const")
            )
            sym.kind = "struct"
            self._struct_fields.setdefault(member_of, []).append((p_el, d))
            self.reg.register(sym, is_local=True)
            return

        if kind == "struct" and manual is None:
            self._struct_els[sym.local_name] = (p_el, d, sym)
            self._struct_fields.setdefault(sym.local_name, [])

        if kind == "set-family" and not sym.member_of and manual is None:
            sym.type = "Type"
            self._set_family_decls[sym.local_name] = sym
            der = el_attr(d, "data-lean-deriving") or el_attr(p_el, "data-lean-deriving")
            if der:
                self._set_family_deriving[sym.local_name] = der

        if kind in ("set", "set-family") and sym.member_of and manual is None:
            ctor = sym.ctor or bs_lean.deriveLeanName(sym.link_texts[0] if sym.link_texts else sym.local_name, "const")
            elem_ty = el_attr(d, "data-lean-type") or el_attr(p_el, "data-lean-type") or unit.scope.elem_type or "Char"
            self._set_families.setdefault(sym.member_of, []).append((sym, ctor, elem_ty))
            der = el_attr(d, "data-lean-deriving") or el_attr(p_el, "data-lean-deriving")
            if der:
                self._set_family_deriving[sym.member_of] = der
        elif kind == "set" and not sym.member_of and manual is None:
            self._deferred_set_family_members.append((sym, p_el, d, unit))

        if kind == "grammar" and manual is None:
            # Collect following `<ul>` and trailing `any optionally...` `<p>` siblings
            tail: list[Element] = []
            for nxt in unit.following:
                if nxt.tag == "p" and _dfn_list(nxt, self.ignored):
                    break
                if nxt.tag in ("div", "ol", "table"):
                    break
                if nxt.tag == "p":
                    ptxt = clean_ws(el_text(nxt, self.ignored)).lower()
                    if ptxt.startswith("any optionally"):
                        tail.append(nxt)
                        self._consumed_elements.add(id(nxt))
                    break
                tail.append(nxt)
                self._consumed_elements.add(id(nxt))
            self._grammar_comp.add_rule(sym, p_el, d, tail, scope_ctx_params=unit.scope.context_params)

        self.reg.register(sym, is_local=True)

    def _infer_ctor_value_type(self, sym: Symbol, p_el: Element, dfn_el: Element) -> str | None:
        """Infer `Option <T>` `value_type` for a constructor `<dfn>` followed by `optionally with a(n) <type-ref>`."""
        line = el_line(dfn_el) or el_line(p_el)
        toks = tokenize_inline(p_el, self.ignored)
        dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn" and t.meta.get("id") == sym.id), -1)
        if dfn_idx < 0:
            return None
        after = toks[dfn_idx + 1 :]
        if (
            len(after) >= 2
            and after[0].kind == "text"
            and re.match(r"^optionally\s+with\s+an?$", after[0].val.strip(), flags=re.I)
            and after[1].kind == "ref"
        ):
            rsym = self.reg.resolve_tok(after[1], line, required=False)
            if rsym is not None:
                if rsym.refined_type:
                    return f"Option {self.reg.ref_for_lean_refined(rsym)}"
                if rsym.value_type:
                    return f"Option {rsym.value_type}"
                if rsym.kind in ("type", "struct", "enum", "sum", "set-family"):
                    return f"Option {self.reg.ref_for_lean(rsym)}"
        return None

    def _infer_wrapper_refined_base(self, sym: Symbol, p_el: Element, dfn_el: Element) -> None:
        """Infer `sym.refined_base` for manual wrapper types from `is a(n) [non-empty] <refined-type-ref>` prose."""
        if sym.refined_base:
            return
        line = el_line(dfn_el) or el_line(p_el)
        toks = tokenize_inline(p_el, self.ignored)
        dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn" and t.meta.get("id") == sym.id), -1)
        after = toks[dfn_idx + 1 :] if dfn_idx >= 0 else toks
        # Slice to first sentence boundary
        sent1: list[Any] = []
        for t in after:
            if t.kind == "text" and re.search(r"\.(?:\s|$)", t.val):
                pre = re.split(r"\.(?:\s+|$)", t.val, maxsplit=1)[0].strip()
                if pre:
                    sent1.append(t)
                break
            sent1.append(t)
        seen_copula = False
        for t in sent1:
            if t.kind == "text":
                if re.search(r"\bis\s+an?\b", t.val, flags=re.I):
                    seen_copula = True
            elif seen_copula and t.kind == "ref":
                rsym = self.reg.resolve_tok(t, line, required=False)
                if rsym is None or rsym.id == sym.id:
                    continue
                cand_ty: str | None = None
                if rsym.value_type and self.reg.find_refined_type(rsym.value_type) is not None:
                    cand_ty = rsym.value_type
                elif rsym.refined_type:
                    ns = rsym.lean_name.rsplit(".", 1)[0] if "." in rsym.lean_name else self.namespace
                    qual_rt = bs_lean.qualifyLeanName(rsym.refined_type, ns)
                    if self.reg.find_refined_type(qual_rt) is not None:
                        cand_ty = qual_rt
                if (
                    cand_ty
                    and sym.manual
                    and cand_ty != sym.manual
                    and cand_ty.split(".")[-1] != sym.manual.split(".")[-1]
                ):
                    sym.refined_base = cand_ty
                    self.reg.register_wrapper_type(sym)
                break

    def _infer_nominal_seq_elem_type(self, sym: Symbol, p_el: Element, dfn_el: Element) -> None:
        """Infer `unit_meta['seq_elem_type']` for manual nominal sequence types (`is a sequence of <type-ref>`)."""
        if not sym.manual or (sym.unit_meta and sym.unit_meta.get("seq_elem_type")):
            return
        m = sym.manual.strip()
        if (
            " " in m
            or m in ("String", "Char", "Bool", "Nat", "Int", "List", "Array", "ByteArray", "Prod", "Type", "Unit")
            or uint_bound(m) is not None
            or m in ("Int8", "Int16", "Int32", "Int64")
        ):
            return
        line = el_line(dfn_el) or el_line(p_el)
        toks = tokenize_inline(p_el, self.ignored)
        dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn" and t.meta.get("id") == sym.id), -1)
        after = toks[dfn_idx + 1 :] if dfn_idx >= 0 else toks
        # Slice to first sentence boundary
        sent1: list[Tok] = []
        for t in after:
            if t.kind == "text" and re.search(r"\.(?:\s|$)", t.val):
                pre = re.split(r"\.(?:\s+|$)", t.val, maxsplit=1)[0].strip()
                if pre:
                    sent1.append(Tok("text", pre))
                break
            sent1.append(t)
        for idx, t in enumerate(sent1):
            if (
                t.kind == "text"
                and re.search(r"\bis\s+an?\s+(?:finite\s+)?(?:ordered\s+)?sequence\s+of(?:\s+(?:the|a|an))?\s*$", t.val, flags=re.I)
                and idx + 1 < len(sent1)
                and sent1[idx + 1].kind == "ref"
            ):
                rsym = self.reg.resolve_tok(sent1[idx + 1], line, required=False)
                if rsym is not None and rsym.id != sym.id:
                    elem_ty = _resolve_sym_as_lean_type(rsym, self.reg)
                    if elem_ty and elem_ty != "Type":
                        sym.unit_meta = dict(sym.unit_meta or {})
                        sym.unit_meta["seq_elem_type"] = elem_ty
                break

    def _extract_union_refs(self, p_el: Element, dfn_id: str) -> list[Tok] | None:
        """Extract variant `<ref>` tokens from first-sentence disjoint-union prose `is [either] a(n) <R1>, ..., or a(n) <Rk>.`."""
        toks = tokenize_inline(p_el, self.ignored)
        dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn" and t.meta.get("id") == dfn_id), -1)
        if dfn_idx < 0:
            return None
        after = toks[dfn_idx + 1 :]
        # Slice to first sentence boundary
        sent1: list[Tok] = []
        for t in after:
            if t.kind == "text" and re.search(r"\.(?:\s|$)", t.val):
                pre = re.split(r"\.(?:\s+|$)", t.val, maxsplit=1)[0].strip()
                if pre:
                    sent1.append(Tok("text", pre))
                break
            sent1.append(t)
        if not sent1:
            return None
        if not (sent1[0].kind == "text" and re.match(r"^is\b", sent1[0].val.strip(), flags=re.I)):
            return None
        if any(t.kind in ("var", "code", "cp", "byte", "dfn") for t in sent1):
            return None
        refs: list[Tok] = []
        for idx, t in enumerate(sent1):
            if t.kind == "ref":
                refs.append(t)
            elif t.kind == "text":
                # Allow only copula/articles/disjunction punctuation between variant refs
                pat = r"^(?:is|either|an?|or|,|\s)*$" if idx == 0 else r"^(?:either|an?|or|,|\s)*$"
                if not re.match(pat, t.val.strip(), flags=re.I):
                    return None
        # Must contain `or` and at least 2 variant refs
        has_or = any(t.kind == "text" and re.search(r"\bor\b", t.val, flags=re.I) for t in sent1)
        if len(refs) < 2 or not has_or:
            return None
        return refs

    def _infer_manual_sum_ctors(self) -> None:
        """Infer `CtorSpec` list and variant mapping for manual sum types defined by disjoint-union prose."""
        for msym, mp_el, _ in self._manual_sum_candidates:
            if msym.ctors:
                continue
            top_refs = self._extract_union_refs(mp_el, msym.id)
            if not top_refs:
                continue
            parent_primary = msym.link_texts[0] if msym.link_texts else msym.local_name
            line = el_line(mp_el)

            leaves: list[tuple[Symbol, str]] = []
            visited: set[str] = {msym.id}
            ok = True

            def expand(ref_toks: list[Tok], cur_parent_primary: str) -> None:
                nonlocal ok
                for rt in ref_toks:
                    if not ok:
                        return
                    rsym = self.reg.resolve_tok(rt, line, required=False)
                    if rsym is not None and rsym.id != msym.id and rsym.kind in ("type", "const", "struct", "sum", "enum"):
                        leaves.append((rsym, cur_parent_primary))
                        continue
                    href = str(rt.meta.get("href") or "").strip()
                    if href.startswith("#"):
                        tid = href[1:]
                        if tid in visited:
                            ok = False
                            return
                        hit = self._all_dfn_p_map.get(tid)
                        if hit is not None:
                            sub_d, sub_p = hit
                            sub_refs = self._extract_union_refs(sub_p, tid)
                            if sub_refs:
                                visited.add(tid)
                                sub_names = dfn_names(sub_d, self.ignored)
                                sub_primary = sub_names[0] if sub_names else clean_ws(el_text(sub_d, self.ignored))
                                expand(sub_refs, sub_primary)
                                continue
                    ok = False
                    return

            expand(top_refs, parent_primary)
            if not ok or len(leaves) < 2:
                continue

            ctors: list[CtorSpec] = []
            for vsym, par_primary in leaves:
                leaf_primary = vsym.link_texts[0] if vsym.link_texts else vsym.local_name
                if vsym.ctor:
                    ctor_nm = vsym.ctor
                elif (
                    vsym.kind == "const"
                    and vsym.manual
                    and "." in vsym.manual
                    and vsym.manual.rsplit(".", 1)[0].split(".")[-1] == msym.local_name
                ):
                    ctor_nm = vsym.manual.rsplit(".", 1)[1]
                else:
                    ctor_nm = bs_lean.deriveSumCtorName(leaf_primary, par_primary)
                payload_ty: str | None = None if vsym.kind == "const" else self.reg.ref_for_lean(vsym)
                cspec = CtorSpec(spec_id=vsym.id, text=leaf_primary, ctor=ctor_nm, payload_type=payload_ty)
                ctors.append(cspec)
                self.reg.manual_sum_variants[vsym.id] = (msym, cspec)
            msym.ctors = ctors

    def _infer_set_family_member_of(self, p_el: Element, dfn_el: Element) -> str | None:
        """Infer set-family parent local name from `is a(n) <set-family-ref>` prose."""
        line = el_line(dfn_el) or el_line(p_el)
        toks = tokenize_inline(p_el, self.ignored)
        frag = (dfn_el.get("id") or "").strip()
        dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn" and (not frag or t.meta.get("id") == frag)), -1)
        after = toks[dfn_idx + 1 :] if dfn_idx >= 0 else toks
        seen_copula = False
        for t in after:
            if t.kind == "text":
                if re.search(r"\bis\s+an?\b", t.val, flags=re.I):
                    seen_copula = True
                elif seen_copula and t.val.strip():
                    break
            elif seen_copula and t.kind == "ref":
                rsym = self.reg.resolve_tok(t, line, required=False)
                if rsym is not None and rsym.kind == "set-family" and not rsym.member_of:
                    return rsym.local_name
                break
        return None

    def _collect_error_and_callees(
        self,
        stmts: list[Stmt],
        line: int,
    ) -> tuple[set[str], list[Symbol]]:
        """Walk `stmts` collecting direct error-enum type names and called `parse`/`state-machine` symbols."""
        err_types: set[str] = set()
        callees: list[Symbol] = []
        seen_callee_ids: set[str] = set()

        def scan_toks(toks: list[Any]) -> None:
            for t in toks:
                if getattr(t, "kind", None) == "ref":
                    rs = self.reg.resolve_tok(t, line, required=False)
                    if rs is not None and (rs.kind == "state-machine" or rs.effect in ("parse", "state-machine")):
                        if rs.id not in seen_callee_ids:
                            seen_callee_ids.add(rs.id)
                            callees.append(rs)

        def scan_cond(cond: Any) -> None:
            if not isinstance(cond, tuple) or len(cond) != 2:
                return
            tag_c, payload = cond
            if tag_c == "raw" and isinstance(payload, list):
                scan_toks(payload)
            elif tag_c in ("and", "or") and isinstance(payload, list):
                for sub in payload:
                    scan_cond(sub)

        def walk(ss: list[Stmt]) -> None:
            for st in ss:
                if st.kind == "record_error":
                    esym: Symbol | None = st.data.get("sym")
                    if esym is not None and esym.member_of:
                        parent = self.reg.find_by_type_name(esym.member_of)
                        err_types.add(self.reg.ref_for_lean(parent) if parent is not None else esym.member_of)
                elif st.kind == "call_stmt":
                    csym: Symbol | None = st.data.get("sym")
                    if csym is not None and (csym.kind == "state-machine" or csym.effect in ("parse", "state-machine")):
                        if csym.id not in seen_callee_ids:
                            seen_callee_ids.add(csym.id)
                            callees.append(csym)
                    scan_toks(st.data.get("toks", []))
                elif st.kind == "if":
                    scan_cond(st.data.get("cond"))
                    walk(st.data["then"])
                    walk(st.data["else"])
                elif st.kind in ("while", "foreach", "foreach_map"):
                    walk(st.data["body"])
                elif st.kind == "switch":
                    scan_toks(st.data.get("target", []))
                    for arm in st.data.get("arms", []):
                        walk(arm["body"])
                elif st.kind == "state_machine":
                    for case in st.data.get("cases", []):
                        walk(case["body"])
                else:
                    for v in st.data.values():
                        if isinstance(v, list):
                            scan_toks(v)

        walk(stmts)
        return err_types, callees

    def _infer_slot_types(self) -> None:
        """Infer struct/type targets for manual `const` object-slot definitions (e.g. `<dfn lean-manual="r0">record</dfn>: a <a>record</a>.`)."""
        for ssym, sp_el, sd_el in self._manual_slot_els:
            if ssym.id in self._slot_inferred_types:
                continue
            line = el_line(sd_el) or el_line(sp_el)
            toks = tokenize_inline(sp_el, self.ignored)
            dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn" and t.meta.get("id") == ssym.id), -1)
            if dfn_idx < 0:
                continue
            after = toks[dfn_idx + 1 :]
            if (
                len(after) >= 2
                and after[0].kind == "text"
                and re.match(r"^:?\s*(?:is\s+)?an?$", after[0].val.strip(), flags=re.I)
                and after[1].kind == "ref"
            ):
                rsym = self.reg.resolve_tok(after[1], line, required=False)
                if rsym is not None:
                    ty = _resolve_sym_as_lean_type(rsym, self.reg)
                    if ty:
                        self._slot_inferred_types[ssym.id] = ty

    def _infer_state_types(self) -> None:
        """Infer `state_type` for algorithms associated with a local `<dl>` struct or bare local struct fields."""
        for ent in self._algo_entries:
            if ent.state_type or ent.sym.kind == "state-machine":
                continue
            # 1. Heading-hosted `<hN dfn algorithm>` followed by a local struct `<dl>` before `<ol>`
            if ent.dfn_el.tag in ("h2", "h3", "h4", "h5", "h6"):
                for nxt in ent.unit.following:
                    if nxt is ent.ol_el or nxt.tag == "ol":
                        break
                    if nxt.tag == "dl":
                        dl_kind = el_attr(nxt, "data-lean-kind") or bs_lean.inferContainerKind(nxt, self.ignored)
                        dl_name = el_attr(nxt, "data-lean-name")
                        if dl_kind == "struct" and dl_name and dl_name in self._struct_fields:
                            ent.state_type = dl_name
                            self._inferred_state_types[ent.sym.id] = dl_name
                            break
                if ent.state_type:
                    continue

            # 2. Regular `<ol>` referencing bare fields of a unique local struct (not prefixed by `<obj>'s`)
            if ent.ol_el is not None and self._struct_fields:
                bare_structs: set[str] = set()
                for li in find_all(ent.ol_el, "li", self.ignored):
                    ps = direct_children(li, "p", self.ignored)
                    for item_el in (ps or [li]):
                        ptoks = tokenize_inline(item_el, self.ignored)
                        for idx_t, t in enumerate(ptoks):
                            if t.kind != "ref":
                                continue
                            prev_poss = (
                                idx_t > 0
                                and ptoks[idx_t - 1].kind == "text"
                                and ptoks[idx_t - 1].val.rstrip().endswith("'s")
                            )
                            if prev_poss:
                                continue
                            rsym = self.reg.resolve_tok(t, ent.line, required=False)
                            if (
                                rsym is not None
                                and rsym.field_name is not None
                                and rsym.member_of
                                and rsym.member_of in self._struct_fields
                            ):
                                bare_structs.add(rsym.member_of)
                if len(bare_structs) == 1:
                    sname = next(iter(bare_structs))
                    ent.state_type = sname
                    self._inferred_state_types[ent.sym.id] = sname

    def _infer_setter_params(self, ent: _AlgoEntry) -> list[ParamSpec]:
        """Infer `(slotVar : SlotType)` and `(newValue : String)` for `<var>`-less Web IDL setter algorithms."""
        tok_lists: list[list[Tok]] = []
        if ent.ol_el is not None:
            for li in find_all(ent.ol_el, "li", self.ignored):
                ps = direct_children(li, "p", self.ignored)
                for item_el in (ps or [li]):
                    tok_lists.append(tokenize_inline(item_el, self.ignored))
        elif ent.inline_toks is not None:
            tok_lists.append(ent.inline_toks)
        if not tok_lists:
            return []

        slot_params: list[ParamSpec] = []
        seen_slots: set[str] = set()
        uses_given_value = False
        for toks in tok_lists:
            for i_t, t in enumerate(toks):
                if t.kind == "text" and re.search(r"\bthe\s+given\s+value\b|\bgiven\s+value\b", t.val, flags=re.I):
                    uses_given_value = True
                sh = _resolve_this_slot(toks[i_t:], self.reg, ent.line)
                if sh is not None:
                    slot_var = sh[0]
                    if slot_var not in seen_slots:
                        seen_slots.add(slot_var)
                        slot_sym = self.reg.resolve_tok(toks[i_t + 2], ent.line, required=False)
                        slot_ty = ""
                        if slot_sym is not None:
                            slot_ty = (
                                self._slot_inferred_types.get(slot_sym.id)
                                or slot_sym.type
                                or slot_sym.return_type
                                or ""
                            )
                        if slot_ty:
                            slot_params.append(ParamSpec(name=slot_var, type=slot_ty))
        if not slot_params and not uses_given_value:
            return []
        if uses_given_value:
            slot_params.append(ParamSpec(name="newValue", type="String"))
        return slot_params

    def _infer_algo_params(self) -> None:
        """Pass 1b0: Infer `params` for forward-referenced algorithms, predicates, state machines, and setters."""
        for ent in self._algo_entries:
            sym = ent.sym
            if ent.explicit_params or sym.params:
                continue
            if sym.id in self._equality_algo_divs:
                eq_parsed = self._parse_type_equality_header(ent.header_p)
                if eq_parsed is not None:
                    eq_type_sym, _, eq_tail = eq_parsed
                    va, vb = self._extract_equality_vars(eq_tail)
                    sym.params = list(sym.context_params) + [
                        ParamSpec(name=sanitize_ident(va), type=eq_type_sym.local_name),
                        ParamSpec(name=sanitize_ident(vb), type=eq_type_sym.local_name),
                    ]
                    if not sym.return_type:
                        sym.return_type = "Bool"
                    continue
            toks = tokenize_inline(ent.header_p, self.ignored)
            inferred = _infer_params_from_toks(
                toks,
                self.reg,
                ent.line,
                state_type=ent.state_type,
                header_el=ent.header_p,
                ignored_classes=self.ignored,
            )
            if not inferred and (ent.ol_el is not None or ent.inline_toks is not None):
                inferred = self._infer_setter_params(ent)
            if inferred:
                sym.params = list(sym.context_params) + inferred
            elif sym.kind == "predicate":
                subj_ty = _infer_declarative_subject_type(toks, sym.id, self.reg, ent.line)
                if not subj_ty:
                    # Disjunctive predicate over typed constants (`<dfn>X</dfn> is <a>A</a> or <a>B</a>`)
                    dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn" and t.meta.get("id") == sym.id), -1)
                    if dfn_idx >= 0:
                        for t in toks[dfn_idx + 1 :]:
                            if t.kind == "ref":
                                rs = self.reg.resolve_tok(t, ent.line, required=False)
                                if rs is not None and (rs.type or rs.return_type or rs.member_of):
                                    subj_ty = rs.type or rs.return_type or rs.member_of
                                    break
                sym.params = list(sym.context_params) + [ParamSpec(name="value", type=subj_ty or "String")]
            elif sym.kind == "algorithm" and ent.ol_el is None and ent.inline_toks is None:
                subj_ty = _infer_declarative_subject_type(toks, sym.id, self.reg, ent.line)
                if subj_ty:
                    sym.params = list(sym.context_params) + [ParamSpec(name="input", type=subj_ty)]

    def _collect_all_called_syms(self, stmts: list[Stmt], line: int) -> list[Symbol]:
        """Collect all algorithm/predicate/state-machine symbols referenced across `stmts`."""
        out: list[Symbol] = []
        seen: set[str] = set()

        def add_sym(rs: Symbol | None) -> None:
            if rs is not None and rs.id not in seen:
                seen.add(rs.id)
                out.append(rs)

        def scan_toks(toks: list[Any]) -> None:
            for t in toks:
                if getattr(t, "kind", None) == "ref":
                    rs = self.reg.resolve_tok(t, line, required=False)
                    if rs is not None and rs.kind in ("algorithm", "predicate", "state-machine", "alias"):
                        add_sym(rs)

        def scan_cond(cond: Any) -> None:
            if not isinstance(cond, tuple) or len(cond) != 2:
                return
            tag_c, payload = cond
            if tag_c == "raw" and isinstance(payload, list):
                scan_toks(payload)
            elif tag_c in ("and", "or") and isinstance(payload, list):
                for sub in payload:
                    scan_cond(sub)

        def walk(ss: list[Stmt]) -> None:
            for st in ss:
                if st.kind == "call_stmt":
                    add_sym(st.data.get("sym"))
                    scan_toks(st.data.get("toks", []))
                elif st.kind == "if":
                    scan_cond(st.data.get("cond"))
                    walk(st.data["then"])
                    walk(st.data["else"])
                elif st.kind in ("while", "foreach", "foreach_map"):
                    walk(st.data["body"])
                elif st.kind == "switch":
                    scan_toks(st.data.get("target", []))
                    for arm in st.data.get("arms", []):
                        walk(arm["body"])
                elif st.kind == "state_machine":
                    for case in st.data.get("cases", []):
                        walk(case["body"])
                else:
                    for v in st.data.values():
                        if isinstance(v, list):
                            scan_toks(v)

        walk(stmts)
        return out

    def _parse_single_sentence_action(self, ent: _AlgoEntry) -> list[Stmt] | None:
        """If a `<p>`-only imperative algorithm has a single-sentence action clause (`To <dfn> ..., <stmt>.`), parse it."""
        if ent.ol_el is not None or ent.inline_toks is not None or ent.sym.kind != "algorithm":
            return None
        toks = tokenize_inline(ent.header_p, self.ignored)
        text_only = " ".join(t.val.lower() for t in toks if t.kind == "text")
        if not re.match(r"^to\b", text_only.strip()):
            return None
        if re.search(r"\b(?:return|replace|remove|increase|subtract|for\s+each)\b", text_only):
            return None
        dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn" and t.meta.get("id") == ent.sym.id), -1)
        if dfn_idx < 0:
            return None
        after_comma = ExprCompiler._toks_after_re(toks[dfn_idx + 1 :], r",")
        if not after_comma:
            return None
        sent1: list[Tok] = []
        for t in after_comma:
            if t.kind == "text" and "." in t.val:
                pre_dot = t.val.split(".", 1)[0].strip()
                if pre_dot:
                    sent1.append(Tok("text", pre_dot))
                break
            sent1.append(t)
        if not sent1:
            return None
        imp_p = ImperativeParser(self.reg, self.ignored, self.source_name, active_state_type=ent.state_type, infer_error_enum=True)
        try:
            return imp_p._parse_flat_toks(sent1, ent.line)
        except CompileError:
            return None

    def _analyze_effect_facts(self, ent: _AlgoEntry, stmts: list[Stmt]) -> dict[str, Any]:
        """Collect structural facts from `stmts` for Pass 1b1 `lean-effect` inference."""
        ctx_names = {p.name for p in ent.sym.context_params}
        exp_params = [
            p for p in ent.sym.params if not (p.implicit or p.instance) and not is_proof_param(p) and p.name not in ctx_names
        ]
        param_names = {p.name for p in exp_params}
        param_types = {p.name: p.type for p in exp_params}
        first_param = exp_params[0].name if exp_params else None
        last_param = exp_params[-1].name if len(exp_params) >= 2 else None

        has_throw = False
        has_record_error = False
        has_return_failure = False
        has_value_return = False
        advances_param_pos = False
        mutates_first_param = False
        local_let_vars: set[str] = set()
        aliases_of_first: set[str] = {first_param} if first_param else set()
        return_call_syms: list[Symbol] = []
        call_sites: list[tuple[Symbol, list[Tok]]] = []

        def tokens_mention_first(toks: list[Any]) -> bool:
            if not first_param:
                return False
            for i_t, t in enumerate(toks):
                if getattr(t, "kind", None) == "var" and sanitize_ident(t.val) in aliases_of_first:
                    return True
                sh = _resolve_this_slot(toks[i_t:], self.reg, ent.line)
                if sh is not None and sh[0] in aliases_of_first:
                    return True
            return False

        def call_passes_param_pos(toks: list[Any]) -> bool:
            vars_in_call = [sanitize_ident(t.val) for t in toks if getattr(t, "kind", None) == "var"]
            if not vars_in_call:
                return False
            pos_v = vars_in_call[-1]
            return pos_v in param_names and pos_v not in local_let_vars and param_types.get(pos_v) == "Nat"

        def walk(ss: list[Stmt]) -> None:
            nonlocal has_throw, has_record_error, has_return_failure, has_value_return
            nonlocal advances_param_pos, mutates_first_param
            for st in ss:
                if st.kind == "throw":
                    has_throw = True
                elif st.kind == "record_error":
                    has_record_error = True
                elif st.kind == "return_failure":
                    has_return_failure = True
                elif st.kind == "return":
                    expr_toks = st.data.get("expr") or []
                    if expr_toks:
                        has_value_return = True
                    for t in expr_toks:
                        if getattr(t, "kind", None) == "ref":
                            rs = self.reg.resolve_tok(t, ent.line, required=False)
                            if rs is not None and rs.kind in ("algorithm", "predicate", "state-machine"):
                                return_call_syms.append(rs)
                elif st.kind == "inc":
                    t_toks = st.data.get("target") or []
                    if len(t_toks) == 1 and getattr(t_toks[0], "kind", None) == "var":
                        v = sanitize_ident(t_toks[0].val)
                        if v == last_param and v not in local_let_vars and param_types.get(v) == "Nat":
                            advances_param_pos = True
                elif st.kind == "let":
                    lvars = st.data.get("vars") or []
                    etoks = st.data.get("expr") or []
                    for lv in lvars:
                        local_let_vars.add(sanitize_ident(lv))
                    lead_etoks = " ".join(
                        t.val.lower() for t in etoks if getattr(t, "kind", None) in ("text", "ref")
                    ).strip()
                    allocates_fresh = bool(
                        re.match(r"^(?:a\s+new|an\s+empty|a\s+clone\s+of|a\s+copy\s+of)\b", lead_etoks)
                    )
                    if len(lvars) == 1 and not allocates_fresh and tokens_mention_first(etoks):
                        aliases_of_first.add(sanitize_ident(lvars[0]))
                    for t in etoks:
                        if getattr(t, "kind", None) == "ref":
                            rs = self.reg.resolve_tok(t, ent.line, required=False)
                            if rs is not None and rs.kind in ("algorithm", "predicate", "state-machine"):
                                call_sites.append((rs, etoks))
                elif st.kind in ("set", "append", "prepend", "empty_list"):
                    if tokens_mention_first(st.data.get("target") or []):
                        mutates_first_param = True
                elif st.kind in ("remove_first", "remove_last", "remove_trim", "remove_all", "replace_at"):
                    tgt_raw = st.data.get("target")
                    if isinstance(tgt_raw, str) and sanitize_ident(tgt_raw) in aliases_of_first:
                        mutates_first_param = True
                    elif isinstance(tgt_raw, list) and tokens_mention_first(tgt_raw):
                        mutates_first_param = True
                elif st.kind == "call_stmt":
                    csym: Symbol | None = st.data.get("sym")
                    ctoks = st.data.get("toks") or []
                    if csym is not None:
                        call_sites.append((csym, ctoks))
                elif st.kind == "if":
                    walk(st.data["then"])
                    walk(st.data["else"])
                elif st.kind in ("while", "foreach", "foreach_map"):
                    walk(st.data["body"])
                elif st.kind == "switch":
                    for arm in st.data.get("arms", []):
                        walk(arm["body"])
                elif st.kind == "state_machine":
                    for case in st.data.get("cases", []):
                        walk(case["body"])

        walk(stmts)
        return {
            "has_throw": has_throw,
            "has_record_error": has_record_error,
            "has_return_failure": has_return_failure,
            "has_value_return": has_value_return,
            "advances_param_pos": advances_param_pos,
            "mutates_first_param": mutates_first_param,
            "aliases_of_first": aliases_of_first,
            "return_call_syms": return_call_syms,
            "call_sites": call_sites,
            "all_callees": self._collect_all_called_syms(stmts, ent.line),
            "param_names": param_names,
            "tokens_mention_first": tokens_mention_first,
            "call_passes_param_pos": call_passes_param_pos,
        }

    def _infer_effects(self) -> None:
        """Pass 1b1: Parse algorithm bodies and infer `lean-effect` via call-graph fixpoint."""
        facts_by_id: dict[str, dict[str, Any]] = {}
        for ent in self._algo_entries:
            stmts: list[Stmt] | None = None
            if ent.ol_el is not None:
                imp_p = ImperativeParser(
                    self.reg,
                    self.ignored,
                    self.source_name,
                    active_error_type=None,
                    active_state_type=ent.state_type,
                    infer_error_enum=True,
                )
                try:
                    stmts = imp_p.parse_ol(ent.ol_el)
                except CompileError:
                    stmts = None
            elif ent.inline_toks is not None:
                imp_p = ImperativeParser(
                    self.reg,
                    self.ignored,
                    self.source_name,
                    active_error_type=None,
                    active_state_type=ent.state_type,
                    infer_error_enum=True,
                )
                try:
                    stmts = imp_p._parse_flat_toks(ent.inline_toks, ent.line)
                except CompileError:
                    stmts = None
            elif not ent.explicit_effect:
                stmts = self._parse_single_sentence_action(ent)
            ent.parsed_stmts = stmts
            if stmts is not None:
                facts_by_id[ent.sym.id] = self._analyze_effect_facts(ent, stmts)

        changed = True
        while changed:
            changed = False
            for ent in self._algo_entries:
                if ent.explicit_effect or ent.sym.kind == "state-machine":
                    continue
                facts = facts_by_id.get(ent.sym.id)
                if facts is None:
                    continue
                all_callees: list[Symbol] = facts["all_callees"]
                calls_parse = any(c.effect == "parse" for c in all_callees)
                calls_sm = any(c.kind == "state-machine" or c.effect == "state-machine" for c in all_callees)
                returns_parse = any(c.effect == "parse" for c in facts["return_call_syms"])
                calls_mut_pos_on_param = any(
                    c.effect == "mut-pos" and facts["call_passes_param_pos"](ctoks)
                    for c, ctoks in facts["call_sites"]
                )
                calls_mut_self_on_first = any(
                    c.effect == "mut-self" and facts["tokens_mention_first"](ctoks)
                    for c, ctoks in facts["call_sites"]
                )

                if facts["has_throw"]:
                    new_eff = "except"
                elif facts["has_record_error"] or (calls_parse and (facts["has_return_failure"] or returns_parse)):
                    new_eff = "parse"
                elif facts["has_return_failure"]:
                    new_eff = "option"
                elif facts["advances_param_pos"] or calls_mut_pos_on_param:
                    new_eff = "mut-pos"
                elif (
                    not facts["has_value_return"]
                    and not ent.state_type
                    and not calls_sm
                    and (facts["mutates_first_param"] or calls_mut_self_on_first)
                ):
                    new_eff = "mut-self"
                else:
                    new_eff = "pure"

                if new_eff != ent.sym.effect:
                    ent.sym.effect = new_eff
                    changed = True

        for sym in self.reg.local_symbols.values():
            if sym.aliasing == "alias-via-store":
                raise CompileError(
                    "Lean-Aliasing: alias-via-store is not yet implemented (see ADR 0012).",
                    source=self.source_name,
                    line=el_line(self._dfn_p_map.get(sym.id)),
                )
        if self.aliasing == "explicit-in-place-algorithms":
            for ent in self._algo_entries:
                if ent.explicit_effect or ent.sym.kind == "state-machine":
                    continue
                facts = facts_by_id.get(ent.sym.id)
                if facts is None:
                    continue
                calls_mut_pos_on_param = any(
                    c.effect == "mut-pos" and facts["call_passes_param_pos"](ctoks)
                    for c, ctoks in facts["call_sites"]
                )
                calls_mut_self_on_first = any(
                    c.effect == "mut-self" and facts["tokens_mention_first"](ctoks)
                    for c, ctoks in facts["call_sites"]
                )
                if (
                    facts["mutates_first_param"]
                    or calls_mut_self_on_first
                    or facts["advances_param_pos"]
                    or calls_mut_pos_on_param
                ):
                    raise CompileError(
                        f"Algorithm '{ent.sym.local_name}' mutates a parameter in place under "
                        "'Lean-Aliasing: explicit-in-place-algorithms'; declare an explicit 'lean-effect'.",
                        source=self.source_name,
                        line=ent.line,
                    )
            for sym in self.reg.local_symbols.values():
                if sym.kind == "algorithm" and sym.effect == "mut-self" and sym.aliasing != "both":
                    raise CompileError(
                        f"Algorithm '{sym.local_name}' has effect 'mut-self' under "
                        "'Lean-Aliasing: explicit-in-place-algorithms' and must declare or inherit 'lean-aliasing=\"both\"'.",
                        source=self.source_name,
                        line=el_line(self._dfn_p_map.get(sym.id)),
                    )

    def _infer_error_types(self) -> None:
        """Pass 1b2: Infer `error_type` for `parse`, `state-machine`, and `except` algorithms, propagating across call edges."""
        call_edges: dict[str, tuple[Symbol, list[Symbol], int]] = {}
        for ent in self._algo_entries:
            sym = ent.sym
            is_parse_like = sym.kind == "state-machine" or sym.effect in ("parse", "state-machine")
            if not is_parse_like and sym.effect != "except":
                continue
            stmts = ent.parsed_stmts
            if stmts is None:
                continue
            line = ent.line
            if sym.effect == "except":
                thrown_ty = self._find_thrown_type(stmts, line)
                if thrown_ty:
                    sym.error_type = thrown_ty
                continue
            direct_errs, callees = self._collect_error_and_callees(stmts, line)
            if len(direct_errs) > 1:
                raise CompileError(
                    f"Algorithm '{sym.local_name}' references multiple distinct error enum types: {sorted(direct_errs)}.",
                    source=self.source_name,
                    line=line,
                )
            if len(direct_errs) == 1:
                sym.error_type = next(iter(direct_errs))
            elif callees:
                call_edges[sym.id] = (sym, callees, line)

        changed = True
        while changed:
            changed = False
            for sid, (sym, callees, line) in list(call_edges.items()):
                if sym.error_type is not None:
                    continue
                callee_errs = {c.error_type for c in callees if c.error_type is not None}
                if len(callee_errs) > 1:
                    raise CompileError(
                        f"Algorithm '{sym.local_name}' calls parsers with conflicting error types: {sorted(callee_errs)}.",
                        source=self.source_name,
                        line=line,
                    )
                if len(callee_errs) == 1:
                    sym.error_type = next(iter(callee_errs))
                    changed = True

    def _callee_ret_safe_for_caller(self, callee: Symbol, caller: Symbol) -> str | None:
        """Return `callee.return_type` if concrete or if all its implicit type vars are bound in `caller.params`."""
        ret = callee.return_type
        if not ret:
            return None
        caller_impl = {p.name for p in caller.params if p.implicit and p.name}
        for ip in callee.params:
            if ip.implicit and ip.name and ip.name not in caller_impl:
                if re.search(rf"\b{re.escape(ip.name)}\b", ret):
                    return None
        return ret

    def _infer_ret_from_header_phrase(self, toks: list[Tok], ent: _AlgoEntry) -> str | None:
        """Parse return type from `They return [failure or] <type>` / `if these steps return true` / declarative `return ...`."""
        text_only = " ".join(t.val.lower() for t in toks if t.kind == "text")
        if re.search(r"\bif\s+(?:the|these)(?:\s+following)?\s+steps\s+return\s+true\b", text_only):
            return "Bool"
        if re.match(r"^to\s+check\s+if\b", text_only.strip()):
            return "Bool"

        # Declarative `To <dfn> ... into a(n) <type-ref>, ...`
        dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn" and t.meta.get("id") == ent.sym.id), -1)
        if dfn_idx >= 0 and ent.ol_el is None and ent.inline_toks is None:
            after_dfn = toks[dfn_idx + 1 :]
            after_into = ExprCompiler._toks_after_re(after_dfn, r"\binto\s+an?\b")
            if after_into and after_into[0].kind == "ref":
                rs = self.reg.resolve_tok(after_into[0], ent.line, required=False)
                if rs is not None:
                    ty = _resolve_sym_as_lean_type(rs, self.reg)
                    if ty:
                        return ty

        # Sentence-level `They return ...` / `returns ...` / declarative `return ...`
        after_ret = ExprCompiler._toks_after_re(toks, r"\b(?:they\s+return|returns|return)\b")
        if not after_ret:
            return None
        # Slice to end of sentence
        sent: list[Tok] = []
        for t in after_ret:
            if t.kind == "text" and "." in t.val:
                pre_dot = t.val.split(".", 1)[0].strip()
                if pre_dot:
                    sent.append(Tok("text", pre_dot))
                break
            sent.append(t)
        if not sent:
            return None

        sent_txt = " ".join(t.val.lower() for t in sent if t.kind == "text").strip()
        sent_full = " ".join(t.val.lower() for t in sent if t.kind in ("text", "ref")).strip()

        # Single-sentence `return [the result of [running]] <callee-ref>` (for `<p>`-only algorithms).
        # Stop before clause heads or type-denoting refs (including refined-type/value-type predicates)
        # so `return a(n) <type-ref> whose/consisting ...` resolves via `_resolve_ret_type_slice` below.
        if ent.ol_el is None and ent.inline_toks is None:
            for t in sent:
                if t.kind == "text" and re.search(r"\b(?:whose|representing|consisting|that|which)\b", t.val, flags=re.I):
                    break
                if t.kind == "ref":
                    rs = self.reg.resolve_tok(t, ent.line, required=False)
                    if rs is None:
                        continue
                    if rs.refined_type or rs.value_type or rs.kind in ("type", "struct", "enum", "sum", "set-family"):
                        break
                    if rs.kind in ("algorithm", "predicate"):
                        safe_ret = self._callee_ret_safe_for_caller(rs, ent.sym)
                        if safe_ret:
                            return safe_ret
                        break

        # Strip leading `failure or` / `failure,`
        is_opt_null = bool(re.match(r"^null\s+or\b", sent_txt))
        cleaned_sent = list(sent)
        if cleaned_sent and cleaned_sent[0].kind == "text":
            v0 = re.sub(r"^(?:failure(?:\s*,\s*|\s+or\s+)|null\s+or\s+)", "", cleaned_sent[0].val.strip(), flags=re.I).strip()
            if v0:
                cleaned_sent[0] = Tok("text", v0)
            else:
                cleaned_sent.pop(0)

        cleaned_txt = " ".join(t.val.lower() for t in cleaned_sent if t.kind == "text").strip()
        cleaned_full = " ".join(t.val.lower() for t in cleaned_sent if t.kind in ("text", "ref")).strip()

        # `a [<a>tuple</a>|tuple] of <T1> and <T2>`
        if re.match(r"^an?\s+tuple\s+of\b", cleaned_full):
            after_of = ExprCompiler._toks_after_re(cleaned_sent, r"\bof\b")
            and_idx = next((i for i, t in enumerate(after_of) if t.kind == "text" and re.search(r"\band\b", t.val, flags=re.I)), -1)
            if and_idx >= 0:
                t_and = after_of[and_idx]
                m_and = re.search(r"\band\b", t_and.val, flags=re.I)
                assert m_and is not None
                lhs_t = after_of[:and_idx] + ([Tok("text", t_and.val[: m_and.start()].strip())] if t_and.val[: m_and.start()].strip() else [])
                rhs_t = ([Tok("text", t_and.val[m_and.end() :].strip())] if t_and.val[m_and.end() :].strip() else []) + after_of[and_idx + 1 :]
                ty1 = self._resolve_ret_type_slice(lhs_t, ent.line)
                ty2 = self._resolve_ret_type_slice(rhs_t, ent.line)
                if ty1 and ty2:
                    base = f"{ty1} × {ty2}"
                    return f"Option ({base})" if is_opt_null else base

        # Disjunctive return types (`an <a>opaque payload</a>, or an <a>empty payload</a>`)
        refs_in_ret = [t for t in cleaned_sent if t.kind == "ref"]
        if len(refs_in_ret) >= 2 and re.search(r"\bor\b", cleaned_txt):
            resolved_refs = [self.reg.resolve_tok(r, ent.line, required=False) for r in refs_in_ret]
            for rs in resolved_refs:
                if rs is not None and rs.member_of:
                    parent = self.reg.find_by_type_name(rs.member_of)
                    base = self.reg.ref_for_lean(parent) if parent is not None else rs.member_of
                    return f"Option {base}" if is_opt_null else base
            for rs in resolved_refs:
                if rs is not None and rs.kind == "const" and "." in rs.lean_name:
                    prefix = rs.lean_name.rsplit(".", 1)[0]
                    parent = self.reg.find_by_type_name(prefix)
                    if parent is not None and parent.kind in ("type", "struct", "sum", "enum"):
                        base = _resolve_sym_as_lean_type(parent, self.reg) or self.reg.ref_for_lean(parent)
                        return f"Option {base}" if is_opt_null else base

        # Stop before `whose` / `representing` / `consisting` to extract the head return type
        head_toks: list[Tok] = []
        for t in cleaned_sent:
            if t.kind == "text" and re.search(r"\b(?:whose|representing|consisting|that|which)\b", t.val, flags=re.I):
                pre = re.split(r"\b(?:whose|representing|consisting|that|which)\b", t.val, maxsplit=1, flags=re.I)[0].strip()
                if pre:
                    head_toks.append(Tok("text", pre))
                break
            head_toks.append(t)

        # Only resolve head type for explicit `They return ...` / `returns ...` or `return a(n) <type>` (avoid false positives on prose)
        if re.search(r"\b(?:they\s+return|returns)\b", text_only) or re.match(r"^an?\b", cleaned_txt):
            ty = self._resolve_ret_type_slice(head_toks, ent.line)
            if ty:
                return f"Option {ty}" if is_opt_null else ty
        return None

    def _resolve_ret_type_slice(self, toks: list[Tok], line: int) -> str | None:
        for t in toks:
            if t.kind == "ref":
                rs = self.reg.resolve_tok(t, line, required=False)
                if rs is not None:
                    ty = _resolve_sym_as_lean_type(rs, self.reg)
                    if ty:
                        return ty
        plain = " ".join(t.val for t in toks if t.kind == "text").strip()
        if plain:
            ty, _ = _resolve_plain_type_phrase(plain, self.reg, allow_parameterized=False)
            if ty:
                return ty
        return None

    def _infer_ret_from_stmts(self, ent: _AlgoEntry, stmts: list[Stmt]) -> str | None:
        """Infer return type from `<ol>` / inline `Return` statements when all returns agree on one concrete type."""
        local_tys: dict[str, str] = {}
        for p in ent.sym.params:
            if not (p.implicit or p.instance) and not is_proof_param(p) and p.type:
                local_tys[p.name] = p.type

        ret_types: list[str] = []
        has_any_return = False

        def infer_expr_ty(etoks: list[Tok]) -> str | None:
            if not etoks:
                return None
            txt_low = " ".join(t.val.lower() for t in etoks if t.kind == "text").strip(" .")
            if txt_low in ("true", "false") or re.match(r"^true\s+if\b.*\botherwise\s+false$", txt_low):
                return "Bool"
            if txt_low in ("the empty string", "an empty string"):
                return "String"
            if len(etoks) == 1:
                t0 = etoks[0]
                if t0.kind == "var":
                    return local_tys.get(sanitize_ident(t0.val))
                if t0.kind == "ref":
                    rs = self.reg.resolve_tok(t0, ent.line, required=False)
                    if rs is not None:
                        if rs.kind == "const" and (rs.type or rs.return_type):
                            return rs.type or rs.return_type
                        if rs.kind == "enum" and rs.member_of:
                            parent = self.reg.find_by_type_name(rs.member_of)
                            return self.reg.ref_for_lean(parent) if parent is not None else rs.member_of
                return None
            # `an empty <type-ref>` / `a new <type-ref>`
            if re.match(r"^an?\s+(?:empty|new)\b", txt_low):
                for t in etoks:
                    if t.kind == "ref":
                        rs = self.reg.resolve_tok(t, ent.line, required=False)
                        if rs is not None:
                            ty = _resolve_sym_as_lean_type(rs, self.reg)
                            if ty:
                                return ty
            # `the result of <callee>` / `the <callee> of ...` / `an instance of <var>'s <callee>`
            for t in etoks:
                if t.kind == "ref":
                    rs = self.reg.resolve_tok(t, ent.line, required=False)
                    if rs is not None and rs.kind in ("algorithm", "predicate"):
                        safe_ret = self._callee_ret_safe_for_caller(rs, ent.sym)
                        if safe_ret:
                            return safe_ret
            return None

        def walk(ss: list[Stmt]) -> None:
            nonlocal has_any_return
            for st in ss:
                if st.kind == "let":
                    lvars = st.data.get("vars", [])
                    if len(lvars) == 1:
                        lty = infer_expr_ty(st.data.get("expr", []))
                        if lty:
                            local_tys[sanitize_ident(lvars[0])] = lty
                elif st.kind == "return":
                    has_any_return = True
                    rty = infer_expr_ty(st.data.get("expr", []))
                    ret_types.append(rty or "")
                elif st.kind == "if":
                    walk(st.data["then"])
                    walk(st.data["else"])
                elif st.kind in ("while", "foreach", "foreach_map"):
                    walk(st.data["body"])
                elif st.kind == "switch":
                    for arm in st.data.get("arms", []):
                        walk(arm["body"])

        walk(stmts)
        if has_any_return and ret_types and all(rt for rt in ret_types) and len(set(ret_types)) == 1:
            return ret_types[0]
        return None

    def _infer_return_types(self) -> None:
        """Pass 1b3: Infer `return_type` from header prose, effect defaults, state-machine callers, and `<ol>` returns."""
        changed = True
        while changed:
            changed = False
            for ent in self._algo_entries:
                sym = ent.sym
                if ent.explicit_ret or sym.return_type or sym.kind not in ("algorithm", "predicate"):
                    continue
                if sym.kind == "predicate":
                    sym.return_type = "Bool"
                    changed = True
                    continue

                toks = tokenize_inline(ent.header_p, self.ignored)
                inferred = self._infer_ret_from_header_phrase(toks, ent)

                if not inferred and ent.parsed_stmts is not None:
                    # Check if this algorithm calls a `state-machine` (e.g. Web IDL setters returning `Struct × List Err`)
                    callees = self._collect_all_called_syms(ent.parsed_stmts, ent.line)
                    sm_callee = next(
                        (c for c in callees if (c.kind == "state-machine" or c.effect == "state-machine") and c.error_type),
                        None,
                    )
                    ctx_names = {p.name for p in sym.context_params}
                    non_ctx = [
                        p for p in sym.params if not (p.implicit or p.instance) and not is_proof_param(p) and p.name not in ctx_names
                    ]
                    if sm_callee is not None and non_ctx:
                        p0_struct = self.reg.find_by_type_name(non_ctx[0].type)
                        if p0_struct is not None and p0_struct.kind == "struct":
                            inferred = f"{non_ctx[0].type} × List {sm_callee.error_type}"

                if not inferred and ent.parsed_stmts is not None:
                    inferred = self._infer_ret_from_stmts(ent, ent.parsed_stmts)

                if not inferred:
                    ctx_names = {p.name for p in sym.context_params}
                    non_ctx = [
                        p for p in sym.params if not (p.implicit or p.instance) and not is_proof_param(p) and p.name not in ctx_names
                    ]
                    if sym.effect == "mut-self" and non_ctx:
                        inferred = non_ctx[0].type
                    elif sym.effect == "except" and non_ctx and ent.parsed_stmts is not None:
                        efacts = self._analyze_effect_facts(ent, ent.parsed_stmts)
                        if efacts["mutates_first_param"] and not efacts["has_value_return"]:
                            inferred = non_ctx[0].type
                    elif sym.effect == "mut-pos" and (ent.parsed_stmts is None or not any(st.kind == "return" for st in ent.parsed_stmts)):
                        inferred = "Unit"

                if inferred:
                    sym.return_type = inferred
                    changed = True

    def _propagate_all_context_params(self) -> None:
        """Pass 1b4: Propagate `context_params` across ALL algorithms, state machines, setters, and grammar rules."""
        self._grammar_comp.discover_implicit_ctx_params()
        for pname, ln in self._grammar_comp.ctx_origin_lines.items():
            prev_ln = self._ctx_origin_lines.get(pname)
            if prev_ln is None or ln < prev_ln:
                self._ctx_origin_lines[pname] = ln

        # Build dependency graph from symbols/grammar rules -> referenced symbols
        algo_callees: dict[str, list[Symbol]] = {}
        for ent in self._algo_entries:
            deps: list[Symbol] = []
            seen_ids: set[str] = set()
            if ent.parsed_stmts is not None:
                for cs in self._collect_all_called_syms(ent.parsed_stmts, ent.line):
                    if cs.id not in seen_ids:
                        seen_ids.add(cs.id)
                        deps.append(cs)
            else:
                toks = tokenize_inline(ent.header_p, self.ignored)
                dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn" and t.meta.get("id") == ent.sym.id), -1)
                for t in toks[dfn_idx + 1 :] if dfn_idx >= 0 else toks:
                    if t.kind == "ref":
                        rs = self.reg.resolve_tok(t, ent.line, required=False)
                        if rs is not None and rs.kind in ("algorithm", "predicate", "state-machine", "grammar") and rs.id not in seen_ids:
                            seen_ids.add(rs.id)
                            deps.append(rs)
            algo_callees[ent.sym.id] = deps

        gram_deps: dict[str, list[Symbol]] = {}
        for sid in self._grammar_comp.order_added:
            g_ent = self._grammar_comp.entries[sid]
            # Seed grammar symbol's `context_params` from its `direct_ctx_params` (including auto-discovered `Option <Struct>`)
            seen_g = {p.name for p in g_ent.sym.context_params}
            for p in g_ent.direct_ctx_params:
                if p.name not in seen_g:
                    g_ent.sym.context_params.append(p)
                    seen_g.add(p.name)
            deps = []
            seen_ids = set()
            for container in [g_ent.p_el, *g_ent.tail]:
                for a_el in find_all(container, "a", self.ignored):
                    href = a_el.get("href") or ""
                    rs = self.reg.resolve_href(href)
                    if rs is not None and rs.id != sid and rs.kind in ("grammar", "algorithm", "predicate", "state-machine") and rs.id not in seen_ids:
                        seen_ids.add(rs.id)
                        deps.append(rs)
            gram_deps[sid] = deps

        changed = True
        while changed:
            changed = False
            for ent in self._algo_entries:
                sym = ent.sym
                existing = {p.name for p in sym.context_params}
                for dep in algo_callees.get(sym.id, ()):
                    for cp in dep.context_params:
                        if cp.name not in existing:
                            sym.context_params.append(cp)
                            existing.add(cp.name)
                            changed = True
            for sid in self._grammar_comp.order_added:
                g_ent = self._grammar_comp.entries[sid]
                sym = g_ent.sym
                existing = {p.name for p in sym.context_params}
                for dep in gram_deps.get(sid, ()):
                    for cp in dep.context_params:
                        if cp.name not in existing:
                            sym.context_params.append(cp)
                            existing.add(cp.name)
                            changed = True

        # Deterministically order non-explicit propagated context params by first-introduction source line
        for ent in self._algo_entries:
            sym = ent.sym
            if not ent.explicit_ctx_params and len(sym.context_params) > 1:
                sym.context_params = [
                    p
                    for _, p in sorted(
                        enumerate(sym.context_params),
                        key=lambda pair: (self._ctx_origin_lines.get(pair[1].name, 10**9), pair[0]),
                    )
                ]
            if sym.context_params:
                existing_pnames = {p.name for p in sym.params}
                missing_ctx = [cp for cp in sym.context_params if cp.name not in existing_pnames]
                if missing_ctx:
                    sym.params = missing_ctx + list(sym.params)

        for sid in self._grammar_comp.order_added:
            g_ent = self._grammar_comp.entries[sid]
            if not g_ent.explicit_ctx_params and len(g_ent.sym.context_params) > 1:
                g_ent.sym.context_params = [
                    p
                    for _, p in sorted(
                        enumerate(g_ent.sym.context_params),
                        key=lambda pair: (self._ctx_origin_lines.get(pair[1].name, 10**9), pair[0]),
                    )
                ]
        self._grammar_comp.ctx_origin_lines.update(self._ctx_origin_lines)

    # --- Pass 2: Emit Lean 4 definitions in document order ---

    def _pass2_emit(self) -> None:
        emitted_families: set[str] = set()
        emitted_structs: set[str] = set()
        emitted_grammar = False

        # Pre-populate struct field specs so algorithms appearing before their associated `<dl lean-kind="struct">`
        # (e.g. heading-hosted `<hN dfn algorithm>`) already know every field's exact Lean type.
        struct_field_specs: dict[str, list[FieldSpec]] = {}
        for sname, fpairs in self._struct_fields.items():
            fspecs: list[FieldSpec] = []
            for fp, fd in fpairs:
                fs = infer_field_spec(fp, fd, sname, self.reg, self.ignored, self.source_name)
                fspecs.append(fs)
                fsym = self.reg.local_symbols.get(fs.spec_id)
                if fsym is not None:
                    fsym.type = fs.type
                    fsym.return_type = fs.type
            struct_field_specs[sname] = fspecs
            ssym_pre = self.reg.find_by_type_name(sname)
            if ssym_pre is not None:
                ssym_pre.fields = fspecs

        # Compile and queue all `<Type>.Invariant` blocks (both `sum` and `struct`) up front so
        # `reg.pred_deps` / `reg.inv_clause_deps` are populated before state machines and algorithms compile;
        # `_flush_blocks_topologically()` orders them AFTER all referenced helpers/grammars and BEFORE callers.
        # Emit sum invariants before struct invariants so nested `<Sum>.Invariant` refs resolve cleanly.
        ordered_invs = sorted(
            self._type_invariants.values(),
            key=lambda pair: (0 if pair[0].kind != "struct" else 1),
        )
        for inv_sym, inv_els in ordered_invs:
            self._emit_block(
                compile_type_invariant(
                    inv_els,
                    inv_sym,
                    self.reg,
                    self.ignored,
                    self.source_name,
                )
            )

        for unit in self.units:
            el = unit.el
            if id(el) in self._consumed_elements:
                continue
            if self._is_invariant_el(el):
                continue
            tag = el.tag
            u_kind = self._container_kind(unit)

            # 0b. Heading-hosted `<hN dfn>` / `<hN dfn algorithm>`
            if tag in ("h2", "h3", "h4", "h5", "h6") and el_has_attr(el, "data-dfn-type"):
                self._emit_heading_dfn(unit)
                continue

            # 1. Enum container (`<table>`, `<dl>`, `<ul>`)
            if tag in ("table", "dl", "ul") and u_kind == "enum":
                enum_name = el_attr(el, "data-lean-name")
                assert enum_name is not None
                esym = self.reg.find_by_type_name(enum_name)
                assert esym is not None and esym.ctors is not None
                spec_name_fn = el_attr(el, "data-lean-spec-name-fn")
                deriving = el_attr(el, "data-lean-deriving") or "DecidableEq, Repr"
                self._emit_block(compile_enum(el, enum_name, esym.ctors, spec_name_fn, deriving, self.source_name))
                continue

            # 1b. Struct `<dl lean-kind="struct" lean-name="...">`
            if tag == "dl" and u_kind == "struct":
                struct_name = el_attr(el, "data-lean-name")
                assert struct_name is not None
                if struct_name not in emitted_structs:
                    emitted_structs.add(struct_name)
                    field_specs = struct_field_specs.get(struct_name, [])
                    all_have_defaults = all(f.default is not None for f in field_specs)
                    default_der = "Repr, Inhabited" if all_have_defaults else "Repr"
                    der = el_attr(el, "data-lean-deriving") or default_der
                    self._emit_block(compile_struct(el, struct_name, field_specs, der, self.source_name))
                continue

            # 2. Lookup table (`<table>`)
            if tag == "table" and u_kind == "lookup-table":
                meta = self._lookup_table_meta[id(el)]
                self._emit_block(compile_lookup_table(el, meta, self.ignored, self.source_name, reg=self.reg))
                continue

            # 3. `<div algorithm>`
            if tag == "div" and el_has_attr(el, "data-algorithm"):
                self._emit_algo_div(unit)
                continue

            # 4. Paragraph `<p>`
            if tag == "p":
                dfns = _dfn_list(el, self.ignored)
                if not dfns:
                    if unit.scope.opted_in and not el_has_attr(el, "data-lean-ignore"):
                        self._try_emit_p_type_equality(el, unit)
                    continue

                for d in dfns:
                    if el_has_attr(d, "data-lean-ignore"):
                        continue
                    if not el_has_lean_attr(d):
                        continue
                    frag = (d.get("id") or "").strip()
                    sym = self.reg.local_symbols.get(frag)
                    if sym is None:
                        continue
                    if sym.manual is not None:
                        continue
                    if sym.kind == "type":
                        continue
                    if sym.kind == "lookup-table":
                        # Emitted when the accompanying `<table>` is processed
                        continue
                    if sym.field_name is not None:
                        # Emitted as part of its parent `struct`
                        continue
                    if sym.id in self._grammar_comp.measure_dfn_ids:
                        continue

                    if sym.kind == "const":
                        lines, _ = compile_const(el, d, sym, self.ignored, self.source_name)
                        self._emit_block(lines)
                    elif sym.kind == "set-family" and not sym.member_of:
                        # Family-type declaration `<dfn>`; `inductive` + `.contains` is emitted after its last member.
                        continue
                    elif sym.kind in ("set", "set-family"):
                        lines = compile_set(
                            el,
                            d,
                            sym,
                            self.reg,
                            self.ignored,
                            self.source_name,
                            scope_elem_type=unit.scope.elem_type,
                            scope_params=(unit.scope.params if unit.scope.kind == "set" else None),
                        )
                        if sym.refined_type:
                            lines.extend(emit_refinement_struct(sym, self.source_name, el_line(d) or el_line(el), reg=self.reg))
                        self._emit_block(lines)
                        # If this is the last member of a set-family, emit the `inductive` + `.contains` right after!
                        if sym.member_of and sym.member_of not in emitted_families:
                            members = self._set_families.get(sym.member_of, [])
                            if members and members[-1][0].id == sym.id:
                                emitted_families.add(sym.member_of)
                                fam_ty = members[0][2]
                                fam_der = self._set_family_deriving.get(sym.member_of, "DecidableEq, Repr")
                                fam_ctors = [CtorSpec(spec_id=ms.id, text=ms.link_texts[0] if ms.link_texts else mc, ctor=mc, pred=ms.lean_name) for ms, mc, _ in members]
                                decl_sym = self._set_family_decls.get(sym.member_of)
                                if decl_sym is not None:
                                    decl_sym.ctors = fam_ctors
                                    decl_sym.type = "Type"
                                else:
                                    fam_sym = Symbol(
                                        spec=self.loaded.shortname,
                                        id=f"lean-set-family-{sym.member_of.lower()}",
                                        lean_name=bs_lean.qualifyLeanName(sym.member_of, self.namespace),
                                        local_name=sym.member_of,
                                        kind="set-family",
                                        module=self.module,
                                        link_texts=[sym.member_of],
                                        ctors=fam_ctors,
                                        type="Type",
                                    )
                                    self.reg.register(fam_sym, is_local=True)
                                self._emit_block(compile_set_family(sym.member_of, [(ms, mc) for ms, mc, _ in members], fam_ty, fam_der, self.source_name))
                    elif sym.kind == "sum":
                        if sym.member_of:
                            # Variant constructor `<dfn>`; emitted as part of its parent sum root
                            continue
                        self._emit_block(compile_sum(el, d, sym, self.reg, self.ignored, self.source_name))
                    elif sym.kind == "struct":
                        if sym.local_name not in emitted_structs:
                            emitted_structs.add(sym.local_name)
                            field_specs = struct_field_specs.get(sym.local_name, [])
                            sym.fields = field_specs
                            all_have_defaults = all(f.default is not None for f in field_specs)
                            default_der = "Repr, Inhabited" if all_have_defaults else "Repr"
                            der = el_attr(d, "data-lean-deriving") or el_attr(el, "data-lean-deriving") or default_der
                            self._emit_block(compile_struct(d, sym.local_name, field_specs, der, self.source_name))
                    elif sym.kind == "unit":
                        self._emit_block(compile_unit(el, d, sym, self.reg, self.ignored, self.source_name))
                    elif sym.kind == "alias":
                        self._emit_block(compile_alias(el, d, sym, self.reg, self.ignored, self.source_name))
                    elif sym.kind == "grammar":
                        emitted_grammar = True
                    elif sym.kind in ("predicate", "algorithm"):
                        if unit.following and unit.following[0].tag == "ol":
                            ol = unit.following[0]
                            self._consumed_elements.add(id(ol))
                            self._emit_imperative_fn(el, d, ol, sym, unit)
                        else:
                            tail = [x for x in unit.following if x.tag == "ul"][:1]
                            for t_el in tail:
                                self._consumed_elements.add(id(t_el))
                            lines = compile_declarative_definition(el, d, sym, tail, self.reg, self.ignored, self.source_name)
                            if sym.refined_type:
                                lines.extend(emit_refinement_struct(sym, self.source_name, el_line(d) or el_line(el), reg=self.reg))
                            self._emit_block(lines)
                    else:
                        raise CompileError(f"Unsupported lean-kind '{sym.kind}' for '{sym.local_name}'.", source=self.source_name, line=el_line(d))
                continue

            # Fail-closed on unhandled top-level opted-in elements (e.g. stray `<ol>`, `<ul>`, `<table>`, `<dl>`)
            if unit.scope.opted_in and not el_has_attr(el, "data-lean-ignore"):
                raise CompileError(
                    f"Unhandled opted-in `<{tag}>` element inside opted-in scope. "
                    "Annotate with an explicit `lean-kind` or `lean-ignore`.",
                    source=self.source_name,
                    line=el_line(el),
                )

        # Emit grammar rules individually AFTER all `lean-kind=unit` definitions have populated `sym.unit_meta`
        # so `_flush_blocks_topologically()` can schedule leaf rules (e.g. referenced by `.Invariant`) independently.
        if emitted_grammar:
            for gblock in self._grammar_comp.emit_blocks():
                self._emit_block(gblock)

    def _emit_heading_dfn(self, unit: ScopedUnit) -> None:
        h_el = unit.el
        frag = (h_el.get("id") or "").strip()
        sym = self.reg.local_symbols.get(frag)
        if sym is None or sym.manual is not None:
            return
        if el_has_attr(h_el, "data-algorithm"):
            header_p: Element | None = None
            ol_el: Element | None = None
            for nxt in unit.following:
                if nxt.tag == "ol":
                    ol_el = nxt
                    self._consumed_elements.add(id(nxt))
                    break
                if nxt.tag == "p":
                    header_p = nxt
            if ol_el is not None:
                if header_p is not None:
                    self._consumed_elements.add(id(header_p))
                self._emit_imperative_fn(header_p if header_p is not None else h_el, h_el, ol_el, sym, unit, container_el=h_el)
            elif header_p is not None:
                self._consumed_elements.add(id(header_p))
                self._emit_block(compile_declarative_definition(header_p, h_el, sym, [], self.reg, self.ignored, self.source_name))
            else:
                raise CompileError(f"Heading algorithm `{sym.local_name}` has no `<ol>` or `<p>` body.", source=self.source_name, line=el_line(h_el))
            return
        if sym.kind == "const":
            lines, _ = compile_const(h_el, h_el, sym, self.ignored, self.source_name)
            self._emit_block(lines)

    def _extract_type_equality_header_parts(self, p_el: Element) -> tuple[Tok, list[Tok], list[Tok]] | None:
        """If `p_el` begins with `A[n] <TypeRef>'s [<a>]equality[</a>] ...`, return `(type_ref, toks, tail_toks)`."""
        toks = tokenize_inline(p_el, self.ignored)
        idx = 0
        if idx < len(toks) and toks[idx].kind == "text" and re.fullmatch(r"(?:a|an|the)", toks[idx].val.strip(), flags=re.I):
            idx += 1
        if idx + 1 >= len(toks) or toks[idx].kind != "ref" or toks[idx + 1].kind != "text":
            return None
        type_ref = toks[idx]
        poss_txt = toks[idx + 1].val.lstrip()
        if not poss_txt.startswith("'s"):
            return None
        after_s = poss_txt[2:].lstrip()
        if re.match(r"^equality\b", after_s, flags=re.I):
            rem = re.sub(r"^equality\b", "", after_s, count=1, flags=re.I).lstrip(" ,")
            tail_toks = ([Tok("text", rem)] if rem else []) + toks[idx + 2 :]
            return type_ref, toks, tail_toks
        if (
            not after_s
            and idx + 2 < len(toks)
            and toks[idx + 2].kind == "ref"
            and toks[idx + 2].val.strip().lower() == "equality"
        ):
            tail_toks = list(toks[idx + 3 :])
            if tail_toks and tail_toks[0].kind == "text":
                cleaned = tail_toks[0].val.lstrip(" ,")
                tail_toks = ([Tok("text", cleaned)] if cleaned else []) + tail_toks[1:]
            return type_ref, toks, tail_toks
        return None

    def _looks_like_type_equality_header(self, p_el: Element) -> bool:
        return self._extract_type_equality_header_parts(p_el) is not None

    def _parse_type_equality_header(self, p_el: Element) -> tuple[Symbol, list[Tok], list[Tok]] | None:
        """Resolve `A[n] <TypeRef>'s equality ...` to a local non-manual type symbol (skipping built-ins/manual types)."""
        parts = self._extract_type_equality_header_parts(p_el)
        if parts is None:
            return None
        type_ref, toks, tail_toks = parts
        line = el_line(p_el)
        type_sym = self.reg.resolve_tok(type_ref, line, required=False)
        if type_sym is None:
            return None
        if type_sym.spec != self.loaded.shortname or type_sym.manual is not None:
            return None
        if type_sym.kind not in ("struct", "sum", "enum", "set-family"):
            return None
        return type_sym, toks, tail_toks

    @staticmethod
    def _extract_equality_vars(tail_toks: list[Tok]) -> tuple[str, str]:
        """Extract the two `<var>` names from a `given <Type>s <var>a</var> and <var>b</var>` clause."""
        header_toks = ExprCompiler._toks_before_re(tail_toks, r"\b(?:returns?|is\s+true)\b|:")
        vs: list[str] = []
        for t in header_toks:
            if t.kind == "var" and t.val not in vs:
                vs.append(t.val)
        if len(vs) >= 2:
            return vs[0], vs[1]
        return "a", "b"

    def _compile_equality_p_body(self, type_sym: Symbol, tail_toks: list[Tok], line: int) -> tuple[str, str, str]:
        """Compile declarative `<Type>'s equality` paragraph body into `(lean_bool_expr, binder_left, binder_right)`."""
        va, vb = self._extract_equality_vars(tail_toks)
        tname = type_sym.local_name
        env: dict[str, str] = {
            va: "left",
            vb: "right",
            sanitize_ident(va): "left",
            sanitize_ident(vb): "right",
            f"_ty_{va}": tname,
            f"_ty_{vb}": tname,
            f"_ty_{sanitize_ident(va)}": tname,
            f"_ty_{sanitize_ident(vb)}": tname,
        }
        ec = ExprCompiler(self.reg, self.source_name)
        tail_txt = " ".join(t.val.lower() for t in tail_toks if t.kind == "text")
        if re.search(r"\b(?:returns?|is)\s+true\s+if\b", tail_txt):
            cond_toks = ExprCompiler._toks_after_re(tail_toks, r"\b(?:returns?|is)\s+true\s+if\b")
            cond_toks = ExprCompiler._toks_before_re(cond_toks, r";\s*otherwise\s+false\b|,?\s+and\s+false\s+otherwise\b")
            if cond_toks and cond_toks[-1].kind == "text":
                cl = cond_toks[-1].val.rstrip(" .;")
                cond_toks = cond_toks[:-1] + ([Tok("text", cl)] if cl else [])
            if not cond_toks:
                raise CompileError(
                    f"Empty condition in `{tname}` equality definition.",
                    source=self.source_name,
                    line=line,
                )
            cond_e = ec.compile_cond_toks(cond_toks, env, line)
        elif re.search(r"\breturns?\b", tail_txt):
            ret_toks = ExprCompiler._toks_after_re(tail_toks, r"\breturns?\b")
            if ret_toks and ret_toks[-1].kind == "text":
                cl = ret_toks[-1].val.rstrip(" .;")
                ret_toks = ret_toks[:-1] + ([Tok("text", cl)] if cl else [])
            cond_e = ec.compile_expr(ret_toks, env, line)
        else:
            raise CompileError(
                f"Unrecognized `{tname}` equality definition prose.",
                source=self.source_name,
                line=line,
            )
        ba = "left" if re.search(r"\bleft\b", cond_e) else "_left"
        bb = "right" if re.search(r"\bright\b", cond_e) else "_right"
        return cond_e, ba, bb

    def _try_emit_p_type_equality(self, el: Element, unit: ScopedUnit) -> None:
        """Compile an opted-in `<p>` defining a local type's `equality` into `instance : BEq <Type>`."""
        parsed = self._parse_type_equality_header(el)
        if parsed is None:
            return
        type_sym, _, tail_toks = parsed
        line = el_line(el)
        tname = type_sym.local_name
        tail_full = " ".join(t.val.lower() for t in tail_toks if t.kind in ("text", "ref")).strip(" .")

        # Form 1: `A[n] <TypeRef>'s equality is itemwise equality.`
        if re.fullmatch(r"is\s+itemwise\s+equality", tail_full):
            if type_sym.kind != "struct":
                raise CompileError(
                    f"`itemwise equality` is only supported for `struct` types, got '{type_sym.kind}' for '{tname}'.",
                    source=self.source_name,
                    line=line,
                )
            fields = type_sym.fields or []
            if not fields:
                binders, body = "_left _right", "true"
            else:
                binders = "left right"
                body = " && ".join(f"(left.{f.name} == right.{f.name})" for f in fields)
            self._emit_block(
                [
                    f"/-- Structural equality compiled from `{self.source_name}`:L{line}. -/",
                    f"instance : BEq {tname} where",
                    f"  beq {binders} := {body}",
                ]
            )
            return

        # Bare `<p>A <Type>'s equality, given ...:</p><ol>...</ol>`
        if unit.following and unit.following[0].tag == "ol":
            ol = unit.following[0]
            self._consumed_elements.add(id(ol))
            va, vb = self._extract_equality_vars(tail_toks)
            parser = ImperativeParser(self.reg, self.ignored, self.source_name)
            stmts = parser.parse_ol(ol)
            ec = ExprCompiler(self.reg, self.source_name)
            ic = ImperativeCompiler(self.reg, ec, self.source_name, effect="pure", ret_type="Bool")
            init_env: dict[str, str] = {
                va: "left",
                vb: "right",
                sanitize_ident(va): "left",
                sanitize_ident(vb): "right",
            }
            init_types: dict[str, str] = {va: tname, vb: tname, sanitize_ident(va): tname, sanitize_ident(vb): tname}
            body_lines = ic.compile_body(stmts, init_env, init_types)
            joined = "\n".join(body_lines)
            ba = "left" if re.search(r"\bleft\b", joined) else "_left"
            bb = "right" if re.search(r"\bright\b", joined) else "_right"
            blk = [
                f"/-- Structural equality compiled from `{self.source_name}`:L{line}. -/",
                f"instance : BEq {tname} where",
                *format_def_body(f"  beq {ba} {bb} :=", body_lines, indent="    "),
            ]
            self._emit_block(blk)
            return

        # Form 2: `A[n] <TypeRef>'s equality, given <TypeRef>s |a| and |b|, returns true if <cond>; otherwise false.`
        cond_e, ba, bb = self._compile_equality_p_body(type_sym, tail_toks, line)
        self._emit_block(
            [
                f"/-- Structural equality compiled from `{self.source_name}`:L{line}. -/",
                f"instance : BEq {tname} where",
                f"  beq {ba} {bb} := {cond_e}",
            ]
        )

    def _emit_algo_div(self, unit: ScopedUnit) -> None:
        div = unit.el
        line = el_line(div)
        header_ps: list[Element] = []
        for ch in div.children:
            if not isinstance(ch, Element):
                continue
            if ch.tag == "p" and not (ch.classes and (ch.classes & self.ignored)):
                header_ps.append(ch)
            elif ch.tag in ("ol", "ul", "dl"):
                break
        dfns: list[Element] = []
        for hp in header_ps:
            dfns.extend(_dfn_list(hp, self.ignored))

        ols = direct_children(div, "ol", self.ignored)
        if not dfns:
            frag = (div.get("id") or sanitize_ident(el_attr(div, "data-algorithm") or f"algo-{line}")).strip()
            sym = self.reg.local_symbols.get(frag)
            if sym is None or sym.manual is not None:
                return
            eq_parsed = self._parse_type_equality_header(header_ps[0]) if (header_ps and sym.id in self._equality_algo_divs) else None
            if eq_parsed is not None:
                eq_type_sym, _, eq_tail = eq_parsed
                if ols:
                    self._emit_imperative_fn(header_ps[0], div, ols[0], sym, unit, container_el=div)
                else:
                    cond_e, ba, bb = self._compile_equality_p_body(eq_type_sym, eq_tail, line)
                    self._emit_block(
                        [
                            f"/-- Compiled from `{self.source_name}`:L{line} (`#{sym.id}`). -/",
                            f"def {sym.local_name} ({ba} : {eq_type_sym.local_name}) ({bb} : {eq_type_sym.local_name}) : Bool :=",
                            f"  {cond_e}",
                        ]
                    )
                self._emit_block(
                    [
                        f"/-- Structural equality compiled from `{self.source_name}`:L{line}. -/",
                        f"instance : BEq {eq_type_sym.local_name} where",
                        f"  beq := {sym.local_name}",
                    ]
                )
                return
            if ols:
                self._emit_imperative_fn(header_ps[0] if header_ps else div, div, ols[0], sym, unit, container_el=div)
            elif header_ps:
                p_toks = tokenize_inline(header_ps[0], self.ignored)
                p_txt = " ".join(t.val.lower() for t in p_toks if t.kind == "text")
                if "steps are to" in p_txt:
                    action_toks = ExprCompiler._toks_after_re(p_toks, r"\bsteps\s+are\s+to\b")
                    self._emit_imperative_fn(header_ps[0], div, None, sym, unit, container_el=div, inline_toks=action_toks)
                else:
                    self._emit_block(compile_declarative_definition(header_ps[0], div, sym, [], self.reg, self.ignored, self.source_name))
            else:
                raise CompileError(f"Anonymous `<div algorithm>` '{sym.local_name}' has no `<ol>` or `<p>` body.", source=self.source_name, line=line)
            return

        for d in dfns:
            frag = (d.get("id") or "").strip()
            sym = self.reg.local_symbols.get(frag)
            if sym is None or sym.manual is not None:
                continue
            if ols:
                self._emit_imperative_fn(header_ps[0] if header_ps else div, d, ols[0], sym, unit, container_el=div)
            elif header_ps:
                self._emit_block(compile_declarative_definition(header_ps[0], d, sym, [], self.reg, self.ignored, self.source_name))

    def _emit_imperative_fn(
        self,
        header_p: Element,
        dfn_el: Element,
        ol_el: Element | None,
        sym: Symbol,
        unit: ScopedUnit,
        *,
        container_el: Element | None = None,
        inline_toks: list[Any] | None = None,
    ) -> None:
        line = el_line(dfn_el) or el_line(header_p)
        ce = container_el or header_p
        params_str = el_attr(dfn_el, "data-lean-params") or el_attr(ce, "data-lean-params")
        st_ty_hint = (
            el_attr(dfn_el, "data-lean-state-type")
            or el_attr(ce, "data-lean-state-type")
            or self._inferred_state_types.get(sym.id)
        )
        ctx_params = list(sym.context_params)
        ctx_names_base = {p.name for p in ctx_params}
        if params_str:
            val_params = [p for p in parse_lean_params(params_str) if p.name not in ctx_names_base]
        elif sym.params:
            val_params = [p for p in sym.params if p.name not in ctx_names_base and not is_proof_param(p)]
        else:
            val_params = _infer_params_from_toks(
                tokenize_inline(header_p, self.ignored),
                self.reg,
                line,
                state_type=st_ty_hint,
                header_el=header_p,
                ignored_classes=self.ignored,
            )
        params = ctx_params + val_params

        effect = el_attr(dfn_el, "data-lean-effect") or el_attr(ce, "data-lean-effect") or sym.effect or "pure"
        exp_params_for_ret = [
            p for p in params if not p.implicit and not p.instance and p.name not in ctx_names_base
        ]
        default_ret_ty = (
            "Bool"
            if sym.kind == "predicate"
            else (exp_params_for_ret[0].type if effect == "mut-self" and exp_params_for_ret else "Unit")
        )
        ret_ty = el_attr(dfn_el, "data-lean-ret") or el_attr(ce, "data-lean-ret") or sym.return_type or default_ret_ty
        err_ty = sym.error_type
        is_parse_like = sym.kind == "state-machine" or effect in ("parse", "state-machine")

        parser = ImperativeParser(
            self.reg,
            self.ignored,
            self.source_name,
            active_error_type=err_ty,
            active_state_type=st_ty_hint,
            infer_error_enum=(err_ty is None and is_parse_like),
        )
        if ol_el is not None:
            stmts = parser.parse_ol(ol_el)
        elif inline_toks is not None:
            stmts = parser._parse_flat_toks(inline_toks, line)
        else:
            stmts = []

        # Fallback error-type inference when not already resolved in Pass 1b1 (e.g. inline-action algorithms).
        if err_ty is None:
            if effect == "except":
                thrown_ty = self._find_thrown_type(stmts, line)
                if thrown_ty:
                    err_ty = thrown_ty
            elif is_parse_like:
                direct_errs, callees = self._collect_error_and_callees(stmts, line)
                cands = direct_errs or {c.error_type for c in callees if c.error_type is not None}
                if len(cands) > 1:
                    raise CompileError(
                        f"Algorithm '{sym.local_name}' references multiple distinct error enum types: {sorted(cands)}.",
                        source=self.source_name,
                        line=line,
                    )
                if len(cands) == 1:
                    err_ty = next(iter(cands))

        sym.params = params
        sym.return_type = ret_ty
        sym.effect = effect
        sym.error_type = err_ty

        # State-machine dispatch
        if sym.kind == "state-machine" or effect == "state-machine":
            if not err_ty:
                raise CompileError(
                    f"State-machine '{sym.local_name}' could not infer an error enum type from its body or callees.",
                    source=self.source_name,
                    line=line,
                )
            inject_spec = el_attr(dfn_el, "data-lean-injectable") or el_attr(ce, "data-lean-injectable")
            self._emit_block(
                compile_state_machine_algorithm(
                    ce,
                    sym,
                    params,
                    stmts,
                    self.reg,
                    self.ignored,
                    self.source_name,
                    error_type=err_ty,
                    inject_spec=inject_spec,
                )
            )
            return

        # Strip leading `Assert:` steps on regular algorithms into proof parameters `(h_assert_i : P)`
        lead_assert_stmts = []
        body_stmts = []
        in_lead = True
        for st_x in stmts:
            if in_lead and st_x.kind == "assert":
                lead_assert_stmts.append(st_x)
            else:
                in_lead = False
                body_stmts.append(st_x)
        stmts = body_stmts
        lead_assert_infos: list[AssertInfo] = []
        if lead_assert_stmts:
            a_env: dict[str, str] = {}
            for p in params:
                if not p.implicit and not p.instance and not is_proof_param(p):
                    a_env[p.name] = p.name
                    a_env[f"_ty_{p.name}"] = p.type
            ec_a = ExprCompiler(self.reg, self.source_name)
            existing_proof_norm = {p.type.replace(" ", ""): p.name for p in params if is_proof_param(p)}
            assert_ps: list[ParamSpec] = []
            assert_pnames: list[str] = []
            used_pnames = {p.name for p in params}
            for idx_a, st_a in enumerate(lead_assert_stmts):
                info = compile_assert_prop(st_a.data["toks"], a_env, ec_a, self.reg, st_a.line, self.source_name)
                lead_assert_infos.append(info)
                norm_p = info.prop.replace(" ", "")
                if norm_p not in existing_proof_norm:
                    pnm = "precondition" if len(lead_assert_stmts) == 1 else f"precondition{idx_a + 1}"
                    if pnm in used_pnames:
                        pnm = f"precondition{idx_a + 1}"
                    used_pnames.add(pnm)
                    assert_ps.append(ParamSpec(name=pnm, type=info.prop))
                    existing_proof_norm[norm_p] = pnm
                    assert_pnames.append(pnm)
                else:
                    assert_pnames.append(existing_proof_norm[norm_p])
            params = list(params) + assert_ps
            sym.params = params

        # Check whether this function calls an invariant-carrying state machine (`<sm>With`)
        called_inv_sm, sm_passed_vars = self._find_called_inv_state_machine(stmts, line)
        inv_caller_mode = called_inv_sm is not None
        inv_extra_env: dict[str, str] = {}
        if called_inv_sm is not None:
            umeta = called_inv_sm.unit_meta or {}
            bundle_name = str(umeta["inv_bundle_name"])
            bundle_outer_ro: list[ParamSpec] = list(umeta.get("inv_bundle_outer_ro") or [])
            inj_pname_sm = umeta.get("inv_inj_pname")
            def_inj_expr = umeta.get("inv_default_inj_expr")
            b_args: list[str] = []
            for bp in bundle_outer_ro:
                if inj_pname_sm and bp.name == inj_pname_sm and def_inj_expr:
                    b_args.append(str(def_inj_expr))
                else:
                    b_args.append(bp.name)
            w_ty = f"{bundle_name} {' '.join(b_args)}" if b_args else bundle_name
            w_param = ParamSpec(name="invariants", type=w_ty)
            inv_extra_env["_inv_w_var"] = "invariants"

            ctx_names_set = {p.name for p in sym.context_params}
            ctx_ps = [p for p in params if p.name in ctx_names_set]
            non_ctx_ps = [p for p in params if p.name not in ctx_names_set]
            inv_struct_name = umeta.get("inv_struct_name")
            inv_struct_fn = umeta.get("inv_struct_fn")
            hinv_ps: list[ParamSpec] = []
            if inv_struct_name and inv_struct_fn:
                for p in non_ctx_ps:
                    if not p.implicit and not p.instance and not is_proof_param(p):
                        if p.type.split(".")[-1] == inv_struct_name and p.name in sm_passed_vars:
                            hnm = f"{p.name}Valid"
                            hinv_ps.append(ParamSpec(name=hnm, type=f"{inv_struct_fn} {p.name}"))
                            inv_extra_env[f"_inv_hyp_{p.name}"] = hnm
            params = ctx_ps + [w_param] + non_ctx_ps + hinv_ps
            sym.params = params

        # Optional `lean-injectable="#target-id:paramName:ParamType[:wrapperName]"`
        inject_raw = el_attr(dfn_el, "data-lean-injectable") or el_attr(ce, "data-lean-injectable")
        inject_overrides: dict[str, str] = {}
        wrapper_name: str | None = None
        inject_param: ParamSpec | None = None
        inject_target_sym: Symbol | None = None
        if inject_raw:
            parts = inject_raw.split(":", 3)
            if len(parts) < 3:
                raise CompileError(f"Invalid lean-injectable {inject_raw!r}; expected '#id:param:Type[:wrapper]'.", source=self.source_name, line=line)
            tid = parts[0].lstrip("#").strip()
            pname = sanitize_ident(parts[1].strip())
            pty = parts[2].strip()
            wrapper_name = parts[3].strip() if len(parts) == 4 and parts[3].strip() else f"{sym.local_name}With"
            inject_target_sym = self.reg.resolve_href("#" + tid) or self.reg.local_symbols.get(tid)
            if inject_target_sym is None:
                raise CompileError(f"lean-injectable target '#{tid}' not found.", source=self.source_name, line=line)
            inject_overrides[inject_target_sym.id] = pname
            inject_param = ParamSpec(name=pname, type=pty)

        # Associated handler state struct (`lean-state-type` on a regular algorithm, or explicit struct param)
        state_struct_var: str | None = None
        state_struct_type: str | None = None
        if st_ty_hint:
            existing_st_p = next(
                (
                    p
                    for p in params
                    if not (p.implicit or p.instance)
                    and not is_proof_param(p)
                    and p.type.split(".")[-1] == st_ty_hint.split(".")[-1]
                ),
                None,
            )
            if existing_st_p is not None:
                state_struct_var = existing_st_p.name
                state_struct_type = st_ty_hint
            else:
                ctx_n = len(sym.context_params)
                impl_n = 0
                while impl_n < len(params) and (params[impl_n].implicit or params[impl_n].instance):
                    impl_n += 1
                ins_at = max(ctx_n, impl_n)
                params = params[:ins_at] + [ParamSpec(name="state", type=st_ty_hint)] + params[ins_at:]
                sym.params = params
                state_struct_var = "state"
                state_struct_type = st_ty_hint
        else:
            for p in params:
                if not (p.implicit or p.instance) and not is_proof_param(p) and p.type:
                    ssym_p = self.reg.find_by_type_name(p.type)
                    if ssym_p is not None and ssym_p.kind == "struct" and ssym_p.fields:
                        state_struct_var = p.name
                        state_struct_type = ssym_p.local_name
                        break

        mut_pos_var = None
        mut_self_var = None
        mut_self_type = None
        exp_params = [p for p in params if not (p.implicit or p.instance) and not is_proof_param(p)]
        ctx_names = {p.name for p in sym.context_params} | ({"invariants"} if inv_caller_mode else set())
        non_ctx_params = [p for p in exp_params if p.name not in ctx_names]
        if effect == "mut-pos" and exp_params:
            mut_pos_var = exp_params[-1].name
        if effect == "mut-self" and non_ctx_params:
            mut_self_var = non_ctx_params[0].name
            mut_self_type = non_ctx_params[0].type

        def emit_one(
            fn_name: str,
            fn_params: list[ParamSpec],
            overrides: dict[str, str],
            *,
            doc_note: str | None = None,
        ) -> list[str]:
            doc_comment = (
                f"/-- Compiled from `{self.source_name}`:L{line} (`#{sym.id}`).\n{doc_note} -/"
                if doc_note
                else f"/-- Compiled from `{self.source_name}`:L{line} (`#{sym.id}`). -/"
            )
            ec = ExprCompiler(self.reg, self.source_name, inject_overrides=overrides)
            proof_ps = [p for p in fn_params if is_proof_param(p)]
            ic = ImperativeCompiler(
                self.reg,
                ec,
                self.source_name,
                effect=effect,
                ret_type=ret_ty,
                error_type=err_ty,
                mut_pos_var=mut_pos_var,
                mut_self_var=mut_self_var,
                mut_self_type=mut_self_type,
                non_ctx_params=non_ctx_params,
                proof_params=proof_ps,
                state_struct_var=state_struct_var,
                state_struct_type=state_struct_type,
            )
            init_env: dict[str, str] = dict(inv_extra_env)
            if state_struct_var and state_struct_type:
                init_env["_state_struct_var"] = state_struct_var
                init_env["_state_struct_type"] = state_struct_type
            init_types: dict[str, str] = {}
            init_text_tc_env(init_env, fn_params, ret_ty)
            for p in fn_params:
                if not p.implicit and not p.instance and not is_proof_param(p):
                    init_env[p.name] = p.name
                    init_types[p.name] = p.type
            for idx_a, ainfo in enumerate(lead_assert_infos):
                h_nm = assert_pnames[idx_a] if idx_a < len(assert_pnames) else ("precondition" if len(lead_assert_infos) == 1 else f"precondition{idx_a + 1}")
                init_env[f"_proof_ty_{idx_a + 1}"] = ainfo.prop
                if ainfo.kind == "nonempty":
                    init_env[f"_nonempty_hyp_{ainfo.meta['expr']}"] = f"(by simpa using {h_nm})"
                elif ainfo.kind == "refined":
                    init_env[f"_refined_hyp_{ainfo.meta['expr']}"] = h_nm
                    init_env[f"_refined_ty_{ainfo.meta['expr']}"] = ainfo.meta["ref_sym"].refined_type or ""
            binders = " ".join(p.to_lean_binder() for p in fn_params)
            if effect == "parse":
                if not err_ty:
                    raise CompileError(
                        f"`lean-effect=parse` on '{fn_name}' could not infer an error enum type from its body or callees.",
                        source=self.source_name,
                        line=line,
                    )
                err_s = f"({err_ty})" if " " in err_ty else err_ty
                ret_s = f"({ret_ty})" if " " in ret_ty else ret_ty
                full_ret = f"Bikeshed2Lean.ParseOutcome {err_s} {ret_s}"
                input_p = next(
                    (
                        p.name
                        for p in fn_params
                        if not p.implicit
                        and not p.instance
                        and not is_proof_param(p)
                        and (p.type == "String" or self.reg.find_refined_type(p.type) is not None)
                    ),
                    "input",
                )
                body_lines = ic.compile_body(stmts, init_env, init_types)
                body_joined = "\n".join(body_lines)
                eff_parse_binders = self._format_effective_binders(fn_params, body_joined, extra_used={input_p})
                out = [
                    doc_comment,
                    f"def {fn_name} {eff_parse_binders} : {full_ret} :=",
                    f"  Bikeshed2Lean.runParseM (do",
                ]
                out.extend("    " + ln for ln in body_lines)
                out.append(f"  ) {input_p}.toList")
                return out

            if effect == "mut-pos":
                lowered = try_lower_collect_while(
                    fn_name,
                    fn_params,
                    ret_ty,
                    stmts,
                    sym,
                    self.reg,
                    self.source_name,
                    line,
                )
                if lowered is not None:
                    return lowered

            full_ret = ic._full_ret_type()
            if fn_name in (sym.local_name, f"{sym.local_name}With") and full_ret:
                if ic.mut_self_returns_pair:
                    sym.return_type = full_ret
                sym.type = format_fn_type(fn_params, full_ret)
            body_lines = ic.compile_body(stmts, init_env, init_types)
            body_joined = "\n".join(body_lines)
            eff_binders = self._format_effective_binders(fn_params, body_joined)
            out = [
                doc_comment,
                *format_def_body(
                    f"def {fn_name}" + (f" {eff_binders}" if eff_binders else "") + f" : {full_ret} :=",
                    body_lines,
                ),
            ]

            # Auto-emit preservation lemma for `mut-self` algorithms with a leading struct-sum predicate `Assert:`
            if effect == "mut-self" and mut_self_var and lead_assert_infos:
                for idx_a, ainfo in enumerate(lead_assert_infos):
                    if ainfo.kind == "struct_sum_pred" and ainfo.meta.get("expr") == mut_self_var:
                        psym_a: Symbol = ainfo.meta["pred_sym"]
                        pfn_a = self.reg.ref_for_lean(psym_a)
                        want_a = "true" if ainfo.meta.get("positive") else "false"
                        pred_short = pfn_a.split(".")[-1]
                        self_p = next((p for p in fn_params if p.name == mut_self_var), None)
                        self_struct = self.reg.find_by_type_name(self_p.type) if self_p is not None else None
                        sum_fld: str | None = None
                        sum_sym_a: Symbol | None = None
                        if self_struct is not None and self_struct.fields:
                            for fspec in self_struct.fields:
                                cand_sum = self.reg.find_sum_type(fspec.type)
                                if cand_sum is not None and cand_sum.ctors and len(cand_sum.ctors) == 2:
                                    sum_fld = fspec.name
                                    sum_sym_a = cand_sum
                                    break
                        if sum_fld and sum_sym_a is not None and sum_sym_a.ctors:
                            lem_name = f"{fn_name}_preserves_{pred_short}"
                            lem_binders = " ".join(p.to_lean_binder() for p in fn_params)
                            lem_args = " ".join(p.name for p in fn_params if not p.implicit and not p.instance)
                            h_pre_src = assert_pnames[idx_a] if idx_a < len(assert_pnames) else ("precondition" if len(lead_assert_infos) == 1 else f"precondition{idx_a + 1}")
                            out.append("")
                            out.append(f"theorem {lem_name} {lem_binders} :")
                            out.append(f"    {pfn_a} ({fn_name} {lem_args}) = {want_a} := by")
                            out.append(f"  have := {h_pre_src}")
                            out.append(f"  unfold {fn_name}")
                            if body_lines and body_lines[0] == "Id.run do":
                                out.append(
                                    f"  repeat (first | (focus (simp_all +zetaDelta [Id.run, pure, Pure.pure]; done)) | (focus (simp_all +zetaDelta [Id.run, pure, Pure.pure, {pfn_a}]; done)) | (focus split))"
                                )
                            else:
                                out.append(
                                    f"  repeat (first | (focus (simp_all +zetaDelta; done)) | (focus (simp_all +zetaDelta [{pfn_a}]; done)) | (focus split))"
                                )
                            sym.unit_meta = dict(sym.unit_meta or {})
                            sym.unit_meta["preserves_lemma"] = (lem_name, pfn_a, want_a)
                        break
            return out

        if inv_caller_mode:
            target_fn_name = f"{sym.local_name}With"
            self._emit_block(emit_one(target_fn_name, params, {}))
        elif inject_param is not None and wrapper_name is not None and inject_target_sym is not None:
            # Emit parameterized `<name>With` plus default `<name>` delegating to `<name>With <target>`
            target_ref = self.reg.ref_for_lean(inject_target_sym)
            self._emit_block(
                emit_one(
                    wrapper_name,
                    [inject_param] + params,
                    inject_overrides,
                    doc_note=(
                        f"Parameterizes the call to `{target_ref}` via `{inject_param.name}` "
                        "so callers and proofs can substitute an alternative implementation."
                    ),
                )
            )
            binders = " ".join(p.to_lean_binder() for p in params)
            fwd = " ".join(p.name for p in params if not (p.implicit or p.instance))
            ic_tmp = ImperativeCompiler(
                self.reg,
                ExprCompiler(self.reg, self.source_name),
                self.source_name,
                effect=effect,
                ret_type=ret_ty,
                error_type=err_ty,
                mut_pos_var=mut_pos_var,
                mut_self_var=mut_self_var,
                mut_self_type=mut_self_type,
            )
            err_s = f"({err_ty})" if err_ty and " " in err_ty else err_ty
            ret_s = f"({ret_ty})" if " " in ret_ty else ret_ty
            full_ret = f"Bikeshed2Lean.ParseOutcome {err_s} {ret_s}" if effect == "parse" else ic_tmp._full_ret_type()
            self._emit_block(
                [
                    f"/-- Compiled from `{self.source_name}`:L{line} (`#{sym.id}`), using the default `{target_ref}` implementation. -/",
                    f"def {sym.local_name}" + (f" {binders}" if binders else "") + f" : {full_ret} :=",
                    f"  {wrapper_name} {target_ref}" + (f" {fwd}" if fwd else ""),
                ]
            )
        else:
            self._emit_block(emit_one(sym.local_name, params, {}))

    @staticmethod
    def _param_is_read_in_body(name: str, body: str) -> bool:
        """Return True if `name` is referenced before being shadowed by a `let` binding in its branch."""
        pat = re.compile(rf"(?<!\.)\b{re.escape(name)}\b")
        let_re = re.compile(r"^let\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::[^:=←]*)?(?::=|←)(.*)$")
        shadow_indent: int | None = None
        for ln in body.splitlines():
            stripped = ln.lstrip()
            if not stripped or stripped.startswith("--"):
                continue
            indent = len(ln) - len(stripped)
            if shadow_indent is not None:
                if indent < shadow_indent or (
                    indent == shadow_indent and (stripped.startswith("else") or stripped.startswith("|"))
                ):
                    shadow_indent = None
                else:
                    continue
            m_let = let_re.match(stripped)
            if m_let and m_let.group(1) == name:
                if pat.search(m_let.group(2)):
                    return True
                shadow_indent = indent
                continue
            if pat.search(stripped):
                return True
        return False

    @staticmethod
    def _format_effective_binders(
        fn_params: list[ParamSpec],
        body_joined: str,
        *,
        extra_used: set[str] | None = None,
    ) -> str:
        """Prefix unused explicit parameters with `_`, preserving params referenced by later binder types."""
        used_extra = set(extra_used or ())
        parts: list[str] = []
        for idx, p in enumerate(fn_params):
            if p.implicit or p.instance or p.name.startswith("_"):
                parts.append(p.to_lean_binder())
                continue
            used_in_body = SpecCompiler._param_is_read_in_body(p.name, body_joined) or (p.name in used_extra)
            used_in_later_type = any(
                re.search(rf"\b{re.escape(p.name)}\b", q.type) for q in fn_params[idx + 1 :] if q.type
            )
            if used_in_body or used_in_later_type:
                parts.append(p.to_lean_binder())
            else:
                parts.append(f"(_{p.name} : {p.type}" + (f" := {p.default}" if p.default is not None else "") + ")")
        return " ".join(parts)

    def _find_called_inv_state_machine(self, stmts: list[Any], line: int) -> tuple[Symbol | None, set[str]]:
        """If `stmts` calls a state machine with `has_inv_witness`, return `(sm_sym, passed_var_names)`."""
        found_sm: Symbol | None = None
        passed_vars: set[str] = set()
        # Track `let <alias> := this's <slot>` / `let <alias> := <var>` so aliased struct params are resolved to the outer param.
        var_aliases: dict[str, str] = {}

        def resolve_alias(v: str) -> str:
            cur = v
            seen: set[str] = set()
            while cur in var_aliases and cur not in seen:
                seen.add(cur)
                cur = var_aliases[cur]
            return cur

        def scan_toks(toks: list[Any]) -> None:
            nonlocal found_sm
            sm_here: Symbol | None = None
            for t in toks:
                if getattr(t, "kind", None) == "ref":
                    rs = self.reg.resolve_tok(t, line, required=False)
                    if rs is not None and (rs.kind == "state-machine" or rs.effect == "state-machine") and (rs.unit_meta or {}).get("has_inv_witness"):
                        sm_here = rs
                        break
            if sm_here is not None:
                found_sm = sm_here
                for i_t, t in enumerate(toks):
                    sh = _resolve_this_slot(toks[i_t:], self.reg, line)
                    if sh is not None:
                        passed_vars.add(resolve_alias(sh[0]))
                    if getattr(t, "kind", None) == "var":
                        passed_vars.add(resolve_alias(sanitize_ident(t.val)))

        def walk(ss: list[Any]) -> None:
            for st in ss:
                if st.kind == "call_stmt":
                    sm = st.data.get("sym")
                    if sm is not None and (sm.kind == "state-machine" or sm.effect == "state-machine") and (sm.unit_meta or {}).get("has_inv_witness"):
                        scan_toks(st.data.get("toks", []))
                elif st.kind == "let":
                    etoks = st.data.get("expr", [])
                    lvars = st.data.get("vars", [])
                    if len(lvars) == 1:
                        sh = _resolve_this_slot(etoks, self.reg, line)
                        if sh is not None and not sh[1]:
                            var_aliases[sanitize_ident(lvars[0])] = resolve_alias(sh[0])
                        elif len(etoks) == 1 and getattr(etoks[0], "kind", None) == "var":
                            var_aliases[sanitize_ident(lvars[0])] = resolve_alias(sanitize_ident(etoks[0].val))
                    scan_toks(etoks)
                elif st.kind == "if":
                    walk(st.data["then"])
                    walk(st.data["else"])
                elif st.kind in ("while", "foreach", "foreach_map"):
                    walk(st.data["body"])

        walk(stmts)
        return found_sm, passed_vars

    def _find_thrown_type(self, stmts: list[Any], line: int) -> str | None:
        for st in stmts:
            if st.kind == "throw":
                for t in st.data.get("toks", []):
                    if getattr(t, "kind", None) == "ref":
                        rs = self.reg.resolve_tok(t, line, required=False)
                        if rs is not None and rs.kind == "type":
                            return self.reg.ref_for_lean(rs)
            elif st.kind == "if":
                found = self._find_thrown_type(st.data["then"], line) or self._find_thrown_type(st.data["else"], line)
                if found:
                    return found
            elif st.kind in ("while", "foreach", "foreach_map"):
                found = self._find_thrown_type(st.data["body"], line)
                if found:
                    return found
        return None


def write_or_check(
    lean_code: str,
    manifest: dict[str, Any],
    *,
    output_path: Path,
    manifest_out: Path | None,
    check: bool,
    challenge_out: Path | None = None,
    challenge_lean: str | None = None,
    comparator_out: Path | None = None,
    comparator_config: dict[str, Any] | None = None,
    lakefile_path: Path | None = None,
    lakefile_explicit: bool = False,
    lean_imports: Sequence[LeanImport] = (),
    source_name: str = "<string>",
) -> int:
    manifest_text = json.dumps(manifest, indent=2, sort_keys=False) + "\n"
    comparator_text = (
        json.dumps(comparator_config, indent=2, sort_keys=False) + "\n"
        if comparator_config is not None
        else None
    )
    updated_lake: str | None = None
    existing_lake: str | None = None
    missing_lake_block = False
    if lakefile_path is not None:
        if not lakefile_path.is_file():
            if lakefile_explicit:
                print(f"MISSING lakefile: {lakefile_path}", file=sys.stderr)
                return 1
        else:
            existing_lake = lakefile_path.read_text(encoding="utf-8")
            updated_lake, missing_lake_block = update_lakefile_text(
                existing_lake,
                lean_imports,
                lakefile_path=lakefile_path,
                source_name=source_name,
            )
            for warn in check_lake_manifest_coherence(lakefile_path, lean_imports, source_name=source_name):
                print(warn, file=sys.stderr)

    if check:
        drift = False
        if not output_path.exists():
            print(f"MISSING generated file: {output_path}", file=sys.stderr)
            drift = True
        else:
            existing = output_path.read_text(encoding="utf-8")
            if existing != lean_code:
                diff = difflib.unified_diff(
                    existing.splitlines(keepends=True),
                    lean_code.splitlines(keepends=True),
                    fromfile=str(output_path),
                    tofile=f"{output_path} (generated)",
                )
                sys.stderr.writelines(diff)
                drift = True
        if manifest_out is not None:
            if not manifest_out.exists():
                print(f"MISSING manifest file: {manifest_out}", file=sys.stderr)
                drift = True
            else:
                existing_m = manifest_out.read_text(encoding="utf-8")
                if existing_m != manifest_text:
                    diff = difflib.unified_diff(
                        existing_m.splitlines(keepends=True),
                        manifest_text.splitlines(keepends=True),
                        fromfile=str(manifest_out),
                        tofile=f"{manifest_out} (generated)",
                    )
                    sys.stderr.writelines(diff)
                    drift = True
        if challenge_out is not None and challenge_lean is not None:
            if not challenge_out.exists():
                print(f"MISSING challenge file: {challenge_out}", file=sys.stderr)
                drift = True
            else:
                existing_ch = challenge_out.read_text(encoding="utf-8")
                if existing_ch != challenge_lean:
                    diff = difflib.unified_diff(
                        existing_ch.splitlines(keepends=True),
                        challenge_lean.splitlines(keepends=True),
                        fromfile=str(challenge_out),
                        tofile=f"{challenge_out} (generated)",
                    )
                    sys.stderr.writelines(diff)
                    drift = True
        if comparator_out is not None and comparator_text is not None:
            if not comparator_out.exists():
                print(f"MISSING comparator config file: {comparator_out}", file=sys.stderr)
                drift = True
            else:
                existing_cmp = comparator_out.read_text(encoding="utf-8")
                if existing_cmp != comparator_text:
                    diff = difflib.unified_diff(
                        existing_cmp.splitlines(keepends=True),
                        comparator_text.splitlines(keepends=True),
                        fromfile=str(comparator_out),
                        tofile=f"{comparator_out} (generated)",
                    )
                    sys.stderr.writelines(diff)
                    drift = True
        if lakefile_path is not None and existing_lake is not None and updated_lake is not None:
            if missing_lake_block:
                print(
                    f"MISSING '{BEGIN_DEPS_MARKER}' ... '{END_DEPS_MARKER}' block in {lakefile_path}",
                    file=sys.stderr,
                )
                drift = True
            if existing_lake != updated_lake:
                diff = difflib.unified_diff(
                    existing_lake.splitlines(keepends=True),
                    updated_lake.splitlines(keepends=True),
                    fromfile=str(lakefile_path),
                    tofile=f"{lakefile_path} (generated)",
                )
                sys.stderr.writelines(diff)
                drift = True
        return 1 if drift else 0

    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(lean_code, encoding="utf-8")
    if manifest_out is not None:
        manifest_out.parent.mkdir(parents=True, exist_ok=True)
        manifest_out.write_text(manifest_text, encoding="utf-8")
    if challenge_out is not None and challenge_lean is not None:
        challenge_out.parent.mkdir(parents=True, exist_ok=True)
        challenge_out.write_text(challenge_lean, encoding="utf-8")
    if comparator_out is not None and comparator_text is not None:
        comparator_out.parent.mkdir(parents=True, exist_ok=True)
        comparator_out.write_text(comparator_text, encoding="utf-8")
    if lakefile_path is not None and existing_lake is not None and updated_lake is not None and updated_lake != existing_lake:
        lakefile_path.write_text(updated_lake, encoding="utf-8")
    return 0
