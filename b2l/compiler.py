"""Top-level `bikeshed2lean` SpecCompiler orchestrating Pass 1 discovery, Pass 2 code generation, manifests, and `--check`."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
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
    _infer_params_from_tokens,
    _resolve_clause_type,
    _resolve_plain_type_phrase,
    _resolve_symbol_as_lean_type,
    _resolve_this_slot,
    _slice_header_param_tokens,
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
    clean_whitespace,
    collect_all_invariants,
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
    InvariantGroupItem,
    LookupTableMeta,
    compile_alias,
    compile_const,
    compile_enum,
    compile_invariant_group,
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
    invariant_subject_tokens,
    invariant_type_ref_name,
    parse_sum_ctors,
    validate_required_invariant_id,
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
    format_function_type,
    init_text_typeclass_env,
    is_bare_type_ctor,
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
        dfn
        for dfn in find_all(el, "dfn", ignored, stop_tags=frozenset({"ol", "ul", "dl", "table"}))
        if not _is_param_dfn(dfn)
    ]


@dataclass
class _AlgoEntry:
    """Pass-1 record for a non-manual algorithm, predicate, or state machine."""

    symbol: Symbol
    header_p: Element
    dfn_el: Element
    container_el: Element
    ol_el: Element | None
    inline_tokens: list[Tok] | None
    unit: ScopedUnit
    line: int
    explicit_params: bool
    explicit_effect: bool
    explicit_return_type: bool
    explicit_context_params: bool
    state_type: str | None
    parsed_stmts: list[Stmt] | None = None
    is_setter: bool = False
    is_manual: bool = False


@dataclass
class _InvariantGroupEntry:
    """Pass-1 record for a non-manual `<dfn lean-invariant>` + `<ul>` invariant group."""

    symbol: Symbol
    p_el: Element
    dfn_el: Element
    ul_el: Element
    line: int
    items: list[InvariantGroupItem] = field(default_factory=list)
    subject: Symbol | None = None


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
                    *(lean_import.module for lean_import in self.lean_imports),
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
        seen_manifest_paths: set[Path] = set()
        for manifest_path in [*(import_manifests or []), *discovered_manifests]:
            resolved_manifest_path = manifest_path.resolve()
            if resolved_manifest_path not in seen_manifest_paths:
                seen_manifest_paths.add(resolved_manifest_path)
                merged_manifests.append(resolved_manifest_path)
        self.import_manifests: list[Path] = merged_manifests

        self.registry = SymbolRegistry(self.loaded.shortname, self.namespace, self.source_name)
        self.registry.set_loaded_spec(self.loaded)
        self._loaded_manifests: list[dict[str, Any]] = []
        for manifest_path in self.import_manifests:
            self._loaded_manifests.append(self.registry.load_manifest(manifest_path))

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
        self._invariants_by_id: dict[str, Element] = {}
        self._invariant_groups: list[_InvariantGroupEntry] = []
        self._manual_invariant_groups: list[tuple[Symbol, Element, Element]] = []
        self._type_invariants: dict[str, tuple[Symbol, list[Element]]] = {}  # type_local_name -> (sym, [inv_el])
        self._all_dfn_p_map: dict[str, tuple[Element, Element]] = {}  # dfn_id -> (dfn_el, p_el)
        self._manual_sum_candidates: list[tuple[Symbol, Element, Element]] = []
        self._set_families: dict[str, list[tuple[Symbol, str, str]]] = {}  # family -> [(sym, ctor, elem_ty)]
        self._set_family_decls: dict[str, Symbol] = {}  # family -> family-declaration <dfn> Symbol
        self._set_family_deriving: dict[str, str] = {}
        self._grammar_comp = GrammarCompiler(self.registry, self.ignored, self.source_name)
        self._consumed_elements: set[int] = set()
        self._dfn_p_map: dict[str, Element] = {}
        self._lookup_tables: list[tuple[ScopedUnit, Element | None]] = []
        self._lookup_table_meta: dict[int, LookupTableMeta] = {}
        self._wrapper_type_els: list[tuple[Symbol, Element, Element]] = []
        self._potential_measure_paragraphs: list[tuple[Symbol, Element, Element]] = []
        self._deferred_set_family_members: list[tuple[Symbol, Element, Element, ScopedUnit]] = []
        self._deferred_ctor_value_types: list[tuple[Symbol, Element, Element]] = []
        self._manual_slot_els: list[tuple[Symbol, Element, Element]] = []
        self._slot_inferred_types: dict[str, str] = {}
        self._inferred_state_types: dict[str, str] = {}
        self._context_origin_lines: dict[str, int] = {}
        self._algo_entries: list[_AlgoEntry] = []
        self._manual_algo_entries: list[_AlgoEntry] = []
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
        for symbol in self.registry.local_symbols.values():
            if symbol.kind in ("set", "predicate", "alias", "lookup-table", "invariant"):
                known_preds.add(symbol.local_name)
        for symbol in self.registry.by_lean_name.values():
            if symbol.kind in ("set", "predicate", "alias", "lookup-table", "invariant"):
                known_preds.add(self.registry.ref_for_lean(symbol))

        idx = 0
        while idx < len(lines):
            match = def_re.match(lines[idx].strip())
            if not match:
                idx += 1
                continue
            name = match.group(1)
            local_symbol = self.registry.by_local_name.get(name)
            is_trackable = (
                (local_symbol is not None and local_symbol.kind in ("set", "predicate", "alias", "lookup-table", "invariant"))
                or name.endswith(".Invariant")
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
            for token in re.findall(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", body_text):
                if token != name and token in known_preds and token not in exact_deps:
                    exact_deps.append(token)
            self.registry.pred_deps[name] = exact_deps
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
        for i, block in enumerate(self._blocks):
            defs_i: set[str] = set()
            idents_i: set[str] = set()
            has_beq_i = False
            for lean_line in block:
                s = lean_line.strip()
                match = decl_re.match(s)
                if match:
                    name = match.group(1)
                    defs_i.add(name)
                    if name not in name_to_owner:
                        name_to_owner[name] = i
                    # Type/struct/inductive names may be referenced by bare head before `.`
                    if "." not in name and name not in name_to_owner:
                        name_to_owner[name] = i
                beq_match = beq_inst_re.match(s)
                if beq_match:
                    base_type = beq_match.group(1)
                    if self.namespace and base_type.startswith(self.namespace + "."):
                        base_type = base_type[len(self.namespace) + 1 :]
                    beq_owner.setdefault(base_type, i)
                if s and not s.startswith("/--") and not s.startswith("--"):
                    if "==" in s or "!=" in s or "BEq" in s:
                        has_beq_i = True
                    for token in ident_re.findall(s):
                        idents_i.add(token)
            block_defs.append(defs_i)
            block_idents.append(idents_i)
            block_has_beq_op.append(has_beq_i)

        # Build dependency edges `owner -> i` (owner must precede i)
        adjacency: list[list[int]] = [[] for _ in range(n)]
        indeg: list[int] = [0] * n
        deps_per_block: list[set[int]] = [set() for _ in range(n)]
        for i, block in enumerate(self._blocks):
            block_deps: set[int] = set()
            for lean_line in block:
                s = lean_line.strip()
                if not s or s.startswith("/--") or s.startswith("--"):
                    continue
                # Check dotted identifiers first (`Foo.bar`) and bare identifiers (`foo`)
                for token in re.findall(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", s):
                    # Strip leading `self.namespace.` if present
                    candidate = token
                    if self.namespace and candidate.startswith(self.namespace + "."):
                        candidate = candidate[len(self.namespace) + 1 :]
                    owner = name_to_owner.get(candidate)
                    if owner is not None and owner != i and candidate not in block_defs[i]:
                        block_deps.add(owner)
                    if "." in candidate:
                        head = candidate.split(".", 1)[0]
                        h_owner = name_to_owner.get(head)
                        if h_owner is not None and h_owner != i and head not in block_defs[i]:
                            block_deps.add(h_owner)
                for token in ident_re.findall(s):
                    owner = name_to_owner.get(token)
                    if owner is not None and owner != i and token not in block_defs[i]:
                        block_deps.add(owner)
            deps_per_block[i] = block_deps

        # Ensure `instance : BEq <T>` precedes any later block (outside its own dependencies) that uses `==`/`!=` on `<T>`
        # or defines `instance : BEq <Outer>` for a struct referencing `<T>`.
        if beq_owner:
            def _ancestors(node: int) -> set[int]:
                seen_ancestors: set[int] = set()
                ancestor_stack = list(deps_per_block[node])
                while ancestor_stack:
                    cur_ancestor = ancestor_stack.pop()
                    if cur_ancestor not in seen_ancestors:
                        seen_ancestors.add(cur_ancestor)
                        ancestor_stack.extend(deps_per_block[cur_ancestor])
                return seen_ancestors

            for base_type_name, beq_idx in beq_owner.items():
                ancestor = _ancestors(beq_idx)
                base_type_owner = name_to_owner.get(base_type_name)
                for j in range(n):
                    if j == beq_idx or j in ancestor or beq_idx in deps_per_block[j]:
                        continue
                    if not block_has_beq_op[j]:
                        continue
                    # Direct mention of `bt_name` OR transitive type dependency (e.g. outer struct with field of type `bt_name`).
                    mentions_base_type = base_type_name in block_idents[j] or (base_type_owner is not None and base_type_owner in _ancestors(j))
                    if mentions_base_type:
                        deps_per_block[j].add(beq_idx)

        for i in range(n):
            for dep in sorted(deps_per_block[i]):
                adjacency[dep].append(i)
                indeg[i] += 1

        # Kahn's algorithm with min-heap on original document index for stable document-order tie-breaking
        heap: list[int] = [i for i in range(n) if indeg[i] == 0]
        heapq.heapify(heap)
        order: list[int] = []
        emitted = [False] * n
        while len(order) < n:
            if heap:
                node_idx = heapq.heappop(heap)
            else:
                # Cycle fallback: emit earliest remaining block in document order
                node_idx = next(i for i in range(n) if not emitted[i])
            if emitted[node_idx]:
                continue
            emitted[node_idx] = True
            order.append(node_idx)
            for v in adjacency[node_idx]:
                indeg[v] -= 1
                if indeg[v] == 0 and not emitted[v]:
                    heapq.heappush(heap, v)

        for idx in order:
            block = self._blocks[idx]
            for lean_line in block:
                self.out_lines.append(lean_line)
            if block and block[-1] != "":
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

        for lean_import in self.lean_imports:
            package = lean_import.module.split(".", 1)[0]
            matched_manifests: list[dict[str, Any]] = []
            for mdata in self._loaded_manifests:
                manifest_namespace = str(mdata.get("namespace") or "")
                manifest_module = str(mdata.get("module") or "")
                if (
                    manifest_namespace == lean_import.module
                    or manifest_namespace.split(".", 1)[0] == package
                    or manifest_module == lean_import.module
                    or manifest_module.split(".", 1)[0] == package
                ):
                    matched_manifests.append(mdata)
                    continue
                symbols = mdata.get("symbols") or {}
                if isinstance(symbols, dict) and any(
                    str(symbol_data.get("lean_name") or "").startswith((f"{lean_import.module}.", f"{package}."))
                    for symbol_data in symbols.values()
                    if isinstance(symbol_data, dict)
                ):
                    matched_manifests.append(mdata)

            cand_specs: set[str] = set()
            cand_urls: set[str] = set()
            if matched_manifests:
                for mdata in matched_manifests:
                    spec_name = str(mdata.get("spec") or "").strip().lower()
                    if spec_name:
                        cand_specs.add(spec_name)
                    for base_url in mdata.get("base_urls") or []:
                        if base_url and str(base_url).strip():
                            cand_urls.add(str(base_url).strip().split("#", 1)[0].rstrip("/"))
            else:
                cand_specs.add(package.lower())

            if (cand_specs & norm_keys) or (cand_urls & norm_urls):
                continue

            spec_desc = ", ".join(sorted(cand_specs)) if cand_specs else package.lower()
            raise CompileError(
                f"Lean-Import '{lean_import.module}' (spec '{spec_desc}') is not cited as a normative reference in '{self.source_name}'. "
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
            for child in container.children:
                if not isinstance(child, Element):
                    continue
                level = heading_levels.get(child.tag)
                if level is not None:
                    while heading_stack and heading_stack[-1][0] >= level:
                        heading_stack.pop()
                    base_ign = heading_stack[-1][1] if heading_stack else parent_ignored
                    if el_has_attr(child, "data-lean-ignore"):
                        heading_stack.append((level, True))
                    elif base_ign and el_has_lean_attr(child):
                        heading_stack.append((level, False))
                    cur_ign = heading_stack[-1][1] if heading_stack else parent_ignored
                    if (
                        not cur_ign
                        and not is_ignored(child, self.ignored)
                        and el_has_attr(child, "data-lean-aliasing-note")
                        and el_text(child, self.ignored).strip()
                    ):
                        return True
                    continue
                cur_ign = heading_stack[-1][1] if heading_stack else parent_ignored
                if walk(child, cur_ign):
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
                for symbol_id, symbol_dict in (mdata.get("symbols") or {}).items():
                    if isinstance(symbol_dict, dict) and symbol_dict.get("aliasing") == "alias-via-store":
                        raise CompileError(
                            f"Imported symbol '{mspec}#{symbol_id}' declares 'aliasing: alias-via-store', "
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
            self.registry,
            self.ignored,
            theorem_class=self.loaded.theorem_class,
            source_name=self.source_name,
            namespace=self.namespace,
        )
        lean_code = "\n".join(self.out_lines).rstrip() + "\n"
        manifest = self.registry.build_manifest(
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
        namespace_path = Path(*self.namespace.split("."))
        shortname = self.loaded.shortname or self.source_path.stem
        return (
            self.lean_root_dir / namespace_path / "Generated.lean",
            self.lean_root_dir / f"{shortname}.lean-manifest.json",
            self.lean_root_dir / namespace_path / "Challenge.lean",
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
        for lean_import in self.imports:
            self._emit(f"public import {lean_import}")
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
        explicit_dfn_kind = el_attr(dfn, "data-lean-kind")
        if explicit_dfn_kind:
            return explicit_dfn_kind
        if el_attr(dfn, "data-dfn-type") == "lean-invariant":
            return "invariant"
        k = el_attr(unit.el, "data-lean-kind") or unit.scope.kind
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

    def _index_all_invariants(self) -> None:
        """Index every non-ignored `.invariant` element (standalone and inside lists) by `id`."""
        for invariant_el in collect_all_invariants(
            self.loaded.root,
            self.ignored,
            invariant_class=self.loaded.invariant_class,
        ):
            invariant_id = validate_required_invariant_id(invariant_el, source=self.source_name)
            if invariant_id in self._invariants_by_id:
                prev_line = el_line(self._invariants_by_id[invariant_id])
                raise CompileError(
                    f"Duplicate `.{self.loaded.invariant_class}` element `id` {invariant_id!r} (previously defined at line {prev_line}).",
                    source=self.source_name,
                    line=el_line(invariant_el),
                )
            self._invariants_by_id[invariant_id] = invariant_el

    def _pass1_discover(self) -> None:
        self._index_all_invariants()
        # Index all `<dfn id=...>` inside `<p>` blocks (including non-Lean intermediate union concepts)
        for all_paras in find_all(self.loaded.root, "p", self.ignored):
            for all_dfns in _dfn_list(all_paras, self.ignored):
                field_id = (all_dfns.get("id") or "").strip()
                if field_id and field_id not in self._all_dfn_p_map:
                    self._all_dfn_p_map[field_id] = (all_dfns, all_paras)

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
            unit_kind = self._container_kind(unit)
            if tag in ("table", "dl", "ul") and unit_kind == "enum":
                self._discover_enum(unit)
                prev_p = None
                continue

            # 1b. Struct `<dl lean-kind="struct" lean-name="...">`
            if tag == "dl" and unit_kind == "struct":
                self._discover_struct_dl(unit)
                prev_p = None
                continue

            # 2. Lookup table (`<table>`)
            if tag == "table" and unit_kind == "lookup-table":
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
                for dfn in find_all(el, "dfn", self.ignored, stop_tags=frozenset({"ol", "ul", "dl", "table"})):
                    if el_has_lean_attr(dfn):
                        host_param = dfn.parent if dfn.parent is not None else el
                        self._register_dfn_symbol(dfn, host_param, unit, has_ol=False, container_el=el)
                prev_p = None
                continue

            prev_p = None

        # Pass 1a0: Infer wrapper-type `refined_base` and nominal `SeqLike` element types from prose
        for wrapper_symbol, wp_el, wd_el in self._wrapper_type_els:
            self._infer_wrapper_refined_base(wrapper_symbol, wp_el, wd_el)
            self._infer_nominal_seq_elem_type(wrapper_symbol, wp_el, wd_el)

        # Pass 1a0a: Infer constructors for manual sum types (`A <T> is a <V1>, ..., or a <Vk>.`)
        self._infer_manual_sum_ctors()

        # Pass 1a0b: Fallback set-family membership resolution (`is a(n) <set-family-ref>`) for forward/cross links
        for member_symbol, member_p_el, md_el, munit in self._deferred_set_family_members:
            if member_symbol.member_of:
                continue
            family_symbol = self._infer_set_family_member_of(member_p_el, md_el)
            if family_symbol:
                member_symbol.member_of = family_symbol
                ctor = member_symbol.ctor or bs_lean.deriveLeanName(
                    member_symbol.link_texts[0] if member_symbol.link_texts else member_symbol.local_name, "const"
                )
                elem_type = el_attr(md_el, "data-lean-type") or el_attr(member_p_el, "data-lean-type") or munit.scope.elem_type or "Char"
                self._set_families.setdefault(family_symbol, []).append((member_symbol, ctor, elem_type))
                deriving_list = el_attr(md_el, "data-lean-deriving") or el_attr(member_p_el, "data-lean-deriving")
                if deriving_list:
                    self._set_family_deriving[family_symbol] = deriving_list

        # Pass 1a0c: Resolve lookup-table columns, symbols, types, and fallback values from `<th><a>`, prose, and cells
        for table_unit, table_prev_p in self._lookup_tables:
            table_el = table_unit.el
            meta = infer_lookup_table_meta(table_el, self.registry, self.ignored, self.source_name, self._dfn_p_map, table_prev_p)
            if meta.key_symbol is not None:
                meta.key_symbol.kind = "lookup-table"
                meta.key_symbol.params = [ParamSpec(name="key", type=meta.key_type)]
                meta.key_symbol.return_type = "Bool"
                meta.key_symbol.type = f"{meta.key_type} → Bool"
            if meta.val_symbol is not None:
                meta.val_symbol.kind = "lookup-table"
                meta.val_symbol.params = [ParamSpec(name="key", type=meta.key_type)]
                meta.val_symbol.return_type = meta.val_type
                meta.val_symbol.type = f"{meta.key_type} → {meta.val_type}"
            elif meta.key_symbol is None:
                table_name = el_attr(table_el, "data-lean-name")
                if table_name:
                    table_id = (table_el.get("id") or f"lean-lookup-{table_name.lower()}").strip()
                    target_symbol = Symbol(
                        spec=self.loaded.shortname,
                        id=table_id,
                        lean_name=bs_lean.qualifyLeanName(table_name, self.namespace),
                        local_name=table_name,
                        kind="lookup-table",
                        module=self.module,
                        link_texts=[table_name],
                        params=[ParamSpec(name="key", type=meta.key_type)],
                        return_type=meta.val_type,
                        type=f"{meta.key_type} → {meta.val_type}",
                        data_lean_attrs=extract_data_lean_attrs(table_el),
                    )
                    self.registry.register(target_symbol, is_local=True)
                    meta.val_symbol = target_symbol
            self._lookup_table_meta[id(table_el)] = meta

        # Pass 1a0d: Auto-detect grammar piece-count measure paragraphs (`The <dfn>...</dfn> of a <rule> is the number of ...`)
        if self._grammar_comp.order_added:
            for _, member_p_el, md_el in self._potential_measure_paragraphs:
                if self._grammar_comp.is_measure_paragraph(member_p_el, md_el):
                    self._grammar_comp.register_measure_paragraph(member_p_el, md_el)

        # Pass 1a: Parse prose sum-type alternatives now that all local & imported types are registered
        for p_el, dfn_el, struct_symbol in self._sum_els.values():
            parse_sum_ctors(p_el, dfn_el, struct_symbol, self.registry, self.ignored, self.source_name)

        # Pass 1a2: Resolve `<dfn lean-invariant>` + `<ul>` groups and unclaimed standalone `.invariant` blocks
        self._resolve_invariants()

        # Pass 1a8: Infer `value_type` for constructor `<dfn lean-ctor="...">` followed by `optionally with a(n) <type-ref>`
        for ctor_symbol, container_p_el, cd_el in self._deferred_ctor_value_types:
            if ctor_symbol.value_type:
                continue
            inferred_value_type = self._infer_ctor_value_type(ctor_symbol, container_p_el, cd_el)
            if inferred_value_type:
                ctor_symbol.value_type = inferred_value_type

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
        for algo_entry in self._algo_entries:
            symbol = algo_entry.symbol
            if algo_entry.ol_el is None or symbol.kind == "state-machine" or symbol.effect == "state-machine":
                continue
            if symbol.kind not in ("algorithm", "predicate"):
                continue
            imp_parser = ImperativeParser(self.registry, self.ignored, self.source_name, active_error_type=symbol.error_type)
            try:
                ol_stmts = imp_parser.parse_ol(algo_entry.ol_el)
            except CompileError:
                continue
            lead_asserts = []
            for stmt in ol_stmts:
                if stmt.kind == "assert":
                    lead_asserts.append(stmt)
                else:
                    break
            if not lead_asserts:
                continue
            arm_env: dict[str, str] = {}
            for param in symbol.params:
                if not param.implicit and not param.instance and not is_proof_param(param):
                    arm_env[param.name] = param.name
                    arm_env[f"_ty_{param.name}"] = param.type
            temp_expr_compiler = ExprCompiler(self.registry, self.source_name)
            existing_val_params = [param for param in symbol.params if not is_proof_param(param)]
            existing_proof_params = [param for param in symbol.params if is_proof_param(param)]
            existing_proof_norm = {param.type.replace(" ", "") for param in existing_proof_params}
            new_proof_params: list[ParamSpec] = []
            used_pnames = {param.name for param in symbol.params}
            for idx_a, stmt_a in enumerate(lead_asserts):
                info = compile_assert_prop(stmt_a.data["toks"], arm_env, temp_expr_compiler, self.registry, stmt_a.line, self.source_name)
                if info.prop.replace(" ", "") not in existing_proof_norm:
                    pred_name = "precondition" if len(lead_asserts) == 1 else f"precondition{idx_a + 1}"
                    if pred_name in used_pnames:
                        pred_name = f"precondition{idx_a + 1}"
                    used_pnames.add(pred_name)
                    new_proof_params.append(ParamSpec(name=pred_name, type=info.prop))
                    existing_proof_norm.add(info.prop.replace(" ", ""))
            symbol.params = existing_val_params + existing_proof_params + new_proof_params

        # Pass 1c: Initial set/predicate deps (later refined to exact Lean-body deps in `_update_pred_deps_from_emitted`)
        for pred_symbol, para_el in self._pred_dep_els:
            deps: list[str] = []
            for algo_el in find_all(para_el, "a", self.ignored):
                href = algo_el.get("href") or ""
                resolved_symbol = self.registry.resolve_href(href)
                if resolved_symbol is not None and resolved_symbol.kind in ("set", "predicate") and not resolved_symbol.refined_type:
                    dep_name = self.registry.ref_for_lean(resolved_symbol)
                    if dep_name != pred_symbol.local_name and dep_name not in deps:
                        deps.append(dep_name)
            if deps:
                self.registry.record_pred_deps(pred_symbol.local_name, deps)

    def _is_local_invariant_subject(self, symbol: Symbol | None) -> bool:
        if symbol is None or symbol.spec != self.loaded.shortname:
            return False
        if symbol.kind == "struct" and symbol.field_name is None:
            return True
        return symbol.kind in ("sum", "type") and bool(symbol.ctors)

    def _parse_invariant_group_items(
        self,
        group: _InvariantGroupEntry,
        claimed_invariant_ids: set[str],
    ) -> tuple[list[InvariantGroupItem], list[Symbol]]:
        """Parse and validate `<ul>` `<li>` entries for one `<dfn lean-invariant>` group."""
        items: list[InvariantGroupItem] = []
        subject_hints: list[Symbol] = []
        seen_anchors: set[str] = set()
        forbidden_ref_prose_re = re.compile(r"\b(?:if|when|unless|not|never|only|or)\b", flags=re.I)

        for child in group.ul_el.children:
            if not isinstance(child, Element):
                continue
            if el_has_attr(child, "data-lean-ignore") or is_ignored(child, self.ignored):
                continue
            if child.tag != "li":
                raise CompileError(
                    f"Invariant group `{group.symbol.local_name}` `<ul>` may only contain `<li>` items (found `<{child.tag}>`).",
                    source=self.source_name,
                    line=el_line(child) or group.line,
                )

        for li in direct_children(group.ul_el, "li", self.ignored):
            if el_has_attr(li, "data-lean-ignore"):
                continue
            li_line = el_line(li) or group.line

            # Case 1: `<li class="invariant">` directly
            if self._is_invariant_el(li):
                invariant_id = validate_required_invariant_id(li, source=self.source_name)
                if invariant_id in seen_anchors:
                    raise CompileError(
                        f"Invariant group `{group.symbol.local_name}` lists `#{invariant_id}` more than once.",
                        source=self.source_name,
                        line=li_line,
                    )
                seen_anchors.add(invariant_id)
                claimed_invariant_ids.add(invariant_id)
                items.append(
                    InvariantGroupItem(
                        kind="inline_invariant",
                        line=li_line,
                        invariant_el=li,
                        anchor_id=invariant_id,
                    )
                )
                continue

            active_children = [
                child
                for child in li.children
                if isinstance(child, Element)
                and not el_has_attr(child, "data-lean-ignore")
                and not is_ignored(child, self.ignored)
            ]
            ignored_invariant_children = [
                child
                for child in li.children
                if isinstance(child, Element)
                and el_has_attr(child, "data-lean-ignore")
                and self._is_invariant_el(child)
            ]
            direct_text = "".join(child for child in li.children if isinstance(child, str)).strip()
            if not active_children and not direct_text and ignored_invariant_children:
                continue

            inline_invariant_children = [child for child in active_children if self._is_invariant_el(child)]
            if len(inline_invariant_children) > 1:
                raise CompileError(
                    f"Invariant group `<li>` must contain a single `.{self.loaded.invariant_class}` element "
                    f"(found {len(inline_invariant_children)}); split into separate `<li>` items.",
                    source=self.source_name,
                    line=li_line,
                )
            if len(inline_invariant_children) == 1:
                if len(active_children) > 1 or direct_text:
                    raise CompileError(
                        f"Invariant group `<li>` containing an inline `.{self.loaded.invariant_class}` element "
                        "must not contain extra sibling content.",
                        source=self.source_name,
                        line=li_line,
                    )
                invariant_el = inline_invariant_children[0]
                invariant_id = validate_required_invariant_id(invariant_el, source=self.source_name)
                if invariant_id in seen_anchors:
                    raise CompileError(
                        f"Invariant group `{group.symbol.local_name}` lists `#{invariant_id}` more than once.",
                        source=self.source_name,
                        line=li_line,
                    )
                seen_anchors.add(invariant_id)
                claimed_invariant_ids.add(invariant_id)
                items.append(
                    InvariantGroupItem(
                        kind="inline_invariant",
                        line=el_line(invariant_el) or li_line,
                        invariant_el=invariant_el,
                        anchor_id=invariant_id,
                    )
                )
                continue

            # Reject nested `.invariant` hidden inside sub-containers
            for descendant in li.iterElements():
                if descendant is li:
                    continue
                if el_has_attr(descendant, "data-lean-ignore") or is_ignored(descendant, self.ignored):
                    continue
                if self._is_invariant_el(descendant):
                    raise CompileError(
                        f"Nested `.{self.loaded.invariant_class}` inside `<{descendant.tag}>` must be a direct child of `<li>`.",
                        source=self.source_name,
                        line=el_line(descendant) or li_line,
                    )

            # Reference `<li>`: allow inline prose directly in `<li>` or wrapped in a single `<p>`
            block_children = [child for child in active_children if child.tag in ("p", "ul", "ol", "div", "table", "dl")]
            if len(block_children) > 1 or (len(block_children) == 1 and (block_children[0].tag != "p" or len(active_children) > 1 or direct_text)):
                raise CompileError(
                    f"Invariant group reference `<li>` in `{group.symbol.local_name}` must contain a single inline reference (not multiple blocks or nested lists).",
                    source=self.source_name,
                    line=li_line,
                )
            content_el = block_children[0] if block_children else li
            tokens = tokenize_inline(content_el, self.ignored)

            invariant_refs: list[tuple[str, Element]] = []
            group_refs: list[Symbol] = []
            other_refs: list[tuple[Tok, Symbol | None]] = []
            for token in tokens:
                if token.kind != "ref":
                    continue
                href = token.href
                if href.startswith("#") and href[1:] in self._invariants_by_id:
                    invariant_refs.append((href[1:], self._invariants_by_id[href[1:]]))
                    continue
                resolved = self.registry.resolve_token(token, li_line, required=False)
                if resolved is not None and resolved.kind == "invariant":
                    group_refs.append(resolved)
                    continue
                if href.startswith(f"#{self.loaded.invariant_class}-") or href.startswith("#invariant-"):
                    raise CompileError(
                        f"Broken invariant reference `{href}` in invariant group `{group.symbol.local_name}`.",
                        source=self.source_name,
                        line=li_line,
                    )
                other_refs.append((token, resolved))

            total_targets = len(invariant_refs) + len(group_refs)
            if total_targets == 0:
                raise CompileError(
                    f"Invariant group `<li>` in `{group.symbol.local_name}` must contain an inline `.{self.loaded.invariant_class}` element, "
                    f"a link to an `.{self.loaded.invariant_class}` `#id`, or a link to a `<dfn lean-invariant>` group: "
                    f"{clean_whitespace(el_text(li, self.ignored))[:100]!r}",
                    source=self.source_name,
                    line=li_line,
                )
            if total_targets > 1:
                raise CompileError(
                    f"Invariant group `<li>` in `{group.symbol.local_name}` must reference a single invariant or invariant group "
                    f"(found {total_targets}); split into separate `<li>` items.",
                    source=self.source_name,
                    line=li_line,
                )

            non_ref_text = " ".join(token.val for token in tokens if token.kind == "text")
            if forbidden_ref_prose_re.search(non_ref_text):
                raise CompileError(
                    f"Conditional, negated, or disjunctive prose in invariant group `{group.symbol.local_name}` must be written as a `.{self.loaded.invariant_class}` element: "
                    f"{clean_whitespace(el_text(li, self.ignored))[:100]!r}",
                    source=self.source_name,
                    line=li_line,
                )
            for other_token, other_symbol in other_refs:
                if other_symbol is None:
                    continue
                if self._is_local_invariant_subject(other_symbol):
                    subject_hints.append(other_symbol)
                else:
                    raise CompileError(
                        f"Invariant group reference `<li>` in `{group.symbol.local_name}` references non-subject symbol `{other_symbol.local_name}` (`{other_token.val}`); "
                        f"write conditional or field constraints as a `.{self.loaded.invariant_class}` element.",
                        source=self.source_name,
                        line=li_line,
                    )

            if invariant_refs:
                fragment, target_el = invariant_refs[0]
                if fragment in seen_anchors:
                    raise CompileError(
                        f"Invariant group `{group.symbol.local_name}` references `#{fragment}` more than once.",
                        source=self.source_name,
                        line=li_line,
                    )
                seen_anchors.add(fragment)
                claimed_invariant_ids.add(fragment)
                items.append(
                    InvariantGroupItem(
                        kind="invariant_ref",
                        line=li_line,
                        invariant_el=target_el,
                        anchor_id=fragment,
                    )
                )
            else:
                target_group = group_refs[0]
                if target_group.id in seen_anchors:
                    raise CompileError(
                        f"Invariant group `{group.symbol.local_name}` references `{target_group.local_name}` (`#{target_group.id}`) more than once.",
                        source=self.source_name,
                        line=li_line,
                    )
                seen_anchors.add(target_group.id)
                items.append(
                    InvariantGroupItem(
                        kind="group_ref",
                        line=li_line,
                        group_symbol=target_group,
                        anchor_id=target_group.id,
                    )
                )

        if not items:
            raise CompileError(
                f"Invariant group `{group.symbol.local_name}` has an empty `<ul>` (no non-ignored invariants).",
                source=self.source_name,
                line=group.line,
            )
        return items, subject_hints

    def _topo_sort_invariant_groups(
        self,
        groups: list[_InvariantGroupEntry],
        deps_by_id: dict[str, list[str]],
    ) -> list[_InvariantGroupEntry]:
        """Topologically sort invariant groups (dependencies first) with strict cycle detection."""
        group_by_id = {group.symbol.id: group for group in groups}
        visit_state: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=done
        ordered: list[_InvariantGroupEntry] = []
        path: list[str] = []

        def dfs(group_id: str) -> None:
            state = visit_state.get(group_id, 0)
            if state == 2:
                return
            if state == 1:
                cycle_start = path.index(group_id)
                cycle_ids = path[cycle_start:] + [group_id]
                cycle_names = " -> ".join(group_by_id[member_id].symbol.local_name for member_id in cycle_ids)
                raise CompileError(
                    f"Cyclic invariant group dependency detected: {cycle_names}.",
                    source=self.source_name,
                    line=group_by_id[group_id].line,
                )
            visit_state[group_id] = 1
            path.append(group_id)
            for dep_id in deps_by_id.get(group_id, []):
                if dep_id in group_by_id:
                    dfs(dep_id)
            path.pop()
            visit_state[group_id] = 2
            ordered.append(group_by_id[group_id])

        for group in groups:
            dfs(group.symbol.id)
        return ordered

    def _resolve_invariants(self) -> None:
        """Pass 1a2: Resolve `<dfn lean-invariant>` + `<ul>` groups, cycle-check/topo-sort them, and aggregate unclaimed standalone `.invariant` blocks."""
        # 1. Populate subject metadata on any manual `<dfn lean-invariant lean-manual="...">` symbols
        for manual_symbol, manual_p_el, _ in self._manual_invariant_groups:
            manual_subject: Symbol | None = None
            explicit_param_list = explicit_params(manual_symbol.params)
            if explicit_param_list and explicit_param_list[0].type:
                candidate_type = explicit_param_list[0].type.strip()
                candidate_symbol = self.registry.find_by_type_name(candidate_type) or self.registry.by_local_name.get(
                    candidate_type.split(".")[-1]
                )
                if self._is_local_invariant_subject(candidate_symbol):
                    manual_subject = candidate_symbol
            if manual_subject is None:
                manual_subject = find_invariant_subject(manual_p_el, self.registry, self.ignored)
            if manual_subject is not None:
                subject_type = invariant_type_ref_name(manual_subject, self.registry)
                manual_symbol.unit_meta = dict(manual_symbol.unit_meta or {})
                manual_symbol.unit_meta["inv_subject_type"] = manual_subject.local_name
                if not manual_symbol.params:
                    manual_symbol.params = [
                        ParamSpec(name="record" if manual_subject.kind == "struct" else "value", type=subject_type)
                    ]
                if not manual_symbol.type:
                    manual_symbol.type = f"{subject_type} → Prop"

        # 2. Parse each non-manual `<dfn lean-invariant>` group's `<ul>`
        claimed_invariant_ids: set[str] = set()
        group_hints: dict[str, list[Symbol]] = {}
        for group in self._invariant_groups:
            items, hints = self._parse_invariant_group_items(group, claimed_invariant_ids)
            group.items = items
            group_hints[group.symbol.id] = hints

        # 3. Direct subject inference + initial dependency graph (for early cycle detection)
        group_by_id: dict[str, _InvariantGroupEntry] = {group.symbol.id: group for group in self._invariant_groups}
        deps_by_id: dict[str, list[str]] = {group.symbol.id: [] for group in self._invariant_groups}

        def add_dep(src_id: str, dst_id: str) -> None:
            if dst_id in group_by_id and dst_id not in deps_by_id[src_id]:
                deps_by_id[src_id].append(dst_id)

        for group in self._invariant_groups:
            direct_subjects: list[Symbol] = []
            for item in group.items:
                if item.kind == "group_ref":
                    assert item.group_symbol is not None
                    add_dep(group.symbol.id, item.group_symbol.id)
                else:
                    assert item.invariant_el is not None
                    subject = find_invariant_subject(item.invariant_el, self.registry, self.ignored)
                    if subject is None:
                        raise CompileError(
                            f"Invariant `#{item.anchor_id}` in group `{group.symbol.local_name}` does not reference a local `struct` or `sum` type.",
                            source=self.source_name,
                            line=el_line(item.invariant_el) or item.line,
                        )
                    direct_subjects.append(subject)
                    for anchor_el in find_all(item.invariant_el, "a", self.ignored):
                        if anchor_el.classes and "self-link" in anchor_el.classes:
                            continue
                        ref_symbol = self.registry.resolve_href(anchor_el.get("href") or "")
                        if ref_symbol is not None and ref_symbol.kind == "invariant" and ref_symbol.id in group_by_id:
                            add_dep(group.symbol.id, ref_symbol.id)

            all_direct = direct_subjects + group_hints.get(group.symbol.id, [])
            if all_direct:
                first_subject = all_direct[0]
                for other_subject in all_direct[1:]:
                    if other_subject.id != first_subject.id:
                        raise CompileError(
                            f"Invariant group `{group.symbol.local_name}` mixes invariants for different types: "
                            f"`{first_subject.local_name}` and `{other_subject.local_name}`.",
                            source=self.source_name,
                            line=group.line,
                        )
                group.subject = first_subject

        # Catch pure `group_ref` / direct invariant-link cycles before subject propagation
        if self._invariant_groups:
            self._topo_sort_invariant_groups(self._invariant_groups, deps_by_id)

        # 4. Propagate subjects across `group_ref` edges until fixpoint
        def _symbol_subject(symbol: Symbol) -> Symbol | None:
            if symbol.id in group_by_id:
                return group_by_id[symbol.id].subject
            subject_name = (symbol.unit_meta or {}).get("inv_subject_type")
            if isinstance(subject_name, str) and subject_name:
                found = self.registry.find_by_type_name(subject_name) or self.registry.by_local_name.get(
                    subject_name.split(".")[-1]
                )
                if self._is_local_invariant_subject(found):
                    return found
            explicit_param_list = explicit_params(symbol.params)
            if explicit_param_list and explicit_param_list[0].type:
                candidate_type = explicit_param_list[0].type.strip()
                found = self.registry.find_by_type_name(candidate_type) or self.registry.by_local_name.get(
                    candidate_type.split(".")[-1]
                )
                if self._is_local_invariant_subject(found):
                    return found
            return None

        changed = True
        while changed:
            changed = False
            for group in self._invariant_groups:
                for item in group.items:
                    if item.kind != "group_ref" or item.group_symbol is None:
                        continue
                    ref_subject = _symbol_subject(item.group_symbol)
                    if ref_subject is None:
                        continue
                    if group.subject is None:
                        group.subject = ref_subject
                        changed = True
                    elif group.subject.id != ref_subject.id:
                        raise CompileError(
                            f"Invariant group `{group.symbol.local_name}` (subject `{group.subject.local_name}`) "
                            f"cannot include invariant group `{item.group_symbol.local_name}` (subject `{ref_subject.local_name}`).",
                            source=self.source_name,
                            line=item.line,
                        )

        for group in self._invariant_groups:
            if group.subject is None:
                intro_subject = find_invariant_subject(group.p_el, self.registry, self.ignored)
                if intro_subject is not None:
                    group.subject = intro_subject
            if group.subject is None:
                raise CompileError(
                    f"Invariant group `{group.symbol.local_name}` could not determine its subject `struct` or `sum` type.",
                    source=self.source_name,
                    line=group.line,
                )
            subject_type = invariant_type_ref_name(group.subject, self.registry)
            group.symbol.unit_meta = dict(group.symbol.unit_meta or {})
            group.symbol.unit_meta["inv_subject_type"] = group.subject.local_name
            group.symbol.params = [
                ParamSpec(name="record" if group.subject.kind == "struct" else "value", type=subject_type)
            ]
            group.symbol.return_type = "Prop"
            group.symbol.type = f"{subject_type} → Prop"

        # 5. Process unclaimed standalone `.invariant` blocks (fallback `<Type>.Invariant`)
        explicit_default_by_subject: dict[str, _InvariantGroupEntry] = {}
        for group in self._invariant_groups:
            assert group.subject is not None
            if group.symbol.local_name == f"{group.subject.local_name}.Invariant":
                explicit_default_by_subject[group.subject.local_name] = group

        for invariant_unit in self._invariant_units:
            invariant_id = validate_required_invariant_id(invariant_unit.el, source=self.source_name)
            if invariant_id in claimed_invariant_ids:
                continue
            subject = find_invariant_subject(invariant_unit.el, self.registry, self.ignored)
            if subject is not None:
                if subject.local_name in explicit_default_by_subject:
                    conflict_group = explicit_default_by_subject[subject.local_name]
                    raise CompileError(
                        f"Unclaimed standalone `.{self.loaded.invariant_class}` (`#{invariant_id}`) for `{subject.local_name}` "
                        f"conflicts with explicit invariant group `{conflict_group.symbol.local_name}` (`#{conflict_group.symbol.id}`); "
                        f"reference `#{invariant_id}` from that group's `<ul>` or mark it `lean-ignore`.",
                        source=self.source_name,
                        line=el_line(invariant_unit.el),
                    )
                entry = self._type_invariants.get(subject.local_name)
                if entry is None:
                    self._type_invariants[subject.local_name] = (subject, [invariant_unit.el])
                else:
                    entry[1].append(invariant_unit.el)
            elif invariant_unit.scope.opted_in:
                raise CompileError(
                    f"Opted-in `.{self.loaded.invariant_class}` block does not reference a local `struct` or `sum` type: "
                    f"{clean_whitespace(el_text(invariant_unit.el, self.ignored))[:100]!r}",
                    source=self.source_name,
                    line=el_line(invariant_unit.el),
                )

        # 6. Assign canonical `subject.invariant_fn` without letting extension groups overwrite base invariants
        subjects_by_id: dict[str, Symbol] = {}
        for group in self._invariant_groups:
            assert group.subject is not None
            subjects_by_id[group.subject.id] = group.subject
        for subject, _ in self._type_invariants.values():
            subjects_by_id[subject.id] = subject

        for subject in subjects_by_id.values():
            if subject.local_name in explicit_default_by_subject:
                subject.invariant_fn = explicit_default_by_subject[subject.local_name].symbol.local_name
            elif subject.local_name in self._type_invariants:
                subject.invariant_fn = f"{subject.local_name}.Invariant"
            else:
                subject_groups = [
                    group
                    for group in self._invariant_groups
                    if group.subject is not None and group.subject.id == subject.id
                ]
                same_subject_ids = {group.symbol.id for group in subject_groups}
                base_groups = [
                    group
                    for group in subject_groups
                    if not any(
                        item.kind == "group_ref"
                        and item.group_symbol is not None
                        and item.group_symbol.id in same_subject_ids
                        for item in group.items
                    )
                ]
                if len(base_groups) == 1:
                    subject.invariant_fn = base_groups[0].symbol.local_name

        # 7. Add Form V1 type-based invariant edges (`satisfies ... <Type> invariants`) and topologically sort
        group_id_by_local_name = {group.symbol.local_name: group.symbol.id for group in self._invariant_groups}
        for group in self._invariant_groups:
            for item in group.items:
                if item.invariant_el is None:
                    continue
                invariant_tokens = invariant_subject_tokens(item.invariant_el, self.ignored)
                after_satisfies = ExprCompiler._tokens_after_regex(invariant_tokens, r"\bsatisfies\b")
                if not after_satisfies:
                    continue
                after_text = " ".join(token.val.lower() for token in after_satisfies if token.kind == "text")
                if "invariant" not in after_text:
                    continue
                for token in after_satisfies:
                    if token.kind != "ref":
                        continue
                    ref_symbol = self.registry.resolve_token(token, item.line, required=False)
                    if ref_symbol is not None and ref_symbol.invariant_fn and ref_symbol.invariant_fn in group_id_by_local_name:
                        add_dep(group.symbol.id, group_id_by_local_name[ref_symbol.invariant_fn])

        if self._invariant_groups:
            self._invariant_groups = self._topo_sort_invariant_groups(self._invariant_groups, deps_by_id)

    def _discover_heading_dfn(self, unit: ScopedUnit) -> None:
        heading_el = unit.el
        if el_has_attr(heading_el, "data-algorithm"):
            header_p: Element | None = None
            ol_el: Element | None = None
            for next_el in unit.following:
                if next_el.tag == "ol":
                    ol_el = next_el
                    break
                if next_el.tag == "p":
                    header_p = next_el
            self._register_dfn_symbol(
                heading_el,
                header_p if header_p is not None else heading_el,
                unit,
                has_ol=ol_el is not None,
                container_el=heading_el,
                ol_el=ol_el,
            )
            return
        self._register_dfn_symbol(heading_el, heading_el, unit, has_ol=False, container_el=heading_el)

    def _discover_struct_dl(self, unit: ScopedUnit) -> None:
        dl = unit.el
        line = el_line(dl)
        struct_name = el_attr(dl, "data-lean-name")
        if not struct_name:
            raise CompileError('`lean-kind=struct` `<dl>` requires `lean-name="..."`.', source=self.source_name, line=line)
        struct_id = (dl.get("id") or f"lean-struct-{struct_name.lower()}").strip()
        struct_symbol = Symbol(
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
        self.registry.register(struct_symbol, is_local=True)

        pending_dts: list[Element] = []
        for child in dl.children:
            if not isinstance(child, Element):
                continue
            if child.tag == "dt":
                pending_dts.append(child)
            elif child.tag == "dd":
                for dt in pending_dts:
                    for dfn in find_all(dt, "dfn", self.ignored):
                        if el_has_attr(dfn, "data-lean-ignore"):
                            continue
                        names = dfn_names(dfn, self.ignored)
                        primary = names[0] if names else clean_whitespace(el_text(dfn, self.ignored))
                        field_name = el_attr(dfn, "data-lean-field") or bs_lean.deriveLeanName(primary, "const")
                        fragment = (dfn.get("id") or "").strip()
                        if fragment:
                            field_symbol = make_symbol_from_dfn(
                                dfn,
                                spec=self.loaded.shortname,
                                namespace=self.namespace,
                                module=self.module,
                                kind="field",
                                local_name=f"{struct_name}.{sanitize_ident(field_name)}",
                                link_texts=names,
                                old_ids=dfn_old_ids(dfn),
                                type=el_attr(dfn, "data-lean-type") or "",
                                return_type=el_attr(dfn, "data-lean-type") or "",
                            )
                            field_symbol.member_of = struct_name
                            field_symbol.field_name = sanitize_ident(field_name)
                            self.registry.register(field_symbol, is_local=True)
                        self._struct_fields.setdefault(struct_name, []).append((child, dfn))
                pending_dts = []

    def _discover_enum(self, unit: ScopedUnit) -> None:
        el = unit.el
        line = el_line(el)
        enum_name = el_attr(el, "data-lean-name")
        if not enum_name:
            raise CompileError("`lean-kind=enum` container requires `lean-name=\"...\"`.", source=self.source_name, line=line)
        dfns = find_all(el, "dfn", self.ignored)
        ctors: list[CtorSpec] = []
        for dfn in dfns:
            names = dfn_names(dfn, self.ignored)
            primary = names[0] if names else clean_whitespace(el_text(dfn, self.ignored))
            ctor = el_attr(dfn, "data-lean-ctor") or bs_lean.deriveLeanName(primary, "const")
            fragment = (dfn.get("id") or "").strip()
            ctors.append(CtorSpec(spec_id=fragment, text=primary, ctor=ctor, rank=None))
            if fragment:
                ctor_symbol = make_symbol_from_dfn(
                    dfn,
                    spec=self.loaded.shortname,
                    namespace=self.namespace,
                    module=self.module,
                    kind="enum",
                    local_name=f"{enum_name}.{ctor}",
                    link_texts=names,
                    old_ids=dfn_old_ids(dfn),
                    return_type=enum_name,
                    type=enum_name,
                )
                ctor_symbol.member_of = enum_name
                ctor_symbol.ctor = ctor
                self.registry.register(ctor_symbol, is_local=True)
        enum_id = (el.get("id") or f"lean-enum-{enum_name.lower()}").strip()
        enum_symbol = Symbol(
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
        self.registry.register(enum_symbol, is_local=True)

    def _discover_lookup_table(self, unit: ScopedUnit, prev_p: Element | None) -> None:
        self._lookup_tables.append((unit, prev_p))

    def _discover_algo_div(self, unit: ScopedUnit) -> None:
        div = unit.el
        line = el_line(div)
        header_paragraphs: list[Element] = []
        for child in div.children:
            if not isinstance(child, Element):
                continue
            if child.tag == "p" and not (child.classes and (child.classes & self.ignored)):
                header_paragraphs.append(child)
            elif child.tag in ("ol", "ul", "dl"):
                break
        dfns: list[Element] = []
        for header_p in header_paragraphs:
            dfns.extend(_dfn_list(header_p, self.ignored))

        # Register state-machine `<dt><dfn>` state constructors in Pass 1 (named or anonymous) so transitions resolve anywhere.
        div_kind = self._container_kind(unit) or ""
        div_effect = el_attr(div, "data-lean-effect") or unit.scope.effect or ""
        skip_manual_sm_ctors = (
            bool(dfns)
            and all(el_has_attr(dfn, "data-lean-manual") for dfn in dfns)
            and el_attr(div, "data-lean-kind") != "state-machine"
        )
        if not skip_manual_sm_ctors and (div_kind == "state-machine" or div_effect == "state-machine"):
            self._discover_state_machine_ctors(div)

        if not dfns:
            # Anonymous `<div algorithm="..." lean-name="...">`
            if not el_has_lean_attr(div):
                return
            fragment = (div.get("id") or sanitize_ident(el_attr(div, "data-algorithm") or f"algo-{line}")).strip()
            manual = el_attr(div, "data-lean-manual")
            kind = div_kind or "algorithm"
            effect = el_attr(div, "data-lean-effect") or unit.scope.effect or "pure"
            aliasing = (
                el_attr(div, "data-lean-aliasing") or unit.scope.aliasing
                if kind in ("algorithm", "predicate", "alias", "state-machine")
                else None
            )
            qual = el_attr(div, "data-lean-name") or (manual if manual else bs_lean.qualifyLeanName(sanitize_ident(fragment), self.namespace))
            loc = qual[len(self.namespace) + 1 :] if (self.namespace and manual is None and qual.startswith(self.namespace + ".")) else qual.split(".")[-1]
            params_str = el_attr(div, "data-lean-params")
            context_str = el_attr(div, "data-lean-context-params") or unit.scope.context_params
            params = parse_lean_params(params_str) if params_str else []
            context_params = parse_lean_params(context_str) if context_str else []
            return_type = el_attr(div, "data-lean-ret") or ""
            symbol = Symbol(
                spec=self.loaded.shortname,
                id=fragment,
                lean_name=qual,
                local_name=loc,
                kind=kind,
                module=None if manual else self.module,
                link_texts=[el_attr(div, "data-algorithm") or fragment],
                params=params,
                context_params=context_params,
                return_type=return_type,
                effect=effect,
                aliasing=aliasing,
                error_type=None,
                manual=manual,
                data_lean_attrs=extract_data_lean_attrs(div),
            )
            self.registry.register(symbol, is_local=True)
            for context_param in context_params:
                prev_origin_line = self._context_origin_lines.get(context_param.name)
                if prev_origin_line is None or line < prev_origin_line:
                    self._context_origin_lines[context_param.name] = line
            div_ol_els = direct_children(div, "ol", self.ignored)
            if manual is None and header_paragraphs and self._looks_like_type_equality_header(header_paragraphs[0]):
                self._equality_algo_divs[symbol.id] = header_paragraphs[0]
                if not symbol.return_type:
                    symbol.return_type = "Bool"
            if manual is None:
                inline_tokens: list[Tok] | None = None
                if not div_ol_els and header_paragraphs:
                    p_tokens = tokenize_inline(header_paragraphs[0], self.ignored)
                    p_text = " ".join(token.val.lower() for token in p_tokens if token.kind == "text")
                    if "steps are to" in p_text:
                        inline_tokens = ExprCompiler._tokens_after_regex(p_tokens, r"\bsteps\s+are\s+to\b")
                self._algo_entries.append(
                    _AlgoEntry(
                        symbol=symbol,
                        header_p=header_paragraphs[0] if header_paragraphs else div,
                        dfn_el=div,
                        container_el=div,
                        ol_el=div_ol_els[0] if div_ol_els else None,
                        inline_tokens=inline_tokens,
                        unit=unit,
                        line=line,
                        explicit_params=bool(params_str),
                        explicit_effect=bool(el_attr(div, "data-lean-effect") or unit.scope.effect),
                        explicit_return_type=bool(return_type),
                        explicit_context_params=bool(context_params),
                        state_type=el_attr(div, "data-lean-state-type"),
                    )
                )
            elif kind in ("algorithm", "predicate", "state-machine"):
                self._manual_algo_entries.append(
                    _AlgoEntry(
                        symbol=symbol,
                        header_p=header_paragraphs[0] if header_paragraphs else div,
                        dfn_el=div,
                        container_el=div,
                        ol_el=div_ol_els[0] if div_ol_els else None,
                        inline_tokens=None,
                        unit=unit,
                        line=line,
                        explicit_params=bool(params_str),
                        explicit_effect=bool(el_attr(div, "data-lean-effect") or unit.scope.effect),
                        explicit_return_type=bool(return_type),
                        explicit_context_params=bool(context_params),
                        state_type=el_attr(div, "data-lean-state-type"),
                        is_manual=True,
                    )
                )
            return

        div_ol_els = direct_children(div, "ol", self.ignored)
        for dfn in dfns:
            self._register_dfn_symbol(dfn, header_paragraphs[0] if header_paragraphs else div, unit, has_ol=bool(div_ol_els), container_el=div, ol_el=div_ol_els[0] if div_ol_els else None)

    def _discover_state_machine_ctors(self, div: Element) -> None:
        state_type = el_attr(div, "data-lean-state-type") or "MachineState"
        ctors: list[CtorSpec] = []
        for dl in find_all(div, "dl", self.ignored):
            for dt in direct_children(dl, "dt", self.ignored):
                for dfn in find_all(dt, "dfn", self.ignored):
                    names = dfn_names(dfn, self.ignored)
                    primary = names[0] if names else clean_whitespace(el_text(dfn, self.ignored))
                    ctor = (
                        el_attr(dfn, "data-lean-ctor")
                        or bs_lean.deriveSumCtorName(primary, "state")
                        or bs_lean.deriveLeanName(primary, "const")
                    )
                    fragment = (dfn.get("id") or "").strip()
                    ctors.append(CtorSpec(spec_id=fragment, text=primary, ctor=ctor, rank=None))
                    if fragment:
                        ctor_symbol = make_symbol_from_dfn(
                            dfn,
                            spec=self.loaded.shortname,
                            namespace=self.namespace,
                            module=self.module,
                            kind="enum",
                            local_name=f"{state_type}.{ctor}",
                            link_texts=names,
                            old_ids=dfn_old_ids(dfn),
                            return_type=state_type,
                            type=state_type,
                        )
                        ctor_symbol.member_of = state_type
                        ctor_symbol.ctor = ctor
                        self.registry.register(ctor_symbol, is_local=True)
        if ctors and self.registry.find_by_type_name(state_type) is None:
            enum_symbol = Symbol(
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
            self.registry.register(enum_symbol, is_local=True)

    def _discover_paragraph(self, unit: ScopedUnit) -> None:
        p = unit.el
        dfns = _dfn_list(p, self.ignored)
        if not dfns:
            return
        ol_el = unit.following[0] if (unit.following and unit.following[0].tag == "ol") else None
        for dfn in dfns:
            self._register_dfn_symbol(dfn, p, unit, has_ol=ol_el is not None, container_el=p, ol_el=ol_el)

    def _register_dfn_symbol(
        self,
        dfn: Element,
        p_el: Element,
        unit: ScopedUnit,
        *,
        has_ol: bool,
        container_el: Element,
        ol_el: Element | None = None,
    ) -> None:
        if el_has_attr(dfn, "data-lean-ignore"):
            return
        if not (el_has_lean_attr(dfn) or el_attr(dfn, "data-dfn-type") == "lean-invariant"):
            return

        kind = self._effective_kind(dfn, unit, has_ol=has_ol)
        manual = el_attr(dfn, "data-lean-manual")
        effect = el_attr(dfn, "data-lean-effect") or el_attr(container_el, "data-lean-effect") or unit.scope.effect or "pure"
        aliasing = (
            el_attr(dfn, "data-lean-aliasing") or el_attr(container_el, "data-lean-aliasing") or unit.scope.aliasing
            if kind in ("algorithm", "predicate", "alias", "state-machine")
            else None
        )
        params_str = (
            el_attr(dfn, "data-lean-params")
            or el_attr(container_el, "data-lean-params")
            or (unit.scope.params if kind == unit.scope.kind else None)
        )
        context_str = el_attr(dfn, "data-lean-context-params") or el_attr(container_el, "data-lean-context-params") or unit.scope.context_params
        return_type = el_attr(dfn, "data-lean-ret") or el_attr(container_el, "data-lean-ret") or ""
        if not return_type and kind == "predicate":
            return_type = "Bool"
        elif not return_type and kind == "invariant":
            return_type = "Prop"
        elem_fn = el_attr(dfn, "data-lean-elem-fn") or el_attr(container_el, "data-lean-elem-fn")
        list_helper = el_attr(dfn, "data-lean-list-helper") or el_attr(container_el, "data-lean-list-helper")

        params = parse_lean_params(params_str) if params_str else []
        context_params = parse_lean_params(context_str) if context_str else []
        fixed_len: int | None = None
        if kind == "type":
            fixed_len_match = re.search(r"\blist\s+of\s+(\d+)\b", clean_whitespace(el_text(p_el, self.ignored)), flags=re.I)
            if fixed_len_match:
                fixed_len = int(fixed_len_match.group(1))

        symbol = make_symbol_from_dfn(
            dfn,
            spec=self.loaded.shortname,
            namespace=self.namespace,
            module=self.module,
            kind=kind,
            link_texts=dfn_names(dfn, self.ignored),
            old_ids=dfn_old_ids(dfn),
            params=params,
            context_params=context_params,
            return_type=return_type,
            effect=effect,
            aliasing=aliasing,
            error_type=None,
            elem_fn=bs_lean.qualifyLeanName(elem_fn, self.namespace) if elem_fn else None,
            list_helper=bs_lean.qualifyLeanName(list_helper, self.namespace) if list_helper else None,
            fixed_len=fixed_len,
        )
        if symbol.id:
            self._dfn_p_map[symbol.id] = p_el
        sym_line = el_line(dfn) or el_line(p_el)
        for context_param in context_params:
            prev_origin_line = self._context_origin_lines.get(context_param.name)
            if prev_origin_line is None or sym_line < prev_origin_line:
                self._context_origin_lines[context_param.name] = sym_line
        if symbol.refined_type and not symbol.value_type:
            symbol.value_type = bs_lean.qualifyLeanName(symbol.refined_type, self.namespace)
        if symbol.ctor and not symbol.value_type and p_el.tag == "p":
            self._deferred_ctor_value_types.append((symbol, p_el, dfn))
        if manual is not None and kind == "const" and not symbol.type:
            self._manual_slot_els.append((symbol, p_el, dfn))
        if symbol.refined_type and not symbol.refined_base and params:
            string_like_map, _ = extract_text_typeclasses(params)
            explicit_param = explicit_params(params)
            if explicit_param and explicit_param[-1].type in string_like_map:
                symbol.refined_base = "String"
            elif explicit_param and explicit_param[-1].type:
                symbol.refined_base = explicit_param[-1].type
            else:
                symbol.refined_base = "String"
        if manual is not None and kind == "type" and symbol.member_of and symbol.member_of == self.namespace:
            # Bikeshed derives `data-lean-member-of` from `Ns.Type` when `lean-ctor` is set; drop namespace-only parent.
            symbol.member_of = None
        if manual is not None and kind == "type" and not symbol.refined_type:
            self._wrapper_type_els.append((symbol, p_el, dfn))
        if manual is not None and kind in ("type", "sum") and not symbol.refined_type and p_el.tag == "p":
            self._manual_sum_candidates.append((symbol, p_el, dfn))
        if manual is None and kind in ("set", "predicate"):
            self._pred_dep_els.append((symbol, p_el))
        state_type = (
            el_attr(dfn, "data-lean-state-type")
            or el_attr(container_el, "data-lean-state-type")
            or el_attr(unit.el, "data-lean-state-type")
        )
        explicit_effect = bool(el_attr(dfn, "data-lean-effect") or el_attr(container_el, "data-lean-effect") or unit.scope.effect)
        explicit_ret = bool(el_attr(dfn, "data-lean-ret") or el_attr(container_el, "data-lean-ret"))
        if kind in ("algorithm", "predicate", "state-machine"):
            algo_entry = _AlgoEntry(
                symbol=symbol,
                header_p=p_el,
                dfn_el=dfn,
                container_el=container_el,
                ol_el=ol_el,
                inline_tokens=None,
                unit=unit,
                line=sym_line,
                explicit_params=bool(params_str),
                explicit_effect=explicit_effect,
                explicit_return_type=explicit_ret,
                explicit_context_params=bool(context_params),
                state_type=state_type,
                is_manual=(manual is not None),
            )
            if manual is None:
                self._algo_entries.append(algo_entry)
            else:
                self._manual_algo_entries.append(algo_entry)
        if manual is None and p_el.tag == "p" and kind in ("predicate", "grammar"):
            self._potential_measure_paragraphs.append((symbol, p_el, dfn))

        # Sum type root registration (`lean-kind="sum"` without derived `member_of`)
        if kind == "sum" and manual is None and not symbol.member_of:
            self._sum_els[symbol.local_name] = (p_el, dfn, symbol)

        # Struct field registration
        if el_has_attr(dfn, "data-lean-field") or kind == "field":
            member_of = symbol.member_of
            if not member_of:
                # Try matching `data-dfn-for` against registered local structs
                for dfn_for_name in symbol.dfn_for:
                    candidate = next((sname for sname, (_, _, struct_symbol) in self._struct_els.items() if dfn_for_name.lower() in [lt.lower() for lt in struct_symbol.link_texts] or dfn_for_name.lower() == sname.lower()), None)
                    if candidate:
                        member_of = candidate
                        break
            if not member_of:
                raise CompileError(
                    f"Struct field `<dfn id={symbol.id}>` could not resolve its parent struct (use `for=\"<struct>\"`).",
                    source=self.source_name,
                    line=el_line(dfn),
                )
            symbol.member_of = member_of
            symbol.field_name = sanitize_ident(
                el_attr(dfn, "data-lean-field")
                or bs_lean.deriveLeanName(symbol.link_texts[0] if symbol.link_texts else "field", "const")
            )
            symbol.kind = "struct"
            self._struct_fields.setdefault(member_of, []).append((p_el, dfn))
            self.registry.register(symbol, is_local=True)
            return

        if kind == "struct" and manual is None:
            self._struct_els[symbol.local_name] = (p_el, dfn, symbol)
            self._struct_fields.setdefault(symbol.local_name, [])

        if kind == "set-family" and not symbol.member_of and manual is None:
            symbol.type = "Type"
            self._set_family_decls[symbol.local_name] = symbol
            deriving_list = el_attr(dfn, "data-lean-deriving") or el_attr(p_el, "data-lean-deriving")
            if deriving_list:
                self._set_family_deriving[symbol.local_name] = deriving_list

        if kind in ("set", "set-family") and symbol.member_of and manual is None:
            ctor = symbol.ctor or bs_lean.deriveLeanName(symbol.link_texts[0] if symbol.link_texts else symbol.local_name, "const")
            elem_type = el_attr(dfn, "data-lean-type") or el_attr(p_el, "data-lean-type") or unit.scope.elem_type or "Char"
            self._set_families.setdefault(symbol.member_of, []).append((symbol, ctor, elem_type))
            deriving_list = el_attr(dfn, "data-lean-deriving") or el_attr(p_el, "data-lean-deriving")
            if deriving_list:
                self._set_family_deriving[symbol.member_of] = deriving_list
        elif kind == "set" and not symbol.member_of and manual is None:
            self._deferred_set_family_members.append((symbol, p_el, dfn, unit))

        if kind == "invariant":
            if manual is not None:
                self._manual_invariant_groups.append((symbol, p_el, dfn))
            else:
                ul_el = unit.following[0] if (unit.following and unit.following[0].tag == "ul") else None
                if ul_el is None:
                    raise CompileError(
                        f"Invariant group `<dfn id={symbol.id}>` (`{symbol.local_name}`) must be immediately followed by a `<ul>` listing its invariants.",
                        source=self.source_name,
                        line=sym_line,
                    )
                if id(ul_el) in self._consumed_elements:
                    raise CompileError(
                        f"Multiple `<dfn lean-invariant>` definitions cannot share the same following `<ul>` (at `{symbol.local_name}`).",
                        source=self.source_name,
                        line=sym_line,
                    )
                self._consumed_elements.add(id(ul_el))
                self._invariant_groups.append(
                    _InvariantGroupEntry(
                        symbol=symbol,
                        p_el=p_el,
                        dfn_el=dfn,
                        ul_el=ul_el,
                        line=sym_line,
                    )
                )

        if kind == "grammar" and manual is None:
            # Collect following `<ul>` and trailing `any optionally...` `<p>` siblings
            tail: list[Element] = []
            for next_el in unit.following:
                if next_el.tag == "p" and _dfn_list(next_el, self.ignored):
                    break
                if next_el.tag in ("div", "ol", "table"):
                    break
                if next_el.tag == "p":
                    p_text = clean_whitespace(el_text(next_el, self.ignored)).lower()
                    if p_text.startswith("any optionally"):
                        tail.append(next_el)
                        self._consumed_elements.add(id(next_el))
                    break
                tail.append(next_el)
                self._consumed_elements.add(id(next_el))
            self._grammar_comp.add_rule(symbol, p_el, dfn, tail, scope_ctx_params=unit.scope.context_params)

        self.registry.register(symbol, is_local=True)

    def _infer_ctor_value_type(self, symbol: Symbol, p_el: Element, dfn_el: Element) -> str | None:
        """Infer `Option <T>` `value_type` for a constructor `<dfn>` followed by `optionally with a(n) <type-ref>`."""
        line = el_line(dfn_el) or el_line(p_el)
        tokens = tokenize_inline(p_el, self.ignored)
        dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn" and token.meta.get("id") == symbol.id), -1)
        if dfn_idx < 0:
            return None
        after = tokens[dfn_idx + 1 :]
        if (
            len(after) >= 2
            and after[0].kind == "text"
            and re.match(r"^optionally\s+with\s+an?$", after[0].val.strip(), flags=re.I)
            and after[1].kind == "ref"
        ):
            ref_symbol = self.registry.resolve_token(after[1], line, required=False)
            if ref_symbol is not None:
                if ref_symbol.refined_type:
                    return f"Option {self.registry.ref_for_lean_refined(ref_symbol)}"
                if ref_symbol.value_type:
                    return f"Option {ref_symbol.value_type}"
                if ref_symbol.kind in ("type", "struct", "enum", "sum", "set-family"):
                    return f"Option {self.registry.ref_for_lean(ref_symbol)}"
        return None

    def _infer_wrapper_refined_base(self, symbol: Symbol, p_el: Element, dfn_el: Element) -> None:
        """Infer `sym.refined_base` for manual wrapper types from `is a(n) [non-empty] <refined-type-ref>` prose."""
        if symbol.refined_base:
            return
        line = el_line(dfn_el) or el_line(p_el)
        tokens = tokenize_inline(p_el, self.ignored)
        dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn" and token.meta.get("id") == symbol.id), -1)
        after = tokens[dfn_idx + 1 :] if dfn_idx >= 0 else tokens
        # Slice to first sentence boundary
        sent1: list[Any] = []
        for token in after:
            if token.kind == "text" and re.search(r"\.(?:\s|$)", token.val):
                pre = re.split(r"\.(?:\s+|$)", token.val, maxsplit=1)[0].strip()
                if pre:
                    sent1.append(token)
                break
            sent1.append(token)
        seen_copula = False
        for token in sent1:
            if token.kind == "text":
                if re.search(r"\bis\s+an?\b", token.val, flags=re.I):
                    seen_copula = True
            elif seen_copula and token.kind == "ref":
                ref_symbol = self.registry.resolve_token(token, line, required=False)
                if ref_symbol is None or ref_symbol.id == symbol.id:
                    continue
                cand_type: str | None = None
                if ref_symbol.value_type and self.registry.find_refined_type(ref_symbol.value_type) is not None:
                    cand_type = ref_symbol.value_type
                elif ref_symbol.refined_type:
                    namespace = ref_symbol.lean_name.rsplit(".", 1)[0] if "." in ref_symbol.lean_name else self.namespace
                    qualified_refined_type = bs_lean.qualifyLeanName(ref_symbol.refined_type, namespace)
                    if self.registry.find_refined_type(qualified_refined_type) is not None:
                        cand_type = qualified_refined_type
                if (
                    cand_type
                    and symbol.manual
                    and cand_type != symbol.manual
                    and cand_type.split(".")[-1] != symbol.manual.split(".")[-1]
                ):
                    symbol.refined_base = cand_type
                    self.registry.register_wrapper_type(symbol)
                break

    def _infer_nominal_seq_elem_type(self, symbol: Symbol, p_el: Element, dfn_el: Element) -> None:
        """Infer `unit_meta['seq_elem_type']` for manual nominal sequence types (`is a sequence of <type-ref>`)."""
        if not symbol.manual or (symbol.unit_meta and symbol.unit_meta.get("seq_elem_type")):
            return
        manual_str = symbol.manual.strip()
        if (
            " " in manual_str
            or manual_str in ("String", "Char", "Bool", "Nat", "Int", "List", "Array", "ByteArray", "Prod", "Type", "Unit")
            or uint_bound(manual_str) is not None
            or manual_str in ("Int8", "Int16", "Int32", "Int64")
        ):
            return
        line = el_line(dfn_el) or el_line(p_el)
        tokens = tokenize_inline(p_el, self.ignored)
        dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn" and token.meta.get("id") == symbol.id), -1)
        after = tokens[dfn_idx + 1 :] if dfn_idx >= 0 else tokens
        # Slice to first sentence boundary
        sent1: list[Tok] = []
        for token in after:
            if token.kind == "text" and re.search(r"\.(?:\s|$)", token.val):
                pre = re.split(r"\.(?:\s+|$)", token.val, maxsplit=1)[0].strip()
                if pre:
                    sent1.append(Tok("text", pre))
                break
            sent1.append(token)
        for idx, token in enumerate(sent1):
            if (
                token.kind == "text"
                and re.search(r"\bis\s+an?\s+(?:finite\s+)?(?:ordered\s+)?sequence\s+of(?:\s+(?:the|a|an))?\s*$", token.val, flags=re.I)
                and idx + 1 < len(sent1)
                and sent1[idx + 1].kind == "ref"
            ):
                ref_symbol = self.registry.resolve_token(sent1[idx + 1], line, required=False)
                if ref_symbol is not None and ref_symbol.id != symbol.id:
                    elem_type = _resolve_symbol_as_lean_type(ref_symbol, self.registry)
                    if elem_type and elem_type != "Type":
                        symbol.unit_meta = dict(symbol.unit_meta or {})
                        symbol.unit_meta["seq_elem_type"] = elem_type
                break

    def _extract_union_refs(self, p_el: Element, dfn_id: str) -> list[Tok] | None:
        """Extract variant `<ref>` tokens from first-sentence disjoint-union prose `is [either] a(n) <R1>, ..., or a(n) <Rk>.`."""
        tokens = tokenize_inline(p_el, self.ignored)
        dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn" and token.meta.get("id") == dfn_id), -1)
        if dfn_idx < 0:
            return None
        after = tokens[dfn_idx + 1 :]
        # Slice to first sentence boundary
        sent1: list[Tok] = []
        for token in after:
            if token.kind == "text" and re.search(r"\.(?:\s|$)", token.val):
                pre = re.split(r"\.(?:\s+|$)", token.val, maxsplit=1)[0].strip()
                if pre:
                    sent1.append(Tok("text", pre))
                break
            sent1.append(token)
        if not sent1:
            return None
        if not (sent1[0].kind == "text" and re.match(r"^is\b", sent1[0].val.strip(), flags=re.I)):
            return None
        if any(token.kind in ("var", "code", "cp", "byte", "dfn") for token in sent1):
            return None
        refs: list[Tok] = []
        for idx, token in enumerate(sent1):
            if token.kind == "ref":
                refs.append(token)
            elif token.kind == "text":
                # Allow only copula/articles/disjunction punctuation between variant refs
                pat = r"^(?:is|either|an?|or|,|\s)*$" if idx == 0 else r"^(?:either|an?|or|,|\s)*$"
                if not re.match(pat, token.val.strip(), flags=re.I):
                    return None
        # Must contain `or` and at least 2 variant refs
        has_or = any(token.kind == "text" and re.search(r"\bor\b", token.val, flags=re.I) for token in sent1)
        if len(refs) < 2 or not has_or:
            return None
        return refs

    def _infer_manual_sum_ctors(self) -> None:
        """Infer `CtorSpec` list and variant mapping for manual sum types defined by disjoint-union prose."""
        for member_symbol, member_p_el, _ in self._manual_sum_candidates:
            if member_symbol.ctors:
                continue
            top_refs = self._extract_union_refs(member_p_el, member_symbol.id)
            if not top_refs:
                continue
            parent_primary = member_symbol.link_texts[0] if member_symbol.link_texts else member_symbol.local_name
            line = el_line(member_p_el)

            leaves: list[tuple[Symbol, str]] = []
            visited: set[str] = {member_symbol.id}
            ok = True

            def expand(ref_tokens: list[Tok], cur_parent_primary: str) -> None:
                nonlocal ok
                for ref_token in ref_tokens:
                    if not ok:
                        return
                    ref_symbol = self.registry.resolve_token(ref_token, line, required=False)
                    if ref_symbol is not None and ref_symbol.id != member_symbol.id and ref_symbol.kind in ("type", "const", "struct", "sum", "enum"):
                        leaves.append((ref_symbol, cur_parent_primary))
                        continue
                    href = str(ref_token.meta.get("href") or "").strip()
                    if href.startswith("#"):
                        target_id = href[1:]
                        if target_id in visited:
                            ok = False
                            return
                        hit = self._all_dfn_p_map.get(target_id)
                        if hit is not None:
                            sub_dfn, sub_para = hit
                            sub_refs = self._extract_union_refs(sub_para, target_id)
                            if sub_refs:
                                visited.add(target_id)
                                sub_names = dfn_names(sub_dfn, self.ignored)
                                sub_primary = sub_names[0] if sub_names else clean_whitespace(el_text(sub_dfn, self.ignored))
                                expand(sub_refs, sub_primary)
                                continue
                    ok = False
                    return

            expand(top_refs, parent_primary)
            if not ok or len(leaves) < 2:
                continue

            ctors: list[CtorSpec] = []
            for variant_symbol, parent_primary_name in leaves:
                leaf_primary = variant_symbol.link_texts[0] if variant_symbol.link_texts else variant_symbol.local_name
                if variant_symbol.ctor:
                    ctor_name = variant_symbol.ctor
                elif (
                    variant_symbol.kind == "const"
                    and variant_symbol.manual
                    and "." in variant_symbol.manual
                    and variant_symbol.manual.rsplit(".", 1)[0].split(".")[-1] == member_symbol.local_name
                ):
                    ctor_name = variant_symbol.manual.rsplit(".", 1)[1]
                else:
                    ctor_name = bs_lean.deriveSumCtorName(leaf_primary, parent_primary_name)
                payload_type: str | None = None if variant_symbol.kind == "const" else self.registry.ref_for_lean(variant_symbol)
                cspec = CtorSpec(spec_id=variant_symbol.id, text=leaf_primary, ctor=ctor_name, payload_type=payload_type)
                ctors.append(cspec)
                self.registry.manual_sum_variants[variant_symbol.id] = (member_symbol, cspec)
            member_symbol.ctors = ctors

    def _infer_set_family_member_of(self, p_el: Element, dfn_el: Element) -> str | None:
        """Infer set-family parent local name from `is a(n) <set-family-ref>` prose."""
        line = el_line(dfn_el) or el_line(p_el)
        tokens = tokenize_inline(p_el, self.ignored)
        fragment = (dfn_el.get("id") or "").strip()
        dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn" and (not fragment or token.meta.get("id") == fragment)), -1)
        after = tokens[dfn_idx + 1 :] if dfn_idx >= 0 else tokens
        seen_copula = False
        for token in after:
            if token.kind == "text":
                if re.search(r"\bis\s+an?\b", token.val, flags=re.I):
                    seen_copula = True
                elif seen_copula and token.val.strip():
                    break
            elif seen_copula and token.kind == "ref":
                ref_symbol = self.registry.resolve_token(token, line, required=False)
                if ref_symbol is not None and ref_symbol.kind == "set-family" and not ref_symbol.member_of:
                    return ref_symbol.local_name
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

        def scan_tokens(tokens: list[Any]) -> None:
            for token in tokens:
                if getattr(token, "kind", None) == "ref":
                    resolved_symbol = self.registry.resolve_token(token, line, required=False)
                    if resolved_symbol is not None and (resolved_symbol.kind == "state-machine" or resolved_symbol.effect in ("parse", "state-machine")):
                        if resolved_symbol.id not in seen_callee_ids:
                            seen_callee_ids.add(resolved_symbol.id)
                            callees.append(resolved_symbol)

        def scan_cond(cond: Any) -> None:
            if not isinstance(cond, tuple) or len(cond) != 2:
                return
            tag_ctor, payload = cond
            if tag_ctor == "raw" and isinstance(payload, list):
                scan_tokens(payload)
            elif tag_ctor in ("and", "or") and isinstance(payload, list):
                for sub in payload:
                    scan_cond(sub)

        def walk(stmts: list[Stmt]) -> None:
            for stmt in stmts:
                if stmt.kind == "record_error":
                    enum_symbol: Symbol | None = stmt.data.get("sym")
                    if enum_symbol is not None and enum_symbol.member_of:
                        parent = self.registry.find_by_type_name(enum_symbol.member_of)
                        err_types.add(self.registry.ref_for_lean(parent) if parent is not None else enum_symbol.member_of)
                elif stmt.kind == "call_stmt":
                    called_symbol: Symbol | None = stmt.data.get("sym")
                    if called_symbol is not None and (called_symbol.kind == "state-machine" or called_symbol.effect in ("parse", "state-machine")):
                        if called_symbol.id not in seen_callee_ids:
                            seen_callee_ids.add(called_symbol.id)
                            callees.append(called_symbol)
                    scan_tokens(stmt.data.get("toks", []))
                elif stmt.kind == "if":
                    scan_cond(stmt.data.get("cond"))
                    walk(stmt.data["then"])
                    walk(stmt.data["else"])
                elif stmt.kind in ("while", "foreach", "foreach_map"):
                    walk(stmt.data["body"])
                elif stmt.kind == "switch":
                    scan_tokens(stmt.data.get("target", []))
                    for arm in stmt.data.get("arms", []):
                        walk(arm["body"])
                elif stmt.kind == "state_machine":
                    for case in stmt.data.get("cases", []):
                        walk(case["body"])
                else:
                    for v in stmt.data.values():
                        if isinstance(v, list):
                            scan_tokens(v)

        walk(stmts)
        return err_types, callees

    def _infer_slot_types(self) -> None:
        """Infer struct/type targets for manual `const` object-slot definitions (e.g. `<dfn lean-manual="r0">record</dfn>: a <a>record</a>.`)."""
        for struct_symbol, span_el, sd_el in self._manual_slot_els:
            if struct_symbol.id in self._slot_inferred_types:
                continue
            line = el_line(sd_el) or el_line(span_el)
            tokens = tokenize_inline(span_el, self.ignored)
            dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn" and token.meta.get("id") == struct_symbol.id), -1)
            if dfn_idx < 0:
                continue
            after = tokens[dfn_idx + 1 :]
            if (
                len(after) >= 2
                and after[0].kind == "text"
                and re.match(r"^:?\s*(?:is\s+)?an?$", after[0].val.strip(), flags=re.I)
                and after[1].kind == "ref"
            ):
                ref_symbol = self.registry.resolve_token(after[1], line, required=False)
                if ref_symbol is not None:
                    lean_type = _resolve_symbol_as_lean_type(ref_symbol, self.registry)
                    if lean_type:
                        self._slot_inferred_types[struct_symbol.id] = lean_type

    def _infer_state_types(self) -> None:
        """Infer `state_type` for algorithms associated with a local `<dl>` struct or bare local struct fields."""
        for entry in self._algo_entries:
            if entry.state_type or entry.symbol.kind == "state-machine":
                continue
            # 1. Heading-hosted `<hN dfn algorithm>` followed by a local struct `<dl>` before `<ol>`
            if entry.dfn_el.tag in ("h2", "h3", "h4", "h5", "h6"):
                for next_el in entry.unit.following:
                    if next_el is entry.ol_el or next_el.tag == "ol":
                        break
                    if next_el.tag == "dl":
                        dl_kind = el_attr(next_el, "data-lean-kind") or bs_lean.inferContainerKind(next_el, self.ignored)
                        dl_name = el_attr(next_el, "data-lean-name")
                        if dl_kind == "struct" and dl_name and dl_name in self._struct_fields:
                            entry.state_type = dl_name
                            self._inferred_state_types[entry.symbol.id] = dl_name
                            break
                if entry.state_type:
                    continue

            # 2. Regular `<ol>` referencing bare fields of a unique local struct (not prefixed by `<obj>'s`)
            if entry.ol_el is not None and self._struct_fields:
                bare_structs: set[str] = set()
                for li in find_all(entry.ol_el, "li", self.ignored):
                    param_specs = direct_children(li, "p", self.ignored)
                    for item_el in (param_specs or [li]):
                        part_tokens = tokenize_inline(item_el, self.ignored)
                        for index_token, token in enumerate(part_tokens):
                            if token.kind != "ref":
                                continue
                            prev_poss = (
                                index_token > 0
                                and part_tokens[index_token - 1].kind == "text"
                                and part_tokens[index_token - 1].val.rstrip().endswith("'s")
                            )
                            if prev_poss:
                                continue
                            ref_symbol = self.registry.resolve_token(token, entry.line, required=False)
                            if (
                                ref_symbol is not None
                                and ref_symbol.field_name is not None
                                and ref_symbol.member_of
                                and ref_symbol.member_of in self._struct_fields
                            ):
                                bare_structs.add(ref_symbol.member_of)
                if len(bare_structs) == 1:
                    sname = next(iter(bare_structs))
                    entry.state_type = sname
                    self._inferred_state_types[entry.symbol.id] = sname

    def _infer_setter_params(self, entry: _AlgoEntry) -> list[ParamSpec]:
        """Infer `(slotVar : SlotType)` and `(newValue : String)` for `<var>`-less Web IDL setter algorithms."""
        token_lists: list[list[Tok]] = []
        if entry.ol_el is not None:
            for li in find_all(entry.ol_el, "li", self.ignored):
                param_specs = direct_children(li, "p", self.ignored)
                for item_el in (param_specs or [li]):
                    token_lists.append(tokenize_inline(item_el, self.ignored))
        elif entry.inline_tokens is not None:
            token_lists.append(entry.inline_tokens)
        if not token_lists:
            return []

        slot_params: list[ParamSpec] = []
        seen_slots: set[str] = set()
        uses_given_value = False
        for tokens in token_lists:
            for token_idx, token in enumerate(tokens):
                if token.kind == "text" and re.search(r"\bthe\s+given\s+value\b|\bgiven\s+value\b", token.val, flags=re.I):
                    uses_given_value = True
                slot_hit = _resolve_this_slot(tokens[token_idx:], self.registry, entry.line)
                if slot_hit is not None:
                    slot_var = slot_hit[0]
                    if slot_var not in seen_slots:
                        seen_slots.add(slot_var)
                        slot_symbol = self.registry.resolve_token(tokens[token_idx + 2], entry.line, required=False)
                        slot_type = ""
                        if slot_symbol is not None:
                            slot_type = (
                                self._slot_inferred_types.get(slot_symbol.id)
                                or slot_symbol.type
                                or slot_symbol.return_type
                                or ""
                            )
                        if slot_type:
                            slot_params.append(ParamSpec(name=slot_var, type=slot_type))
        if not slot_params and not uses_given_value:
            return []
        if uses_given_value:
            slot_params.append(ParamSpec(name="newValue", type="String"))
        return slot_params

    def _detect_header_mutation(self, tokens: list[Tok], params: list[ParamSpec]) -> str | None:
        """Detect explicit `in place` / `, in place,` (`mut-self`) or `updating <var>` (`mut-pos`/`mut-self`) in header prose."""
        header_tokens = _slice_header_param_tokens(tokens)
        param_types = {p.name: p.type for p in params if not (p.implicit or p.instance)}
        for idx, tok in enumerate(header_tokens):
            if tok.kind == "text" and re.search(r"\bupdating\s*$", tok.val, flags=re.I):
                if idx + 1 < len(header_tokens) and header_tokens[idx + 1].kind == "var":
                    var_name = sanitize_ident(header_tokens[idx + 1].val)
                    return "mut-pos" if param_types.get(var_name) == "Nat" else "mut-self"
        header_text = " ".join(t.val.lower() for t in header_tokens if t.kind == "text")
        if re.search(r"\bin\s+place\b", header_text):
            return "mut-self"
        return None

    def _reorder_mut_self_receiver(self, symbol: Symbol) -> None:
        """For inferred `mut-self` algorithms with `for=<type>`, move the receiver parameter to position 0."""
        if symbol.effect != "mut-self" or not symbol.dfn_for:
            return
        target_heads: set[str] = set()
        for dfn_for_name in symbol.dfn_for:
            ty, _ = _resolve_plain_type_phrase(dfn_for_name, self.registry, allow_parameterized=True)
            if ty:
                target_heads.add(ty.split()[0].split(".")[-1])
        if not target_heads:
            return
        ctx_names = {p.name for p in symbol.context_params}
        prefix = [p for p in symbol.params if p.implicit or p.instance or p.name in ctx_names]
        exp = [p for p in symbol.params if not (p.implicit or p.instance or p.name in ctx_names)]
        if len(exp) < 2:
            return
        first_head = exp[0].type.split()[0].split(".")[-1] if exp[0].type else ""
        if first_head in target_heads:
            return
        for idx in range(1, len(exp)):
            head = exp[idx].type.split()[0].split(".")[-1] if exp[idx].type else ""
            if head in target_heads:
                receiver = exp.pop(idx)
                exp.insert(0, receiver)
                symbol.params = prefix + exp
                return

    def _apply_needs_typeclasses(self, entry: _AlgoEntry) -> None:
        """Synthesize `[BEq T]` / `[Inhabited T]` binders from `lean-needs-equality` / `lean-needs-inhabited`."""
        symbol = entry.symbol
        direct_eq = el_attr(entry.dfn_el, "data-lean-needs-equality") or el_attr(entry.container_el, "data-lean-needs-equality")
        inherited_eq = entry.unit.scope.needs_equality
        direct_inh = el_attr(entry.dfn_el, "data-lean-needs-inhabited") or el_attr(entry.container_el, "data-lean-needs-inhabited")
        inherited_inh = entry.unit.scope.needs_inhabited
        if not any((direct_eq, inherited_eq, direct_inh, inherited_inh)):
            return
        implicit_names = {p.name for p in symbol.params if p.implicit and p.name}
        existing_insts = {p.type.strip() for p in symbol.params if p.instance}
        to_add: list[ParamSpec] = []

        def _collect(raw: str | None, *, is_direct: bool, tc_name: str, attr_name: str) -> None:
            if not raw:
                return
            for tv in raw.split():
                if tv not in implicit_names:
                    if is_direct:
                        raise CompileError(
                            f"Attribute `{attr_name}` on '{symbol.local_name}' references unbound type variable `{tv}`.",
                            source=self.source_name,
                            line=entry.line,
                        )
                    continue
                inst_ty = f"{tc_name} {tv}"
                if inst_ty not in existing_insts:
                    existing_insts.add(inst_ty)
                    to_add.append(ParamSpec(name="", type=inst_ty, instance=True))

        _collect(direct_eq if direct_eq is not None else inherited_eq, is_direct=(direct_eq is not None), tc_name="BEq", attr_name="lean-needs-equality")
        _collect(direct_inh if direct_inh is not None else inherited_inh, is_direct=(direct_inh is not None), tc_name="Inhabited", attr_name="lean-needs-inhabited")
        if not to_add:
            return
        insert_at = 0
        while insert_at < len(symbol.params) and (symbol.params[insert_at].implicit or symbol.params[insert_at].instance):
            insert_at += 1
        symbol.params = symbol.params[:insert_at] + to_add + symbol.params[insert_at:]

    def _infer_algo_params(self) -> None:
        """Pass 1b0: Infer `params` for forward-referenced algorithms, predicates, state machines, setters, and `lean-manual` defs."""
        for entry in self._algo_entries + self._manual_algo_entries:
            symbol = entry.symbol
            tokens = tokenize_inline(entry.header_p, self.ignored)
            if not entry.explicit_params and not symbol.params:
                if not entry.is_manual and symbol.id in self._equality_algo_divs:
                    eq_parsed = self._parse_type_equality_header(entry.header_p)
                    if eq_parsed is not None:
                        eq_type_symbol, _, eq_tail = eq_parsed
                        var_a, var_b = self._extract_equality_vars(eq_tail)
                        symbol.params = list(symbol.context_params) + [
                            ParamSpec(name=sanitize_ident(var_a), type=eq_type_symbol.local_name),
                            ParamSpec(name=sanitize_ident(var_b), type=eq_type_symbol.local_name),
                        ]
                        if not symbol.return_type:
                            symbol.return_type = "Bool"
                        continue
                inferred = _infer_params_from_tokens(
                    tokens,
                    self.registry,
                    entry.line,
                    state_type=entry.state_type,
                    header_el=entry.header_p,
                    ignored_classes=self.ignored,
                    strict_manual=entry.is_manual,
                )
                if not inferred and not entry.is_manual and (entry.ol_el is not None or entry.inline_tokens is not None):
                    inferred = self._infer_setter_params(entry)
                    if inferred:
                        entry.is_setter = True
                if inferred:
                    impl_prefix = [p for p in inferred if p.implicit or p.instance]
                    exp_rest = [p for p in inferred if not (p.implicit or p.instance)]
                    symbol.params = impl_prefix + list(symbol.context_params) + exp_rest
                elif not entry.is_manual and symbol.kind == "predicate":
                    subj_type = _infer_declarative_subject_type(tokens, symbol.id, self.registry, entry.line)
                    if not subj_type:
                        # Disjunctive predicate over typed constants (`<dfn>X</dfn> is <a>A</a> or <a>B</a>`)
                        dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn" and token.meta.get("id") == symbol.id), -1)
                        if dfn_idx >= 0:
                            for token in tokens[dfn_idx + 1 :]:
                                if token.kind == "ref":
                                    resolved_symbol = self.registry.resolve_token(token, entry.line, required=False)
                                    if resolved_symbol is not None and (resolved_symbol.type or resolved_symbol.return_type or resolved_symbol.member_of):
                                        subj_type = resolved_symbol.type or resolved_symbol.return_type or resolved_symbol.member_of
                                        break
                    symbol.params = list(symbol.context_params) + [ParamSpec(name="value", type=subj_type or "String")]
                elif not entry.is_manual and symbol.kind == "algorithm" and entry.ol_el is None and entry.inline_tokens is None:
                    subj_type = _infer_declarative_subject_type(tokens, symbol.id, self.registry, entry.line)
                    if subj_type:
                        symbol.params = list(symbol.context_params) + [ParamSpec(name="input", type=subj_type)]

            header_text = " ".join(t.val.lower() for t in tokens if t.kind == "text")
            if re.search(r"\bsetter\s+steps\b", header_text):
                entry.is_setter = True
            if not entry.explicit_effect and symbol.kind != "state-machine":
                header_mut = self._detect_header_mutation(tokens, symbol.params)
                if header_mut is not None:
                    symbol.effect = header_mut
                    entry.explicit_effect = True
            if not entry.explicit_params and symbol.effect == "mut-self":
                self._reorder_mut_self_receiver(symbol)
            self._apply_needs_typeclasses(entry)

    def _collect_all_called_symbols(self, stmts: list[Stmt], line: int) -> list[Symbol]:
        """Collect all algorithm/predicate/state-machine symbols referenced across `stmts`."""
        out: list[Symbol] = []
        seen: set[str] = set()

        def add_symbol(resolved_symbol: Symbol | None) -> None:
            if resolved_symbol is not None and resolved_symbol.id not in seen:
                seen.add(resolved_symbol.id)
                out.append(resolved_symbol)

        def scan_tokens(tokens: list[Any]) -> None:
            for token in tokens:
                if getattr(token, "kind", None) == "ref":
                    resolved_symbol = self.registry.resolve_token(token, line, required=False)
                    if resolved_symbol is not None and resolved_symbol.kind in ("algorithm", "predicate", "state-machine", "alias"):
                        add_symbol(resolved_symbol)

        def scan_cond(cond: Any) -> None:
            if not isinstance(cond, tuple) or len(cond) != 2:
                return
            tag_ctor, payload = cond
            if tag_ctor == "raw" and isinstance(payload, list):
                scan_tokens(payload)
            elif tag_ctor in ("and", "or") and isinstance(payload, list):
                for sub in payload:
                    scan_cond(sub)

        def walk(stmts: list[Stmt]) -> None:
            for stmt in stmts:
                if stmt.kind == "call_stmt":
                    add_symbol(stmt.data.get("sym"))
                    scan_tokens(stmt.data.get("toks", []))
                elif stmt.kind == "if":
                    scan_cond(stmt.data.get("cond"))
                    walk(stmt.data["then"])
                    walk(stmt.data["else"])
                elif stmt.kind in ("while", "foreach", "foreach_map"):
                    walk(stmt.data["body"])
                elif stmt.kind == "switch":
                    scan_tokens(stmt.data.get("target", []))
                    for arm in stmt.data.get("arms", []):
                        walk(arm["body"])
                elif stmt.kind == "state_machine":
                    for case in stmt.data.get("cases", []):
                        walk(case["body"])
                else:
                    for v in stmt.data.values():
                        if isinstance(v, list):
                            scan_tokens(v)

        walk(stmts)
        return out

    def _parse_single_sentence_action(self, entry: _AlgoEntry) -> list[Stmt] | None:
        """If a `<p>`-only imperative algorithm has a single-sentence action clause (`To <dfn> ..., <stmt>.`), parse it."""
        if entry.ol_el is not None or entry.inline_tokens is not None or entry.symbol.kind != "algorithm":
            return None
        tokens = tokenize_inline(entry.header_p, self.ignored)
        text_only = " ".join(token.val.lower() for token in tokens if token.kind == "text")
        if not re.match(r"^to\b", text_only.strip()):
            return None
        if re.search(r"\b(?:return|replace|remove|increase|subtract|for\s+each)\b", text_only):
            return None
        dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn" and token.meta.get("id") == entry.symbol.id), -1)
        if dfn_idx < 0:
            return None
        after_comma = ExprCompiler._tokens_after_regex(tokens[dfn_idx + 1 :], r",")
        if not after_comma:
            return None
        sent1: list[Tok] = []
        for token in after_comma:
            if token.kind == "text" and "." in token.val:
                pre_dot = token.val.split(".", 1)[0].strip()
                if pre_dot:
                    sent1.append(Tok("text", pre_dot))
                break
            sent1.append(token)
        if not sent1:
            return None
        imp_parser = ImperativeParser(self.registry, self.ignored, self.source_name, active_state_type=entry.state_type, infer_error_enum=True)
        try:
            return imp_parser._parse_flat_tokens(sent1, entry.line)
        except CompileError:
            return None

    def _analyze_effect_facts(self, entry: _AlgoEntry, stmts: list[Stmt]) -> dict[str, Any]:
        """Collect structural facts from `stmts` for Pass 1b1 `lean-effect` inference."""
        context_names = {param.name for param in entry.symbol.context_params}
        exp_params = [
            param for param in entry.symbol.params if not (param.implicit or param.instance) and not is_proof_param(param) and param.name not in context_names
        ]
        param_names = {param.name for param in exp_params}
        param_types = {param.name: param.type for param in exp_params}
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
        return_call_symbols: list[Symbol] = []
        call_sites: list[tuple[Symbol, list[Tok]]] = []

        def tokens_mention_first(tokens: list[Any]) -> bool:
            if not first_param:
                return False
            for token_idx, token in enumerate(tokens):
                if getattr(token, "kind", None) == "var" and sanitize_ident(token.val) in aliases_of_first:
                    return True
                slot_hit = _resolve_this_slot(tokens[token_idx:], self.registry, entry.line)
                if slot_hit is not None and slot_hit[0] in aliases_of_first:
                    return True
            return False

        def call_passes_param_pos(tokens: list[Any]) -> bool:
            vars_in_call = [sanitize_ident(token.val) for token in tokens if getattr(token, "kind", None) == "var"]
            if not vars_in_call:
                return False
            pos_v = vars_in_call[-1]
            return pos_v in param_names and pos_v not in local_let_vars and param_types.get(pos_v) == "Nat"

        def walk(stmts: list[Stmt]) -> None:
            nonlocal has_throw, has_record_error, has_return_failure, has_value_return
            nonlocal advances_param_pos, mutates_first_param
            for stmt in stmts:
                if stmt.kind == "throw":
                    has_throw = True
                elif stmt.kind == "record_error":
                    has_record_error = True
                elif stmt.kind == "return_failure":
                    has_return_failure = True
                elif stmt.kind == "return":
                    expr_tokens = stmt.data.get("expr") or []
                    if expr_tokens:
                        has_value_return = True
                    for token in expr_tokens:
                        if getattr(token, "kind", None) == "ref":
                            resolved_symbol = self.registry.resolve_token(token, entry.line, required=False)
                            if resolved_symbol is not None and resolved_symbol.kind in ("algorithm", "predicate", "state-machine"):
                                return_call_symbols.append(resolved_symbol)
                elif stmt.kind == "inc":
                    target_tokens = stmt.data.get("target") or []
                    if len(target_tokens) == 1 and getattr(target_tokens[0], "kind", None) == "var":
                        v = sanitize_ident(target_tokens[0].val)
                        if (v == last_param or (len(exp_params) == 1 and v == first_param)) and v not in local_let_vars and param_types.get(v) == "Nat":
                            advances_param_pos = True
                elif stmt.kind == "let":
                    lvars = stmt.data.get("vars") or []
                    stmt_expr_tokens = stmt.data.get("expr") or []
                    for lean_var in lvars:
                        local_let_vars.add(sanitize_ident(lean_var))
                    leading_expr_text = " ".join(
                        token.val.lower() for token in stmt_expr_tokens if getattr(token, "kind", None) in ("text", "ref")
                    ).strip()
                    allocates_fresh = bool(
                        re.match(r"^(?:a\s+new|an\s+empty|a\s+clone\s+of|a\s+copy\s+of)\b", leading_expr_text)
                    )
                    if len(lvars) == 1 and not allocates_fresh and tokens_mention_first(stmt_expr_tokens):
                        aliases_of_first.add(sanitize_ident(lvars[0]))
                    for token in stmt_expr_tokens:
                        if getattr(token, "kind", None) == "ref":
                            resolved_symbol = self.registry.resolve_token(token, entry.line, required=False)
                            if resolved_symbol is not None and resolved_symbol.kind in ("algorithm", "predicate", "state-machine"):
                                call_sites.append((resolved_symbol, stmt_expr_tokens))
                elif stmt.kind in ("set", "append", "prepend", "empty_list"):
                    if tokens_mention_first(stmt.data.get("target") or []):
                        mutates_first_param = True
                elif stmt.kind in ("remove_first", "remove_last", "remove_trim", "remove_all", "replace_at"):
                    target_raw = stmt.data.get("target")
                    if isinstance(target_raw, str) and sanitize_ident(target_raw) in aliases_of_first:
                        mutates_first_param = True
                    elif isinstance(target_raw, list) and tokens_mention_first(target_raw):
                        mutates_first_param = True
                elif stmt.kind == "call_stmt":
                    called_symbol: Symbol | None = stmt.data.get("sym")
                    call_tokens = stmt.data.get("toks") or []
                    if called_symbol is not None:
                        call_sites.append((called_symbol, call_tokens))
                elif stmt.kind == "if":
                    walk(stmt.data["then"])
                    walk(stmt.data["else"])
                elif stmt.kind in ("while", "foreach", "foreach_map"):
                    walk(stmt.data["body"])
                elif stmt.kind == "switch":
                    for arm in stmt.data.get("arms", []):
                        walk(arm["body"])
                elif stmt.kind == "state_machine":
                    for case in stmt.data.get("cases", []):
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
            "return_call_syms": return_call_symbols,
            "call_sites": call_sites,
            "all_callees": self._collect_all_called_symbols(stmts, entry.line),
            "param_names": param_names,
            "tokens_mention_first": tokens_mention_first,
            "call_passes_param_pos": call_passes_param_pos,
        }

    def _infer_effects(self) -> None:
        """Pass 1b1: Parse algorithm bodies and infer `lean-effect` via call-graph fixpoint."""
        facts_by_id: dict[str, dict[str, Any]] = {}
        for entry in self._algo_entries:
            stmts: list[Stmt] | None = None
            if entry.ol_el is not None:
                imp_parser = ImperativeParser(
                    self.registry,
                    self.ignored,
                    self.source_name,
                    active_error_type=None,
                    active_state_type=entry.state_type,
                    infer_error_enum=True,
                )
                try:
                    stmts = imp_parser.parse_ol(entry.ol_el)
                except CompileError:
                    stmts = None
            elif entry.inline_tokens is not None:
                imp_parser = ImperativeParser(
                    self.registry,
                    self.ignored,
                    self.source_name,
                    active_error_type=None,
                    active_state_type=entry.state_type,
                    infer_error_enum=True,
                )
                try:
                    stmts = imp_parser._parse_flat_tokens(entry.inline_tokens, entry.line)
                except CompileError:
                    stmts = None
            elif not entry.explicit_effect:
                stmts = self._parse_single_sentence_action(entry)
            entry.parsed_stmts = stmts
            if stmts is not None:
                facts_by_id[entry.symbol.id] = self._analyze_effect_facts(entry, stmts)

        changed = True
        while changed:
            changed = False
            for entry in self._algo_entries:
                if entry.explicit_effect or entry.symbol.kind == "state-machine":
                    continue
                facts = facts_by_id.get(entry.symbol.id)
                if facts is None:
                    continue
                all_callees: list[Symbol] = facts["all_callees"]
                calls_parse = any(callee.effect == "parse" for callee in all_callees)
                calls_sm = any(callee.kind == "state-machine" or callee.effect == "state-machine" for callee in all_callees)
                returns_parse = any(callee.effect == "parse" for callee in facts["return_call_syms"])
                calls_mut_pos_on_param = any(
                    callee.effect == "mut-pos" and facts["call_passes_param_pos"](call_tokens)
                    for callee, call_tokens in facts["call_sites"]
                )
                calls_mut_self_on_first = any(
                    callee.effect == "mut-self" and facts["tokens_mention_first"](call_tokens)
                    for callee, call_tokens in facts["call_sites"]
                )

                if facts["has_throw"]:
                    new_effect = "except"
                elif facts["has_record_error"] or (calls_parse and (facts["has_return_failure"] or returns_parse)):
                    new_effect = "parse"
                elif facts["has_return_failure"]:
                    new_effect = "option"
                elif facts["advances_param_pos"] or calls_mut_pos_on_param:
                    new_effect = "mut-pos"
                elif (
                    not facts["has_value_return"]
                    and not entry.state_type
                    and not calls_sm
                    and (facts["mutates_first_param"] or calls_mut_self_on_first)
                ):
                    new_effect = "mut-self"
                else:
                    new_effect = "pure"

                if new_effect != entry.symbol.effect:
                    entry.symbol.effect = new_effect
                    changed = True

        for symbol in self.registry.local_symbols.values():
            if symbol.aliasing == "alias-via-store":
                raise CompileError(
                    "Lean-Aliasing: alias-via-store is not yet implemented (see ADR 0012).",
                    source=self.source_name,
                    line=el_line(self._dfn_p_map.get(symbol.id)),
                )
        # Enforce fail-closed undeclared-mutation check across all specs (P11 Option B).
        for entry in self._algo_entries:
            if entry.explicit_effect or entry.is_setter or entry.symbol.kind == "state-machine":
                continue
            facts = facts_by_id.get(entry.symbol.id)
            if facts is None:
                continue
            calls_mut_pos_on_param = any(
                callee.effect == "mut-pos" and facts["call_passes_param_pos"](call_tokens)
                for callee, call_tokens in facts["call_sites"]
            )
            calls_mut_self_on_first = any(
                callee.effect == "mut-self" and facts["tokens_mention_first"](call_tokens)
                for callee, call_tokens in facts["call_sites"]
            )
            if (
                facts["mutates_first_param"]
                or calls_mut_self_on_first
                or facts["advances_param_pos"]
                or calls_mut_pos_on_param
            ):
                raise CompileError(
                    f"Algorithm '{entry.symbol.local_name}' mutates a parameter in place without declaring "
                    "`in place`, `updating <var>`, or an explicit `lean-effect`.",
                    source=self.source_name,
                    line=entry.line,
                )
        if self.aliasing == "explicit-in-place-algorithms":
            for symbol in self.registry.local_symbols.values():
                if symbol.kind == "algorithm" and symbol.effect == "mut-self" and symbol.aliasing != "both":
                    raise CompileError(
                        f"Algorithm '{symbol.local_name}' has effect 'mut-self' under "
                        "'Lean-Aliasing: explicit-in-place-algorithms' and must declare or inherit 'lean-aliasing=\"both\"'.",
                        source=self.source_name,
                        line=el_line(self._dfn_p_map.get(symbol.id)),
                    )

    def _infer_error_types(self) -> None:
        """Pass 1b2: Infer `error_type` for `parse`, `state-machine`, and `except` algorithms, propagating across call edges."""
        call_edges: dict[str, tuple[Symbol, list[Symbol], int]] = {}
        for entry in self._algo_entries:
            symbol = entry.symbol
            is_parse_like = symbol.kind == "state-machine" or symbol.effect in ("parse", "state-machine")
            if not is_parse_like and symbol.effect != "except":
                continue
            stmts = entry.parsed_stmts
            if stmts is None:
                continue
            line = entry.line
            if symbol.effect == "except":
                thrown_type = self._find_thrown_type(stmts, line)
                if thrown_type:
                    symbol.error_type = thrown_type
                continue
            direct_errs, callees = self._collect_error_and_callees(stmts, line)
            if len(direct_errs) > 1:
                raise CompileError(
                    f"Algorithm '{symbol.local_name}' references multiple distinct error enum types: {sorted(direct_errs)}.",
                    source=self.source_name,
                    line=line,
                )
            if len(direct_errs) == 1:
                symbol.error_type = next(iter(direct_errs))
            elif callees:
                call_edges[symbol.id] = (symbol, callees, line)

        changed = True
        while changed:
            changed = False
            for section_id, (symbol, callees, line) in list(call_edges.items()):
                if symbol.error_type is not None:
                    continue
                callee_errs = {callee.error_type for callee in callees if callee.error_type is not None}
                if len(callee_errs) > 1:
                    raise CompileError(
                        f"Algorithm '{symbol.local_name}' calls parsers with conflicting error types: {sorted(callee_errs)}.",
                        source=self.source_name,
                        line=line,
                    )
                if len(callee_errs) == 1:
                    symbol.error_type = next(iter(callee_errs))
                    changed = True

    def _callee_ret_safe_for_caller(self, callee: Symbol, caller: Symbol) -> str | None:
        """Return `callee.return_type` if concrete or if all its implicit type vars are bound in `caller.params`."""
        ret = callee.return_type
        if not ret:
            return None
        caller_impl = {param.name for param in caller.params if param.implicit and param.name}
        for callee_param in callee.params:
            if callee_param.implicit and callee_param.name and callee_param.name not in caller_impl:
                if re.search(rf"\b{re.escape(callee_param.name)}\b", ret):
                    return None
        return ret

    def _infer_ret_from_header_phrase(self, tokens: list[Tok], entry: _AlgoEntry) -> str | None:
        """Parse return type from `They return [failure or] <type>` / `if these steps return true` / declarative `return ...`."""
        text_only = " ".join(token.val.lower() for token in tokens if token.kind == "text")
        if re.search(r"\bif\s+(?:the|these)(?:\s+following)?\s+steps\s+return\s+true\b", text_only):
            return "Bool"
        if re.match(r"^to\s+check\s+if\b", text_only.strip()):
            return "Bool"

        # Declarative `To <dfn> ... into a(n) <type-ref>, ...`
        dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn" and token.meta.get("id") == entry.symbol.id), -1)
        if dfn_idx >= 0 and entry.ol_el is None and entry.inline_tokens is None:
            after_dfn = tokens[dfn_idx + 1 :]
            after_into = ExprCompiler._tokens_after_regex(after_dfn, r"\binto\s+an?\b")
            if after_into and after_into[0].kind == "ref":
                resolved_symbol = self.registry.resolve_token(after_into[0], entry.line, required=False)
                if resolved_symbol is not None:
                    lean_type = _resolve_symbol_as_lean_type(resolved_symbol, self.registry)
                    if lean_type:
                        return lean_type

        # Sentence-level `They return <T>.` / `which return <T>:` / `returns <T>` / declarative `return ...`
        is_they_return = bool(re.search(r"\bthey\s+return\b", text_only))
        is_which_return = bool(re.search(r"\bwhich\s+return\b", text_only))
        after_ret = ExprCompiler._tokens_after_regex(tokens, r"\b(?:they\s+return|which\s+return|returns|return)\b")
        if not after_ret:
            return None
        # Slice to end of sentence (`.` or `:`); `They return <T>` must end with `.`, never `:`.
        sentence: list[Tok] = []
        for token in after_ret:
            if token.kind == "text":
                dot_idx = token.val.find(".")
                colon_idx = token.val.find(":")
                if is_they_return and colon_idx >= 0 and (dot_idx < 0 or colon_idx < dot_idx):
                    raise CompileError(
                        f"`They return <type>` on '{entry.symbol.local_name}' must end with a period `.`, not a colon `:`.",
                        source=self.source_name,
                        line=entry.line,
                    )
                stop_candidates = [idx for idx in (dot_idx, colon_idx) if idx >= 0]
                if stop_candidates:
                    stop_idx = min(stop_candidates)
                    pre = token.val[:stop_idx].strip()
                    if pre:
                        sentence.append(Tok("text", pre))
                    break
            sentence.append(token)
        if not sentence:
            return None

        sent_text = " ".join(token.val.lower() for token in sentence if token.kind == "text").strip()

        # Single-sentence `return [the result of [running]] <callee-ref>` (for `<p>`-only algorithms).
        # Stop before clause heads or type-denoting refs (including refined-type/value-type predicates)
        # so `return a(n) <type-ref> whose/consisting ...` resolves via `_resolve_ret_type_slice` below.
        if entry.ol_el is None and entry.inline_tokens is None and not is_they_return and not is_which_return:
            for token in sentence:
                if token.kind == "text" and re.search(r"\b(?:whose|representing|consisting|that|which)\b", token.val, flags=re.I):
                    break
                if token.kind == "ref":
                    resolved_symbol = self.registry.resolve_token(token, entry.line, required=False)
                    if resolved_symbol is None:
                        continue
                    if resolved_symbol.refined_type or resolved_symbol.value_type or resolved_symbol.kind in ("type", "struct", "enum", "sum", "set-family"):
                        break
                    if resolved_symbol.kind in ("algorithm", "predicate"):
                        safe_ret = self._callee_ret_safe_for_caller(resolved_symbol, entry.symbol)
                        if safe_ret:
                            return safe_ret
                        break

        # Strip leading `failure or` / `failure,` / `(?:null|nothing) or`
        is_opt_null = bool(re.match(r"^(?:null|nothing)\s+or\b", sent_text))
        cleaned_sent = list(sentence)
        if cleaned_sent and cleaned_sent[0].kind == "text":
            var0 = re.sub(r"^(?:failure(?:\s*,\s*|\s+or\s+)|(?:null|nothing)\s+or\s+)", "", cleaned_sent[0].val.strip(), flags=re.I).strip()
            if var0:
                cleaned_sent[0] = Tok("text", var0)
            else:
                cleaned_sent.pop(0)

        cleaned_text = " ".join(token.val.lower() for token in cleaned_sent if token.kind == "text").strip()
        cleaned_full = " ".join(token.val.lower() for token in cleaned_sent if token.kind in ("text", "ref")).strip()

        # `a [<a>tuple</a>|tuple] of <T1> and <T2>`
        if re.match(r"^an?\s+tuple\s+of\b", cleaned_full):
            after_of = ExprCompiler._tokens_after_regex(cleaned_sent, r"\bof\b")
            and_idx = next((i for i, token in enumerate(after_of) if token.kind == "text" and re.search(r"\band\b", token.val, flags=re.I)), -1)
            if and_idx >= 0:
                and_token = after_of[and_idx]
                and_match = re.search(r"\band\b", and_token.val, flags=re.I)
                assert and_match is not None
                lhs_token = after_of[:and_idx] + ([Tok("text", and_token.val[: and_match.start()].strip())] if and_token.val[: and_match.start()].strip() else [])
                rhs_token = ([Tok("text", and_token.val[and_match.end() :].strip())] if and_token.val[and_match.end() :].strip() else []) + after_of[and_idx + 1 :]
                type1 = self._resolve_ret_type_slice(lhs_token, entry.line, entry.symbol)
                type2 = self._resolve_ret_type_slice(rhs_token, entry.line, entry.symbol)
                if type1 and type2:
                    base = f"{type1} × {type2}"
                    return f"Option ({base})" if is_opt_null else base

        # Disjunctive return types (`an <a>opaque payload</a>, or an <a>empty payload</a>`)
        refs_in_ret = [token for token in cleaned_sent if token.kind == "ref"]
        if len(refs_in_ret) >= 2 and re.search(r"\bor\b", cleaned_text):
            resolved_refs = [self.registry.resolve_token(ref_token, entry.line, required=False) for ref_token in refs_in_ret]
            for resolved_symbol in resolved_refs:
                if resolved_symbol is not None and resolved_symbol.member_of:
                    parent = self.registry.find_by_type_name(resolved_symbol.member_of)
                    base = self.registry.ref_for_lean(parent) if parent is not None else resolved_symbol.member_of
                    return f"Option {base}" if is_opt_null else base
            for resolved_symbol in resolved_refs:
                if resolved_symbol is not None and resolved_symbol.kind == "const" and "." in resolved_symbol.lean_name:
                    prefix = resolved_symbol.lean_name.rsplit(".", 1)[0]
                    parent = self.registry.find_by_type_name(prefix)
                    if parent is not None and parent.kind in ("type", "struct", "sum", "enum"):
                        base = _resolve_symbol_as_lean_type(parent, self.registry) or self.registry.ref_for_lean(parent)
                        return f"Option {base}" if is_opt_null else base

        # Stop before `whose` / `representing` / `consisting` to extract the head return type
        head_tokens: list[Tok] = []
        for token in cleaned_sent:
            if token.kind == "text" and re.search(r"\b(?:whose|representing|consisting|that|which)\b", token.val, flags=re.I):
                pre = re.split(r"\b(?:whose|representing|consisting|that|which)\b", token.val, maxsplit=1, flags=re.I)[0].strip()
                if pre:
                    head_tokens.append(Tok("text", pre))
                break
            head_tokens.append(token)

        # Only resolve head type for explicit `They return ...` / `which return ...` / `returns ...` or `return a(n) <type>`
        if is_they_return or is_which_return or re.search(r"\breturns\b", text_only) or re.match(r"^an?\b", cleaned_text):
            lean_type = self._resolve_ret_type_slice(head_tokens, entry.line, entry.symbol)
            if lean_type:
                if is_opt_null:
                    return f"Option ({lean_type})" if " " in lean_type else f"Option {lean_type}"
                return lean_type
        return None

    def _resolve_ret_type_slice(self, tokens: list[Tok], line: int, symbol: Symbol) -> str | None:
        bound_tvs = {param.name for param in symbol.params if param.implicit and param.name}
        sl_map, _ = extract_text_typeclasses(symbol.params)
        lean_type, _ = _resolve_clause_type(tokens, self.registry, line, allowed_type_vars=bound_tvs)
        if not lean_type:
            for token in tokens:
                if token.kind == "ref":
                    resolved_symbol = self.registry.resolve_token(token, line, required=False)
                    if resolved_symbol is not None:
                        lean_type = _resolve_symbol_as_lean_type(resolved_symbol, self.registry)
                        if lean_type:
                            break
        if not lean_type:
            plain = " ".join(token.val for token in tokens if token.kind == "text").strip()
            if plain:
                lean_type, _ = _resolve_plain_type_phrase(plain, self.registry, allow_parameterized=False)
        if not lean_type:
            return None
        # Substitute `String` -> `StrType` under `[StringLike StrType CharType]` (P11 Part 1).
        if lean_type == "String" and len(sl_map) == 1:
            return next(iter(sl_map))
        # Fail closed on untyped bare container return types (e.g. `They return a <a>list</a>.` without `of <T>`).
        if is_bare_type_ctor(lean_type, self.registry):
            raise CompileError(
                f"Untyped bare container return type `{lean_type}` on '{symbol.local_name}'; "
                "specify element type (e.g. `of <var>Elem</var>`) or `lean-ret`.",
                source=self.source_name,
                line=line,
            )
        return lean_type

    def _infer_return_types(self) -> None:
        """Pass 1b3: Infer `return_type` from header prose, effect defaults, and state-machine callers (compiled + `lean-manual`)."""
        all_entries = self._algo_entries + self._manual_algo_entries
        changed = True
        while changed:
            changed = False
            for entry in all_entries:
                symbol = entry.symbol
                if entry.explicit_return_type or symbol.return_type or symbol.kind not in ("algorithm", "predicate"):
                    continue
                if symbol.kind == "predicate":
                    symbol.return_type = "Bool"
                    changed = True
                    continue

                tokens = tokenize_inline(entry.header_p, self.ignored)
                inferred = self._infer_ret_from_header_phrase(tokens, entry)

                if not inferred and not entry.is_manual and entry.parsed_stmts is not None:
                    # Check if this algorithm calls a `state-machine` (e.g. Web IDL setters returning `Struct × List Err`)
                    callees = self._collect_all_called_symbols(entry.parsed_stmts, entry.line)
                    sm_callee = next(
                        (callee for callee in callees if (callee.kind == "state-machine" or callee.effect == "state-machine") and callee.error_type),
                        None,
                    )
                    context_names = {param.name for param in symbol.context_params}
                    non_context_params = [
                        param for param in symbol.params if not (param.implicit or param.instance) and not is_proof_param(param) and param.name not in context_names
                    ]
                    if sm_callee is not None and non_context_params:
                        param0_struct = self.registry.find_by_type_name(non_context_params[0].type)
                        if param0_struct is not None and param0_struct.kind == "struct":
                            inferred = f"{non_context_params[0].type} × List {sm_callee.error_type}"

                if not inferred:
                    context_names = {param.name for param in symbol.context_params}
                    non_context_params = [
                        param for param in symbol.params if not (param.implicit or param.instance) and not is_proof_param(param) and param.name not in context_names
                    ]
                    if symbol.effect == "mut-self" and non_context_params:
                        inferred = non_context_params[0].type
                    elif not entry.is_manual and symbol.effect == "except" and non_context_params and entry.parsed_stmts is not None:
                        efacts = self._analyze_effect_facts(entry, entry.parsed_stmts)
                        if efacts["mutates_first_param"] and not efacts["has_value_return"]:
                            inferred = non_context_params[0].type
                    elif symbol.effect == "mut-pos" and (entry.parsed_stmts is None or not any(stmt.kind == "return" for stmt in entry.parsed_stmts)):
                        inferred = "Unit"

                if inferred:
                    symbol.return_type = inferred
                    changed = True

    def _propagate_all_context_params(self) -> None:
        """Pass 1b4: Propagate `context_params` across ALL algorithms, state machines, setters, and grammar rules."""
        self._grammar_comp.discover_implicit_context_params()
        for pname, origin_line in self._grammar_comp.context_origin_lines.items():
            prev_origin_line = self._context_origin_lines.get(pname)
            if prev_origin_line is None or origin_line < prev_origin_line:
                self._context_origin_lines[pname] = origin_line

        # Build dependency graph from symbols/grammar rules -> referenced symbols
        algo_callees: dict[str, list[Symbol]] = {}
        for entry in self._algo_entries:
            deps: list[Symbol] = []
            seen_ids: set[str] = set()
            if entry.parsed_stmts is not None:
                for called_symbol in self._collect_all_called_symbols(entry.parsed_stmts, entry.line):
                    if called_symbol.id not in seen_ids:
                        seen_ids.add(called_symbol.id)
                        deps.append(called_symbol)
            else:
                tokens = tokenize_inline(entry.header_p, self.ignored)
                dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn" and token.meta.get("id") == entry.symbol.id), -1)
                for token in tokens[dfn_idx + 1 :] if dfn_idx >= 0 else tokens:
                    if token.kind == "ref":
                        resolved_symbol = self.registry.resolve_token(token, entry.line, required=False)
                        if resolved_symbol is not None and resolved_symbol.kind in ("algorithm", "predicate", "state-machine", "grammar") and resolved_symbol.id not in seen_ids:
                            seen_ids.add(resolved_symbol.id)
                            deps.append(resolved_symbol)
            algo_callees[entry.symbol.id] = deps

        gram_deps: dict[str, list[Symbol]] = {}
        for section_id in self._grammar_comp.order_added:
            grammar_entry = self._grammar_comp.entries[section_id]
            # Seed grammar symbol's `context_params` from its `direct_ctx_params` (including auto-discovered `Option <Struct>`)
            seen_grammar_params = {param.name for param in grammar_entry.symbol.context_params}
            for param in grammar_entry.direct_context_params:
                if param.name not in seen_grammar_params:
                    grammar_entry.symbol.context_params.append(param)
                    seen_grammar_params.add(param.name)
            deps = []
            seen_ids = set()
            for container in [grammar_entry.p_el, *grammar_entry.tail]:
                for algo_el in find_all(container, "a", self.ignored):
                    href = algo_el.get("href") or ""
                    resolved_symbol = self.registry.resolve_href(href)
                    if resolved_symbol is not None and resolved_symbol.id != section_id and resolved_symbol.kind in ("grammar", "algorithm", "predicate", "state-machine") and resolved_symbol.id not in seen_ids:
                        seen_ids.add(resolved_symbol.id)
                        deps.append(resolved_symbol)
            gram_deps[section_id] = deps

        changed = True
        while changed:
            changed = False
            for entry in self._algo_entries:
                symbol = entry.symbol
                existing = {param.name for param in symbol.context_params}
                for dep in algo_callees.get(symbol.id, ()):
                    for context_param in dep.context_params:
                        if context_param.name not in existing:
                            symbol.context_params.append(context_param)
                            existing.add(context_param.name)
                            changed = True
            for section_id in self._grammar_comp.order_added:
                grammar_entry = self._grammar_comp.entries[section_id]
                symbol = grammar_entry.symbol
                existing = {param.name for param in symbol.context_params}
                for dep in gram_deps.get(section_id, ()):
                    for context_param in dep.context_params:
                        if context_param.name not in existing:
                            symbol.context_params.append(context_param)
                            existing.add(context_param.name)
                            changed = True

        # Deterministically order non-explicit propagated context params by first-introduction source line
        for entry in self._algo_entries:
            symbol = entry.symbol
            if not entry.explicit_context_params and len(symbol.context_params) > 1:
                symbol.context_params = [
                    param
                    for _, param in sorted(
                        enumerate(symbol.context_params),
                        key=lambda pair: (self._context_origin_lines.get(pair[1].name, 10**9), pair[0]),
                    )
                ]
            if symbol.context_params:
                existing_pnames = {param.name for param in symbol.params}
                missing_context = [context_param for context_param in symbol.context_params if context_param.name not in existing_pnames]
                if missing_context:
                    symbol.params = missing_context + list(symbol.params)

        for section_id in self._grammar_comp.order_added:
            grammar_entry = self._grammar_comp.entries[section_id]
            if not grammar_entry.explicit_context_params and len(grammar_entry.symbol.context_params) > 1:
                grammar_entry.symbol.context_params = [
                    param
                    for _, param in sorted(
                        enumerate(grammar_entry.symbol.context_params),
                        key=lambda pair: (self._context_origin_lines.get(pair[1].name, 10**9), pair[0]),
                    )
                ]
        self._grammar_comp.context_origin_lines.update(self._context_origin_lines)

    # --- Pass 2: Emit Lean 4 definitions in document order ---

    def _pass2_emit(self) -> None:
        emitted_families: set[str] = set()
        emitted_structs: set[str] = set()
        emitted_grammar = False

        # Pre-populate struct field specs so algorithms appearing before their associated `<dl lean-kind="struct">`
        # (e.g. heading-hosted `<hN dfn algorithm>`) already know every field's exact Lean type.
        struct_field_specs: dict[str, list[FieldSpec]] = {}
        for sname, field_pairs in self._struct_fields.items():
            inferred_field_specs: list[FieldSpec] = []
            for field_p, field_dfn in field_pairs:
                field_spec = infer_field_spec(field_p, field_dfn, sname, self.registry, self.ignored, self.source_name)
                inferred_field_specs.append(field_spec)
                field_symbol = self.registry.local_symbols.get(field_spec.spec_id)
                if field_symbol is not None:
                    field_symbol.type = field_spec.type
                    field_symbol.return_type = field_spec.type
            struct_field_specs[sname] = inferred_field_specs
            struct_symbol_pre = self.registry.find_by_type_name(sname)
            if struct_symbol_pre is not None:
                struct_symbol_pre.fields = inferred_field_specs

        # Compile and queue all invariant groups and unclaimed `<Type>.Invariant` blocks up front so
        # `reg.pred_deps` / `reg.inv_clause_deps` are populated before state machines and algorithms compile;
        # `_flush_blocks_topologically()` orders them AFTER all referenced helpers/grammars and BEFORE callers.
        unclaimed_sum_invs = [
            pair for pair in self._type_invariants.values() if pair[0].kind != "struct"
        ]
        unclaimed_struct_invs = [
            pair for pair in self._type_invariants.values() if pair[0].kind == "struct"
        ]
        for invariant_symbol, invariant_els in unclaimed_sum_invs:
            self._emit_block(
                compile_type_invariant(
                    invariant_els,
                    invariant_symbol,
                    self.registry,
                    self.ignored,
                    self.source_name,
                )
            )
        for group in self._invariant_groups:
            assert group.subject is not None
            self._emit_block(
                compile_invariant_group(
                    group.items,
                    group.symbol,
                    group.subject,
                    self.registry,
                    self.ignored,
                    self.source_name,
                    group_line=group.line,
                )
            )
        for invariant_symbol, invariant_els in unclaimed_struct_invs:
            self._emit_block(
                compile_type_invariant(
                    invariant_els,
                    invariant_symbol,
                    self.registry,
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
            unit_kind = self._container_kind(unit)

            # 0b. Heading-hosted `<hN dfn>` / `<hN dfn algorithm>`
            if tag in ("h2", "h3", "h4", "h5", "h6") and el_has_attr(el, "data-dfn-type"):
                self._emit_heading_dfn(unit)
                continue

            # 1. Enum container (`<table>`, `<dl>`, `<ul>`)
            if tag in ("table", "dl", "ul") and unit_kind == "enum":
                enum_name = el_attr(el, "data-lean-name")
                assert enum_name is not None
                enum_symbol = self.registry.find_by_type_name(enum_name)
                assert enum_symbol is not None and enum_symbol.ctors is not None
                spec_name_fn = el_attr(el, "data-lean-spec-name-fn")
                deriving = el_attr(el, "data-lean-deriving") or "DecidableEq, Repr"
                self._emit_block(compile_enum(el, enum_name, enum_symbol.ctors, spec_name_fn, deriving, self.source_name))
                continue

            # 1b. Struct `<dl lean-kind="struct" lean-name="...">`
            if tag == "dl" and unit_kind == "struct":
                struct_name = el_attr(el, "data-lean-name")
                assert struct_name is not None
                if struct_name not in emitted_structs:
                    emitted_structs.add(struct_name)
                    field_specs = struct_field_specs.get(struct_name, [])
                    all_have_defaults = all(field_spec.default is not None for field_spec in field_specs)
                    default_deriving = "Repr, Inhabited" if all_have_defaults else "Repr"
                    deriving_list = el_attr(el, "data-lean-deriving") or default_deriving
                    self._emit_block(compile_struct(el, struct_name, field_specs, deriving_list, self.source_name))
                continue

            # 2. Lookup table (`<table>`)
            if tag == "table" and unit_kind == "lookup-table":
                meta = self._lookup_table_meta[id(el)]
                self._emit_block(compile_lookup_table(el, meta, self.ignored, self.source_name, registry=self.registry))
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

                for dfn in dfns:
                    if el_has_attr(dfn, "data-lean-ignore"):
                        continue
                    if not el_has_lean_attr(dfn):
                        continue
                    fragment = (dfn.get("id") or "").strip()
                    symbol = self.registry.local_symbols.get(fragment)
                    if symbol is None:
                        continue
                    if symbol.manual is not None:
                        continue
                    if symbol.kind == "type":
                        continue
                    if symbol.kind == "invariant":
                        # Emitted via `_invariant_groups`
                        continue
                    if symbol.kind == "lookup-table":
                        # Emitted when the accompanying `<table>` is processed
                        continue
                    if symbol.field_name is not None:
                        # Emitted as part of its parent `struct`
                        continue
                    if symbol.id in self._grammar_comp.measure_dfn_ids:
                        continue

                    if symbol.kind == "const":
                        lines, _ = compile_const(el, dfn, symbol, self.ignored, self.source_name)
                        self._emit_block(lines)
                    elif symbol.kind == "set-family" and not symbol.member_of:
                        # Family-type declaration `<dfn>`; `inductive` + `.contains` is emitted after its last member.
                        continue
                    elif symbol.kind in ("set", "set-family"):
                        lines = compile_set(
                            el,
                            dfn,
                            symbol,
                            self.registry,
                            self.ignored,
                            self.source_name,
                            scope_elem_type=unit.scope.elem_type,
                            scope_params=(unit.scope.params if unit.scope.kind == "set" else None),
                        )
                        if symbol.refined_type:
                            lines.extend(emit_refinement_struct(symbol, self.source_name, el_line(dfn) or el_line(el), registry=self.registry))
                        self._emit_block(lines)
                        # If this is the last member of a set-family, emit the `inductive` + `.contains` right after!
                        if symbol.member_of and symbol.member_of not in emitted_families:
                            members = self._set_families.get(symbol.member_of, [])
                            if members and members[-1][0].id == symbol.id:
                                emitted_families.add(symbol.member_of)
                                fam_type = members[0][2]
                                family_deriving = self._set_family_deriving.get(symbol.member_of, "DecidableEq, Repr")
                                fam_ctors = [CtorSpec(spec_id=member_symbol.id, text=member_symbol.link_texts[0] if member_symbol.link_texts else member_ctor, ctor=member_ctor, pred=member_symbol.lean_name) for member_symbol, member_ctor, _ in members]
                                decl_symbol = self._set_family_decls.get(symbol.member_of)
                                if decl_symbol is not None:
                                    decl_symbol.ctors = fam_ctors
                                    decl_symbol.type = "Type"
                                else:
                                    fam_symbol = Symbol(
                                        spec=self.loaded.shortname,
                                        id=f"lean-set-family-{symbol.member_of.lower()}",
                                        lean_name=bs_lean.qualifyLeanName(symbol.member_of, self.namespace),
                                        local_name=symbol.member_of,
                                        kind="set-family",
                                        module=self.module,
                                        link_texts=[symbol.member_of],
                                        ctors=fam_ctors,
                                        type="Type",
                                    )
                                    self.registry.register(fam_symbol, is_local=True)
                                self._emit_block(compile_set_family(symbol.member_of, [(member_symbol, member_ctor) for member_symbol, member_ctor, _ in members], fam_type, family_deriving, self.source_name))
                    elif symbol.kind == "sum":
                        if symbol.member_of:
                            # Variant constructor `<dfn>`; emitted as part of its parent sum root
                            continue
                        self._emit_block(compile_sum(el, dfn, symbol, self.registry, self.ignored, self.source_name))
                    elif symbol.kind == "struct":
                        if symbol.local_name not in emitted_structs:
                            emitted_structs.add(symbol.local_name)
                            field_specs = struct_field_specs.get(symbol.local_name, [])
                            symbol.fields = field_specs
                            all_have_defaults = all(field_spec.default is not None for field_spec in field_specs)
                            default_deriving = "Repr, Inhabited" if all_have_defaults else "Repr"
                            deriving_list = el_attr(dfn, "data-lean-deriving") or el_attr(el, "data-lean-deriving") or default_deriving
                            self._emit_block(compile_struct(dfn, symbol.local_name, field_specs, deriving_list, self.source_name))
                    elif symbol.kind == "unit":
                        self._emit_block(compile_unit(el, dfn, symbol, self.registry, self.ignored, self.source_name))
                    elif symbol.kind == "alias":
                        self._emit_block(compile_alias(el, dfn, symbol, self.registry, self.ignored, self.source_name))
                    elif symbol.kind == "grammar":
                        emitted_grammar = True
                    elif symbol.kind in ("predicate", "algorithm"):
                        if unit.following and unit.following[0].tag == "ol":
                            ol = unit.following[0]
                            self._consumed_elements.add(id(ol))
                            self._emit_imperative_function(el, dfn, ol, symbol)
                        else:
                            tail = [x for x in unit.following if x.tag == "ul"][:1]
                            for table_el in tail:
                                self._consumed_elements.add(id(table_el))
                            lines = compile_declarative_definition(el, dfn, symbol, tail, self.registry, self.ignored, self.source_name)
                            if symbol.refined_type:
                                lines.extend(emit_refinement_struct(symbol, self.source_name, el_line(dfn) or el_line(el), registry=self.registry))
                            self._emit_block(lines)
                    else:
                        raise CompileError(f"Unsupported lean-kind '{symbol.kind}' for '{symbol.local_name}'.", source=self.source_name, line=el_line(dfn))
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
        heading_el = unit.el
        fragment = (heading_el.get("id") or "").strip()
        symbol = self.registry.local_symbols.get(fragment)
        if symbol is None or symbol.manual is not None or symbol.kind == "invariant":
            return
        if el_has_attr(heading_el, "data-algorithm"):
            header_p: Element | None = None
            ol_el: Element | None = None
            for next_el in unit.following:
                if next_el.tag == "ol":
                    ol_el = next_el
                    self._consumed_elements.add(id(next_el))
                    break
                if next_el.tag == "p":
                    header_p = next_el
            if ol_el is not None:
                if header_p is not None:
                    self._consumed_elements.add(id(header_p))
                self._emit_imperative_function(header_p if header_p is not None else heading_el, heading_el, ol_el, symbol, container_el=heading_el)
            elif header_p is not None:
                self._consumed_elements.add(id(header_p))
                self._emit_block(compile_declarative_definition(header_p, heading_el, symbol, [], self.registry, self.ignored, self.source_name))
            else:
                raise CompileError(f"Heading algorithm `{symbol.local_name}` has no `<ol>` or `<p>` body.", source=self.source_name, line=el_line(heading_el))
            return
        if symbol.kind == "const":
            lines, _ = compile_const(heading_el, heading_el, symbol, self.ignored, self.source_name)
            self._emit_block(lines)

    def _extract_type_equality_header_parts(self, p_el: Element) -> tuple[Tok, list[Tok], list[Tok]] | None:
        """If `p_el` begins with `A[n] <TypeRef>'s [<a>]equality[</a>] ...`, return `(type_ref, toks, tail_toks)`."""
        tokens = tokenize_inline(p_el, self.ignored)
        idx = 0
        if idx < len(tokens) and tokens[idx].kind == "text" and re.fullmatch(r"(?:a|an|the)", tokens[idx].val.strip(), flags=re.I):
            idx += 1
        if idx + 1 >= len(tokens) or tokens[idx].kind != "ref" or tokens[idx + 1].kind != "text":
            return None
        type_ref = tokens[idx]
        poss_text = tokens[idx + 1].val.lstrip()
        if not poss_text.startswith("'s"):
            return None
        after_s = poss_text[2:].lstrip()
        if re.match(r"^equality\b", after_s, flags=re.I):
            remaining = re.sub(r"^equality\b", "", after_s, count=1, flags=re.I).lstrip(" ,")
            tail_tokens = ([Tok("text", remaining)] if remaining else []) + tokens[idx + 2 :]
            return type_ref, tokens, tail_tokens
        if (
            not after_s
            and idx + 2 < len(tokens)
            and tokens[idx + 2].kind == "ref"
            and tokens[idx + 2].val.strip().lower() == "equality"
        ):
            tail_tokens = list(tokens[idx + 3 :])
            if tail_tokens and tail_tokens[0].kind == "text":
                cleaned = tail_tokens[0].val.lstrip(" ,")
                tail_tokens = ([Tok("text", cleaned)] if cleaned else []) + tail_tokens[1:]
            return type_ref, tokens, tail_tokens
        return None

    def _looks_like_type_equality_header(self, p_el: Element) -> bool:
        return self._extract_type_equality_header_parts(p_el) is not None

    def _parse_type_equality_header(self, p_el: Element) -> tuple[Symbol, list[Tok], list[Tok]] | None:
        """Resolve `A[n] <TypeRef>'s equality ...` to a local non-manual type symbol (skipping built-ins/manual types)."""
        parts = self._extract_type_equality_header_parts(p_el)
        if parts is None:
            return None
        type_ref, tokens, tail_tokens = parts
        line = el_line(p_el)
        type_symbol = self.registry.resolve_token(type_ref, line, required=False)
        if type_symbol is None:
            return None
        if type_symbol.spec != self.loaded.shortname or type_symbol.manual is not None:
            return None
        if type_symbol.kind not in ("struct", "sum", "enum", "set-family"):
            return None
        return type_symbol, tokens, tail_tokens

    @staticmethod
    def _extract_equality_vars(tail_tokens: list[Tok]) -> tuple[str, str]:
        """Extract the two `<var>` names from a `given <Type>s <var>a</var> and <var>b</var>` clause."""
        header_tokens = ExprCompiler._tokens_before_regex(tail_tokens, r"\b(?:returns?|is\s+true)\b|:")
        var_names: list[str] = []
        for token in header_tokens:
            if token.kind == "var" and token.val not in var_names:
                var_names.append(token.val)
        if len(var_names) >= 2:
            return var_names[0], var_names[1]
        return "a", "b"

    def _compile_equality_p_body(self, type_symbol: Symbol, tail_tokens: list[Tok], line: int) -> tuple[str, str, str]:
        """Compile declarative `<Type>'s equality` paragraph body into `(lean_bool_expr, binder_left, binder_right)`."""
        var_a, var_b = self._extract_equality_vars(tail_tokens)
        type_name = type_symbol.local_name
        env: dict[str, str] = {
            var_a: "left",
            var_b: "right",
            sanitize_ident(var_a): "left",
            sanitize_ident(var_b): "right",
            f"_ty_{var_a}": type_name,
            f"_ty_{var_b}": type_name,
            f"_ty_{sanitize_ident(var_a)}": type_name,
            f"_ty_{sanitize_ident(var_b)}": type_name,
        }
        expr_compiler = ExprCompiler(self.registry, self.source_name)
        tail_text = " ".join(token.val.lower() for token in tail_tokens if token.kind == "text")
        if re.search(r"\b(?:returns?|is)\s+true\s+if\b", tail_text):
            cond_tokens = ExprCompiler._tokens_after_regex(tail_tokens, r"\b(?:returns?|is)\s+true\s+if\b")
            cond_tokens = ExprCompiler._tokens_before_regex(cond_tokens, r";\s*otherwise\s+false\b|,?\s+and\s+false\s+otherwise\b")
            if cond_tokens and cond_tokens[-1].kind == "text":
                clause = cond_tokens[-1].val.rstrip(" .;")
                cond_tokens = cond_tokens[:-1] + ([Tok("text", clause)] if clause else [])
            if not cond_tokens:
                raise CompileError(
                    f"Empty condition in `{type_name}` equality definition.",
                    source=self.source_name,
                    line=line,
                )
            cond_expr = expr_compiler.compile_condition_tokens(cond_tokens, env, line)
        elif re.search(r"\breturns?\b", tail_text):
            ret_tokens = ExprCompiler._tokens_after_regex(tail_tokens, r"\breturns?\b")
            if ret_tokens and ret_tokens[-1].kind == "text":
                clause = ret_tokens[-1].val.rstrip(" .;")
                ret_tokens = ret_tokens[:-1] + ([Tok("text", clause)] if clause else [])
            cond_expr = expr_compiler.compile_expr(ret_tokens, env, line)
        else:
            raise CompileError(
                f"Unrecognized `{type_name}` equality definition prose.",
                source=self.source_name,
                line=line,
            )
        binder_a = "left" if re.search(r"\bleft\b", cond_expr) else "_left"
        binder_b = "right" if re.search(r"\bright\b", cond_expr) else "_right"
        return cond_expr, binder_a, binder_b

    def _try_emit_p_type_equality(self, el: Element, unit: ScopedUnit) -> None:
        """Compile an opted-in `<p>` defining a local type's `equality` into `instance : BEq <Type>`."""
        parsed = self._parse_type_equality_header(el)
        if parsed is None:
            return
        type_symbol, _, tail_tokens = parsed
        line = el_line(el)
        type_name = type_symbol.local_name
        tail_full = " ".join(token.val.lower() for token in tail_tokens if token.kind in ("text", "ref")).strip(" .")

        # Form 1: `A[n] <TypeRef>'s equality is itemwise equality.`
        if re.fullmatch(r"is\s+itemwise\s+equality", tail_full):
            if type_symbol.kind != "struct":
                raise CompileError(
                    f"`itemwise equality` is only supported for `struct` types, got '{type_symbol.kind}' for '{type_name}'.",
                    source=self.source_name,
                    line=line,
                )
            fields = type_symbol.fields or []
            if not fields:
                binders, body = "_left _right", "true"
            else:
                binders = "left right"
                body = " && ".join(f"(left.{field.name} == right.{field.name})" for field in fields)
            self._emit_block(
                [
                    f"/-- Structural equality compiled from `{self.source_name}`:L{line}. -/",
                    f"instance : BEq {type_name} where",
                    f"  beq {binders} := {body}",
                ]
            )
            return

        # Bare `<p>A <Type>'s equality, given ...:</p><ol>...</ol>`
        if unit.following and unit.following[0].tag == "ol":
            ol = unit.following[0]
            self._consumed_elements.add(id(ol))
            var_a, var_b = self._extract_equality_vars(tail_tokens)
            parser = ImperativeParser(self.registry, self.ignored, self.source_name)
            stmts = parser.parse_ol(ol)
            expr_compiler = ExprCompiler(self.registry, self.source_name)
            imp_compiler = ImperativeCompiler(self.registry, expr_compiler, self.source_name, effect="pure", ret_type="Bool")
            init_env: dict[str, str] = {
                var_a: "left",
                var_b: "right",
                sanitize_ident(var_a): "left",
                sanitize_ident(var_b): "right",
            }
            init_types: dict[str, str] = {var_a: type_name, var_b: type_name, sanitize_ident(var_a): type_name, sanitize_ident(var_b): type_name}
            body_lines = imp_compiler.compile_body(stmts, init_env, init_types)
            joined = "\n".join(body_lines)
            binder_a = "left" if re.search(r"\bleft\b", joined) else "_left"
            binder_b = "right" if re.search(r"\bright\b", joined) else "_right"
            block = [
                f"/-- Structural equality compiled from `{self.source_name}`:L{line}. -/",
                f"instance : BEq {type_name} where",
                *format_def_body(f"  beq {binder_a} {binder_b} :=", body_lines, indent="    "),
            ]
            self._emit_block(block)
            return

        # Form 2: `A[n] <TypeRef>'s equality, given <TypeRef>s |a| and |b|, returns true if <cond>; otherwise false.`
        cond_expr, binder_a, binder_b = self._compile_equality_p_body(type_symbol, tail_tokens, line)
        self._emit_block(
            [
                f"/-- Structural equality compiled from `{self.source_name}`:L{line}. -/",
                f"instance : BEq {type_name} where",
                f"  beq {binder_a} {binder_b} := {cond_expr}",
            ]
        )

    def _emit_algo_div(self, unit: ScopedUnit) -> None:
        div = unit.el
        line = el_line(div)
        header_paragraphs: list[Element] = []
        for child in div.children:
            if not isinstance(child, Element):
                continue
            if child.tag == "p" and not (child.classes and (child.classes & self.ignored)):
                header_paragraphs.append(child)
            elif child.tag in ("ol", "ul", "dl"):
                break
        dfns: list[Element] = []
        for header_p in header_paragraphs:
            dfns.extend(_dfn_list(header_p, self.ignored))

        ol_els = direct_children(div, "ol", self.ignored)
        if not dfns:
            fragment = (div.get("id") or sanitize_ident(el_attr(div, "data-algorithm") or f"algo-{line}")).strip()
            symbol = self.registry.local_symbols.get(fragment)
            if symbol is None or symbol.manual is not None:
                return
            eq_parsed = self._parse_type_equality_header(header_paragraphs[0]) if (header_paragraphs and symbol.id in self._equality_algo_divs) else None
            if eq_parsed is not None:
                eq_type_symbol, _, eq_tail = eq_parsed
                if ol_els:
                    self._emit_imperative_function(header_paragraphs[0], div, ol_els[0], symbol, container_el=div)
                else:
                    cond_expr, binder_a, binder_b = self._compile_equality_p_body(eq_type_symbol, eq_tail, line)
                    self._emit_block(
                        [
                            f"/-- Compiled from `{self.source_name}`:L{line} (`#{symbol.id}`). -/",
                            f"def {symbol.local_name} ({binder_a} : {eq_type_symbol.local_name}) ({binder_b} : {eq_type_symbol.local_name}) : Bool :=",
                            f"  {cond_expr}",
                        ]
                    )
                self._emit_block(
                    [
                        f"/-- Structural equality compiled from `{self.source_name}`:L{line}. -/",
                        f"instance : BEq {eq_type_symbol.local_name} where",
                        f"  beq := {symbol.local_name}",
                    ]
                )
                return
            if ol_els:
                self._emit_imperative_function(header_paragraphs[0] if header_paragraphs else div, div, ol_els[0], symbol, container_el=div)
            elif header_paragraphs:
                p_tokens = tokenize_inline(header_paragraphs[0], self.ignored)
                p_text = " ".join(token.val.lower() for token in p_tokens if token.kind == "text")
                if "steps are to" in p_text:
                    action_tokens = ExprCompiler._tokens_after_regex(p_tokens, r"\bsteps\s+are\s+to\b")
                    self._emit_imperative_function(header_paragraphs[0], div, None, symbol, container_el=div, inline_tokens=action_tokens)
                else:
                    self._emit_block(compile_declarative_definition(header_paragraphs[0], div, symbol, [], self.registry, self.ignored, self.source_name))
            else:
                raise CompileError(f"Anonymous `<div algorithm>` '{symbol.local_name}' has no `<ol>` or `<p>` body.", source=self.source_name, line=line)
            return

        for dfn in dfns:
            fragment = (dfn.get("id") or "").strip()
            symbol = self.registry.local_symbols.get(fragment)
            if symbol is None or symbol.manual is not None:
                continue
            if ol_els:
                self._emit_imperative_function(header_paragraphs[0] if header_paragraphs else div, dfn, ol_els[0], symbol, container_el=div)
            elif header_paragraphs:
                self._emit_block(compile_declarative_definition(header_paragraphs[0], dfn, symbol, [], self.registry, self.ignored, self.source_name))

    def _emit_imperative_function(
        self,
        header_p: Element,
        dfn_el: Element,
        ol_el: Element | None,
        symbol: Symbol,
        *,
        container_el: Element | None = None,
        inline_tokens: list[Any] | None = None,
    ) -> None:
        line = el_line(dfn_el) or el_line(header_p)
        attr_el = container_el or header_p
        params_str = el_attr(dfn_el, "data-lean-params") or el_attr(attr_el, "data-lean-params")
        state_type_hint = (
            el_attr(dfn_el, "data-lean-state-type")
            or el_attr(attr_el, "data-lean-state-type")
            or self._inferred_state_types.get(symbol.id)
        )
        context_params = list(symbol.context_params)
        context_names_base = {param.name for param in context_params}
        if params_str:
            val_params = [param for param in parse_lean_params(params_str) if param.name not in context_names_base]
        elif symbol.params:
            val_params = [param for param in symbol.params if param.name not in context_names_base and not is_proof_param(param)]
        else:
            val_params = _infer_params_from_tokens(
                tokenize_inline(header_p, self.ignored),
                self.registry,
                line,
                state_type=state_type_hint,
                header_el=header_p,
                ignored_classes=self.ignored,
            )
        params = context_params + val_params

        effect = el_attr(dfn_el, "data-lean-effect") or el_attr(attr_el, "data-lean-effect") or symbol.effect or "pure"
        explicit_params_for_ret = [
            param for param in params if not param.implicit and not param.instance and param.name not in context_names_base
        ]
        default_ret_type = (
            "Bool"
            if symbol.kind == "predicate"
            else (explicit_params_for_ret[0].type if effect == "mut-self" and explicit_params_for_ret else "Unit")
        )
        return_type = el_attr(dfn_el, "data-lean-ret") or el_attr(attr_el, "data-lean-ret") or symbol.return_type or default_ret_type
        err_type = symbol.error_type
        is_parse_like = symbol.kind == "state-machine" or effect in ("parse", "state-machine")

        parser = ImperativeParser(
            self.registry,
            self.ignored,
            self.source_name,
            active_error_type=err_type,
            active_state_type=state_type_hint,
            infer_error_enum=(err_type is None and is_parse_like),
        )
        if ol_el is not None:
            stmts = parser.parse_ol(ol_el)
        elif inline_tokens is not None:
            stmts = parser._parse_flat_tokens(inline_tokens, line)
        else:
            stmts = []

        # Fallback error-type inference when not already resolved in Pass 1b1 (e.g. inline-action algorithms).
        if err_type is None:
            if effect == "except":
                thrown_type = self._find_thrown_type(stmts, line)
                if thrown_type:
                    err_type = thrown_type
            elif is_parse_like:
                direct_errs, callees = self._collect_error_and_callees(stmts, line)
                candidates = direct_errs or {callee.error_type for callee in callees if callee.error_type is not None}
                if len(candidates) > 1:
                    raise CompileError(
                        f"Algorithm '{symbol.local_name}' references multiple distinct error enum types: {sorted(candidates)}.",
                        source=self.source_name,
                        line=line,
                    )
                if len(candidates) == 1:
                    err_type = next(iter(candidates))

        symbol.params = params
        symbol.return_type = return_type
        symbol.effect = effect
        symbol.error_type = err_type

        # State-machine dispatch
        if symbol.kind == "state-machine" or effect == "state-machine":
            if not err_type:
                raise CompileError(
                    f"State-machine '{symbol.local_name}' could not infer an error enum type from its body or callees.",
                    source=self.source_name,
                    line=line,
                )
            inject_spec = el_attr(dfn_el, "data-lean-injectable") or el_attr(attr_el, "data-lean-injectable")
            self._emit_block(
                compile_state_machine_algorithm(
                    attr_el,
                    symbol,
                    params,
                    stmts,
                    self.registry,
                    self.ignored,
                    self.source_name,
                    error_type=err_type,
                    inject_spec=inject_spec,
                )
            )
            return

        # Strip leading `Assert:` steps on regular algorithms into proof parameters `(h_assert_i : P)`
        leading_assert_stmts = []
        body_stmts = []
        in_leading_asserts = True
        for stmt_item in stmts:
            if in_leading_asserts and stmt_item.kind == "assert":
                leading_assert_stmts.append(stmt_item)
            else:
                in_leading_asserts = False
                body_stmts.append(stmt_item)
        stmts = body_stmts
        leading_assert_infos: list[AssertInfo] = []
        if leading_assert_stmts:
            arm_env: dict[str, str] = {}
            for param in params:
                if not param.implicit and not param.instance and not is_proof_param(param):
                    arm_env[param.name] = param.name
                    arm_env[f"_ty_{param.name}"] = param.type
            assert_expr_compiler = ExprCompiler(self.registry, self.source_name)
            existing_proof_norm = {param.type.replace(" ", ""): param.name for param in params if is_proof_param(param)}
            assert_params: list[ParamSpec] = []
            assert_pnames: list[str] = []
            used_pnames = {param.name for param in params}
            for idx_a, stmt_a in enumerate(leading_assert_stmts):
                info = compile_assert_prop(stmt_a.data["toks"], arm_env, assert_expr_compiler, self.registry, stmt_a.line, self.source_name)
                leading_assert_infos.append(info)
                normalized_param = info.prop.replace(" ", "")
                if normalized_param not in existing_proof_norm:
                    pred_name = "precondition" if len(leading_assert_stmts) == 1 else f"precondition{idx_a + 1}"
                    if pred_name in used_pnames:
                        pred_name = f"precondition{idx_a + 1}"
                    used_pnames.add(pred_name)
                    assert_params.append(ParamSpec(name=pred_name, type=info.prop))
                    existing_proof_norm[normalized_param] = pred_name
                    assert_pnames.append(pred_name)
                else:
                    assert_pnames.append(existing_proof_norm[normalized_param])
            params = list(params) + assert_params
            symbol.params = params

        # Check whether this function calls an invariant-carrying state machine (`<sm>With`)
        called_invariant_state_machine, sm_passed_vars = self._find_called_invariant_state_machine(stmts, line)
        invariant_caller_mode = called_invariant_state_machine is not None
        invariant_extra_env: dict[str, str] = {}
        if called_invariant_state_machine is not None:
            umeta = called_invariant_state_machine.unit_meta or {}
            bundle_name = str(umeta["inv_bundle_name"])
            bundle_outer_ro: list[ParamSpec] = list(umeta.get("inv_bundle_outer_ro") or [])
            inj_pname_sm = umeta.get("inv_inj_pname")
            def_inj_expr = umeta.get("inv_default_inj_expr")
            base_args: list[str] = []
            for base_param in bundle_outer_ro:
                if inj_pname_sm and base_param.name == inj_pname_sm and def_inj_expr:
                    base_args.append(str(def_inj_expr))
                else:
                    base_args.append(base_param.name)
            wrapper_type = f"{bundle_name} {' '.join(base_args)}" if base_args else bundle_name
            wrapper_param = ParamSpec(name="invariants", type=wrapper_type)
            invariant_extra_env["_inv_w_var"] = "invariants"

            context_names_set = {param.name for param in symbol.context_params}
            explicit_context_params = [param for param in params if param.name in context_names_set]
            value_param_list = [param for param in params if param.name not in context_names_set]
            invariant_struct_name = umeta.get("inv_struct_name")
            invariant_struct_fn = umeta.get("inv_struct_fn")
            hinv_params: list[ParamSpec] = []
            if invariant_struct_name and invariant_struct_fn:
                for param in value_param_list:
                    if not param.implicit and not param.instance and not is_proof_param(param):
                        if param.type.split(".")[-1] == invariant_struct_name and param.name in sm_passed_vars:
                            head_name = f"{param.name}Valid"
                            hinv_params.append(ParamSpec(name=head_name, type=f"{invariant_struct_fn} {param.name}"))
                            invariant_extra_env[f"_inv_hyp_{param.name}"] = head_name
            params = explicit_context_params + [wrapper_param] + value_param_list + hinv_params
            symbol.params = params

        # Optional `lean-injectable="#target-id:paramName:ParamType[:wrapperName]"`
        inject_raw = el_attr(dfn_el, "data-lean-injectable") or el_attr(attr_el, "data-lean-injectable")
        inject_overrides: dict[str, str] = {}
        wrapper_name: str | None = None
        inject_param: ParamSpec | None = None
        inject_target_symbol: Symbol | None = None
        if inject_raw:
            parts = inject_raw.split(":", 3)
            if len(parts) < 3:
                raise CompileError(f"Invalid lean-injectable {inject_raw!r}; expected '#id:param:Type[:wrapper]'.", source=self.source_name, line=line)
            target_id = parts[0].lstrip("#").strip()
            pname = sanitize_ident(parts[1].strip())
            param_type = parts[2].strip()
            wrapper_name = parts[3].strip() if len(parts) == 4 and parts[3].strip() else f"{symbol.local_name}With"
            inject_target_symbol = self.registry.resolve_href("#" + target_id) or self.registry.local_symbols.get(target_id)
            if inject_target_symbol is None:
                raise CompileError(f"lean-injectable target '#{target_id}' not found.", source=self.source_name, line=line)
            inject_overrides[inject_target_symbol.id] = pname
            inject_param = ParamSpec(name=pname, type=param_type)

        # Associated handler state struct (`lean-state-type` on a regular algorithm, or explicit struct param)
        state_struct_var: str | None = None
        state_struct_type: str | None = None
        if state_type_hint:
            existing_state_param = next(
                (
                    param
                    for param in params
                    if not (param.implicit or param.instance)
                    and not is_proof_param(param)
                    and param.type.split(".")[-1] == state_type_hint.split(".")[-1]
                ),
                None,
            )
            if existing_state_param is not None:
                state_struct_var = existing_state_param.name
                state_struct_type = state_type_hint
            else:
                context_n = len(symbol.context_params)
                impl_n = 0
                while impl_n < len(params) and (params[impl_n].implicit or params[impl_n].instance):
                    impl_n += 1
                ins_at = max(context_n, impl_n)
                params = params[:ins_at] + [ParamSpec(name="state", type=state_type_hint)] + params[ins_at:]
                symbol.params = params
                state_struct_var = "state"
                state_struct_type = state_type_hint
        else:
            for param in params:
                if not (param.implicit or param.instance) and not is_proof_param(param) and param.type:
                    struct_symbol_param = self.registry.find_by_type_name(param.type)
                    if struct_symbol_param is not None and struct_symbol_param.kind == "struct" and struct_symbol_param.fields:
                        state_struct_var = param.name
                        state_struct_type = struct_symbol_param.local_name
                        break

        mut_pos_var = None
        mut_self_var = None
        mut_self_type = None
        exp_params = [param for param in params if not (param.implicit or param.instance) and not is_proof_param(param)]
        context_names = {param.name for param in symbol.context_params} | ({"invariants"} if invariant_caller_mode else set())
        non_ctx_params = [param for param in exp_params if param.name not in context_names]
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
                f"/-- Compiled from `{self.source_name}`:L{line} (`#{symbol.id}`).\n{doc_note} -/"
                if doc_note
                else f"/-- Compiled from `{self.source_name}`:L{line} (`#{symbol.id}`). -/"
            )
            expr_compiler = ExprCompiler(self.registry, self.source_name, inject_overrides=overrides)
            proof_params = [param for param in fn_params if is_proof_param(param)]
            imp_compiler = ImperativeCompiler(
                self.registry,
                expr_compiler,
                self.source_name,
                effect=effect,
                ret_type=return_type,
                error_type=err_type,
                mut_pos_var=mut_pos_var,
                mut_self_var=mut_self_var,
                mut_self_type=mut_self_type,
                non_ctx_params=non_ctx_params,
                proof_params=proof_params,
                state_struct_var=state_struct_var,
                state_struct_type=state_struct_type,
            )
            init_env: dict[str, str] = dict(invariant_extra_env)
            if state_struct_var and state_struct_type:
                init_env["_state_struct_var"] = state_struct_var
                init_env["_state_struct_type"] = state_struct_type
            init_types: dict[str, str] = {}
            init_text_typeclass_env(init_env, fn_params, return_type)
            for param in fn_params:
                if not param.implicit and not param.instance and not is_proof_param(param):
                    init_env[param.name] = param.name
                    init_types[param.name] = param.type
            for idx_a, ainfo in enumerate(leading_assert_infos):
                hyp_name = assert_pnames[idx_a] if idx_a < len(assert_pnames) else ("precondition" if len(leading_assert_infos) == 1 else f"precondition{idx_a + 1}")
                init_env[f"_proof_ty_{idx_a + 1}"] = ainfo.prop
                if ainfo.kind == "nonempty":
                    init_env[f"_nonempty_hyp_{ainfo.meta['expr']}"] = f"(by simpa using {hyp_name})"
                elif ainfo.kind == "refined":
                    init_env[f"_refined_hyp_{ainfo.meta['expr']}"] = hyp_name
                    init_env[f"_refined_ty_{ainfo.meta['expr']}"] = ainfo.meta["ref_sym"].refined_type or ""
            binders = " ".join(param.to_lean_binder() for param in fn_params)
            if effect == "parse":
                if not err_type:
                    raise CompileError(
                        f"`lean-effect=parse` on '{fn_name}' could not infer an error enum type from its body or callees.",
                        source=self.source_name,
                        line=line,
                    )
                err_s = f"({err_type})" if " " in err_type else err_type
                ret_s = f"({return_type})" if " " in return_type else return_type
                full_ret = f"Bikeshed2Lean.ParseOutcome {err_s} {ret_s}"
                input_param = next(
                    (
                        param.name
                        for param in fn_params
                        if not param.implicit
                        and not param.instance
                        and not is_proof_param(param)
                        and (param.type == "String" or self.registry.find_refined_type(param.type) is not None)
                    ),
                    "input",
                )
                body_lines = imp_compiler.compile_body(stmts, init_env, init_types)
                body_joined = "\n".join(body_lines)
                eff_parse_binders = self._format_effective_binders(fn_params, body_joined, extra_used={input_param})
                out = [
                    doc_comment,
                    f"def {fn_name} {eff_parse_binders} : {full_ret} :=",
                    f"  Bikeshed2Lean.runParseM (do",
                ]
                out.extend("    " + lean_line for lean_line in body_lines)
                out.append(f"  ) {input_param}.toList")
                return out

            if effect == "mut-pos":
                lowered = try_lower_collect_while(
                    fn_name,
                    fn_params,
                    return_type,
                    stmts,
                    symbol,
                    self.registry,
                    self.source_name,
                    line,
                )
                if lowered is not None:
                    return lowered

            full_ret = imp_compiler._full_return_type()
            if fn_name in (symbol.local_name, f"{symbol.local_name}With") and full_ret:
                if imp_compiler.mut_self_returns_pair:
                    symbol.return_type = full_ret
                symbol.type = format_function_type(fn_params, full_ret)
            body_lines = imp_compiler.compile_body(stmts, init_env, init_types)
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
            if effect == "mut-self" and mut_self_var and leading_assert_infos:
                for idx_a, ainfo in enumerate(leading_assert_infos):
                    if ainfo.kind == "struct_sum_pred" and ainfo.meta.get("expr") == mut_self_var:
                        assert_pred_symbol: Symbol = ainfo.meta["pred_sym"]
                        assert_pred_fn = self.registry.ref_for_lean(assert_pred_symbol)
                        expected_bool_str = "true" if ainfo.meta.get("positive") else "false"
                        pred_short = assert_pred_fn.split(".")[-1]
                        self_param = next((param for param in fn_params if param.name == mut_self_var), None)
                        self_struct = self.registry.find_by_type_name(self_param.type) if self_param is not None else None
                        sum_field: str | None = None
                        sum_symbol: Symbol | None = None
                        if self_struct is not None and self_struct.fields:
                            for fspec in self_struct.fields:
                                cand_sum = self.registry.find_sum_type(fspec.type)
                                if cand_sum is not None and cand_sum.ctors and len(cand_sum.ctors) == 2:
                                    sum_field = fspec.name
                                    sum_symbol = cand_sum
                                    break
                        if sum_field and sum_symbol is not None and sum_symbol.ctors:
                            lem_name = f"{fn_name}_preserves_{pred_short}"
                            lem_binders = " ".join(param.to_lean_binder() for param in fn_params)
                            lem_args = " ".join(param.name for param in fn_params if not param.implicit and not param.instance)
                            h_pre_src = assert_pnames[idx_a] if idx_a < len(assert_pnames) else ("precondition" if len(leading_assert_infos) == 1 else f"precondition{idx_a + 1}")
                            out.append("")
                            out.append(f"theorem {lem_name} {lem_binders} :")
                            out.append(f"    {assert_pred_fn} ({fn_name} {lem_args}) = {expected_bool_str} := by")
                            out.append(f"  have := {h_pre_src}")
                            out.append(f"  unfold {fn_name}")
                            out.append(
                                f"  repeat (first | (focus (simp_all +zetaDelta [Id.run, pure, Pure.pure]; done)) | (focus (simp_all +zetaDelta [Id.run, pure, Pure.pure, {assert_pred_fn}]; done)) | (focus split))"
                            )
                            symbol.unit_meta = dict(symbol.unit_meta or {})
                            symbol.unit_meta["preserves_lemma"] = (lem_name, assert_pred_fn, expected_bool_str)
                        break
            return out

        if invariant_caller_mode:
            target_fn_name = f"{symbol.local_name}With"
            self._emit_block(emit_one(target_fn_name, params, {}))
        elif inject_param is not None and wrapper_name is not None and inject_target_symbol is not None:
            # Emit parameterized `<name>With` plus default `<name>` delegating to `<name>With <target>`
            target_ref = self.registry.ref_for_lean(inject_target_symbol)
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
            binders = " ".join(param.to_lean_binder() for param in params)
            forward_call = " ".join(param.name for param in params if not (param.implicit or param.instance))
            temp_imp_compiler = ImperativeCompiler(
                self.registry,
                ExprCompiler(self.registry, self.source_name),
                self.source_name,
                effect=effect,
                ret_type=return_type,
                error_type=err_type,
                mut_pos_var=mut_pos_var,
                mut_self_var=mut_self_var,
                mut_self_type=mut_self_type,
            )
            err_s = f"({err_type})" if err_type and " " in err_type else err_type
            ret_s = f"({return_type})" if " " in return_type else return_type
            full_ret = f"Bikeshed2Lean.ParseOutcome {err_s} {ret_s}" if effect == "parse" else temp_imp_compiler._full_return_type()
            self._emit_block(
                [
                    f"/-- Compiled from `{self.source_name}`:L{line} (`#{symbol.id}`), using the default `{target_ref}` implementation. -/",
                    f"def {symbol.local_name}" + (f" {binders}" if binders else "") + f" : {full_ret} :=",
                    f"  {wrapper_name} {target_ref}" + (f" {forward_call}" if forward_call else ""),
                ]
            )
        else:
            self._emit_block(emit_one(symbol.local_name, params, {}))

    @staticmethod
    def _param_is_read_in_body(name: str, body: str) -> bool:
        """Return True if `name` is referenced before being shadowed by a `let` binding in its branch."""
        pat = re.compile(rf"(?<!\.)\b{re.escape(name)}\b")
        let_re = re.compile(r"^let\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::[^:=←]*)?(?::=|←)(.*)$")
        shadow_indent: int | None = None
        for lean_line in body.splitlines():
            stripped = lean_line.lstrip()
            if not stripped or stripped.startswith("--"):
                continue
            indent = len(lean_line) - len(stripped)
            if shadow_indent is not None:
                if indent < shadow_indent or (
                    indent == shadow_indent and (stripped.startswith("else") or stripped.startswith("|"))
                ):
                    shadow_indent = None
                else:
                    continue
            let_match = let_re.match(stripped)
            if let_match and let_match.group(1) == name:
                if pat.search(let_match.group(2)):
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
        for idx, param in enumerate(fn_params):
            if param.implicit or param.instance or param.name.startswith("_"):
                parts.append(param.to_lean_binder())
                continue
            used_in_body = SpecCompiler._param_is_read_in_body(param.name, body_joined) or (param.name in used_extra)
            used_in_later_type = any(
                re.search(rf"\b{re.escape(param.name)}\b", later_param.type) for later_param in fn_params[idx + 1 :] if later_param.type
            )
            if used_in_body or used_in_later_type:
                parts.append(param.to_lean_binder())
            else:
                parts.append(f"(_{param.name} : {param.type}" + (f" := {param.default}" if param.default is not None else "") + ")")
        return " ".join(parts)

    def _find_called_invariant_state_machine(self, stmts: list[Any], line: int) -> tuple[Symbol | None, set[str]]:
        """If `stmts` calls a state machine with `has_inv_witness`, return `(sm_sym, passed_var_names)`."""
        found_state_machine: Symbol | None = None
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

        def scan_tokens(tokens: list[Any]) -> None:
            nonlocal found_state_machine
            sm_here: Symbol | None = None
            for token in tokens:
                if getattr(token, "kind", None) == "ref":
                    resolved_symbol = self.registry.resolve_token(token, line, required=False)
                    if resolved_symbol is not None and (resolved_symbol.kind == "state-machine" or resolved_symbol.effect == "state-machine") and (resolved_symbol.unit_meta or {}).get("has_inv_witness"):
                        sm_here = resolved_symbol
                        break
            if sm_here is not None:
                found_state_machine = sm_here
                for token_idx, token in enumerate(tokens):
                    slot_hit = _resolve_this_slot(tokens[token_idx:], self.registry, line)
                    if slot_hit is not None:
                        passed_vars.add(resolve_alias(slot_hit[0]))
                    if getattr(token, "kind", None) == "var":
                        passed_vars.add(resolve_alias(sanitize_ident(token.val)))

        def walk(stmts: list[Any]) -> None:
            for stmt in stmts:
                if stmt.kind == "call_stmt":
                    state_machine_symbol = stmt.data.get("sym")
                    if state_machine_symbol is not None and (state_machine_symbol.kind == "state-machine" or state_machine_symbol.effect == "state-machine") and (state_machine_symbol.unit_meta or {}).get("has_inv_witness"):
                        scan_tokens(stmt.data.get("toks", []))
                elif stmt.kind == "let":
                    expr_tokens = stmt.data.get("expr", [])
                    lvars = stmt.data.get("vars", [])
                    if len(lvars) == 1:
                        slot_hit = _resolve_this_slot(expr_tokens, self.registry, line)
                        if slot_hit is not None and not slot_hit[1]:
                            var_aliases[sanitize_ident(lvars[0])] = resolve_alias(slot_hit[0])
                        elif len(expr_tokens) == 1 and getattr(expr_tokens[0], "kind", None) == "var":
                            var_aliases[sanitize_ident(lvars[0])] = resolve_alias(sanitize_ident(expr_tokens[0].val))
                    scan_tokens(expr_tokens)
                elif stmt.kind == "if":
                    walk(stmt.data["then"])
                    walk(stmt.data["else"])
                elif stmt.kind in ("while", "foreach", "foreach_map"):
                    walk(stmt.data["body"])

        walk(stmts)
        return found_state_machine, passed_vars

    def _find_thrown_type(self, stmts: list[Any], line: int) -> str | None:
        for stmt in stmts:
            if stmt.kind == "throw":
                for token in stmt.data.get("toks", []):
                    if getattr(token, "kind", None) == "ref":
                        resolved_symbol = self.registry.resolve_token(token, line, required=False)
                        if resolved_symbol is not None and resolved_symbol.kind == "type":
                            return self.registry.ref_for_lean(resolved_symbol)
            elif stmt.kind == "if":
                found = self._find_thrown_type(stmt.data["then"], line) or self._find_thrown_type(stmt.data["else"], line)
                if found:
                    return found
            elif stmt.kind in ("while", "foreach", "foreach_map"):
                found = self._find_thrown_type(stmt.data["body"], line)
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
                existing_manifest = manifest_out.read_text(encoding="utf-8")
                if existing_manifest != manifest_text:
                    diff = difflib.unified_diff(
                        existing_manifest.splitlines(keepends=True),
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
