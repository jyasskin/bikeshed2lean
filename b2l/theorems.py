"""Spec-agnostic unified FOL `PropCompiler` for `.theorem` blocks (Challenge.lean / comparator.json) and `P20` Design B' invariants."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
import re
import textwrap
from typing import Any

from bikeshed import lean as bs_lean
from bikeshed.h.tree import Element

from .dom import (
    CompileError,
    Tok,
    clean_whitespace,
    collect_opted_in_theorems,
    el_attr,
    el_has_attr,
    el_has_lean_attr,
    el_line,
    el_text,
    is_ignored,
    sanitize_ident,
    tokenize_inline,
    tokens_to_str,
)
from .expr import ExprCompiler
from .symbols import (
    ParamSpec,
    Symbol,
    SymbolRegistry,
    explicit_params,
    extract_text_typeclasses,
    is_proof_param,
    list_elem_type,
    seq_like_elem_type,
)

DEFAULT_PERMITTED_AXIOMS: tuple[str, ...] = ("propext", "Quot.sound", "Classical.choice")


@dataclass
class CompiledTheorem:
    """One compiled theorem challenge obligation."""

    name: str
    lean_name: str
    signature: str
    line: int
    source_kind: str  # "prose", "signature", or "auto"
    anchor_id: str
    prose: str


@dataclass
class _WitnessRecord:
    theorem_name: str
    arg_type: str
    prop_template: str


def _strip_namespace_prefix(name: str, namespace: str | None) -> str:
    s = name.strip()
    if namespace and s.startswith(namespace + "."):
        return s[len(namespace) + 1 :]
    return s


def _strip_outer_parens(expr: str) -> str:
    """Strip balanced outer parentheses from a Lean expression."""
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        balanced = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    balanced = False
                    break
        if not balanced:
            break
        s = s[1:-1].strip()
    return s


def _normalize_whitespace_outside_literals(signature: str) -> str:
    """Collapse newlines/runs of whitespace outside string/char literals into single spaces."""
    out: list[str] = []
    i = 0
    n = len(signature)
    in_space = False
    while i < n:
        ch = signature[i]
        if ch == '"':
            if in_space and out:
                out.append(" ")
            in_space = False
            out.append(ch)
            i += 1
            while i < n:
                out.append(signature[i])
                if signature[i] == "\\" and i + 1 < n:
                    i += 1
                    out.append(signature[i])
                    i += 1
                    continue
                if signature[i] == '"':
                    i += 1
                    break
                i += 1
            continue
        if ch == "'" and (i == 0 or not (signature[i - 1].isalnum() or signature[i - 1] in ("_", "'"))):
            j = i + 1
            if j < n and signature[j] == "\\":
                j += 2
                while j < n and signature[j] != "'" and not signature[j].isspace():
                    j += 1
            elif j < n and signature[j] != "'":
                j += 1
            if j < n and signature[j] == "'":
                if in_space and out:
                    out.append(" ")
                in_space = False
                out.append(signature[i : j + 1])
                i = j + 1
                continue
        if ch.isspace():
            in_space = True
            i += 1
            continue
        if in_space and out:
            out.append(" ")
        in_space = False
        out.append(ch)
        i += 1
    return "".join(out).strip()


def _has_leading_binders_and_colon(signature: str) -> bool:
    """Return True if `sig` begins with one or more balanced binder groups followed by `:`."""
    n = len(signature)
    i = 0
    groups = 0
    close_for = {"(": ")", "[": "]", "{": "}"}
    while i < n:
        while i < n and signature[i].isspace():
            i += 1
        if i >= n:
            return False
        if signature[i] == ":":
            return groups > 0
        if signature[i] not in close_for:
            return False
        open_ch = signature[i]
        close_ch = close_for[open_ch]
        depth = 0
        j = i
        while j < n:
            ch = signature[j]
            if ch == '"':
                j += 1
                while j < n:
                    if signature[j] == "\\" and j + 1 < n:
                        j += 2
                        continue
                    if signature[j] == '"':
                        j += 1
                        break
                    j += 1
                continue
            if ch == open_ch:
                depth += 1
            elif ch == close_ch:
                depth -= 1
                if depth == 0:
                    j += 1
                    break
            j += 1
        if depth != 0:
            return False
        groups += 1
        i = j
    return False


def normalize_theorem_signature(raw_signature: str, *, source_name: str, line: int) -> str:
    """Validate and normalize an explicit `lean-signature` into `<binders> : <prop>` or `: <prop>`."""
    err = bs_lean.validateLeanSignature(raw_signature)
    if err is not None:
        raise CompileError(err, source=source_name, line=line)
    signature = _normalize_whitespace_outside_literals(raw_signature)
    if signature.startswith(":"):
        return signature
    if _has_leading_binders_and_colon(signature):
        return signature
    return f": {signature}"


def _specialize_text_params(symbol: Symbol) -> tuple[list[ParamSpec], str]:
    """Instantiate `[StringLike S C]` -> `(String, Char)` and `[CharLike C]` -> `Char` on `sym`."""
    sl_map, char_like_set = extract_text_typeclasses(symbol.params)
    subst: dict[str, str] = {}
    for s_var, char_var in sl_map.items():
        subst[s_var] = "String"
        subst[char_var] = "Char"
    for char_var in char_like_set:
        subst.setdefault(char_var, "Char")

    def apply_subst(lean_type: str) -> str:
        out = lean_type
        for k, v in subst.items():
            out = re.sub(rf"\b{re.escape(k)}\b", v, out)
        return out

    spec_params: list[ParamSpec] = []
    for param in explicit_params(symbol.params):
        spec_params.append(
            ParamSpec(
                name=param.name,
                type=apply_subst(param.type),
                default=param.default,
                optional=param.optional,
            )
        )
    return spec_params, apply_subst(symbol.return_type)


def _pred_carrier_type(pred_symbol: Symbol) -> str:
    """Infer the unrefined carrier Lean type of a predicate or set symbol."""
    if pred_symbol.refined_base:
        return pred_symbol.refined_base
    specialized_params, _ = _specialize_text_params(pred_symbol)
    for param in specialized_params:
        if not is_proof_param(param) and param.type:
            return param.type
    if pred_symbol.value_type and not pred_symbol.refined_type:
        return pred_symbol.value_type
    return "String"


def _is_refined_type_of(lean_type: str, pred_symbol: Symbol, registry: SymbolRegistry) -> bool:
    """Return True if Lean type `ty` is the refinement struct generated for `pred_sym`."""
    if not pred_symbol.refined_type:
        return False
    candidate = registry.find_refined_type(lean_type)
    return candidate is not None and candidate.lean_name == pred_symbol.lean_name


def _normalize_prop_template(prop: str, var_name: str) -> str:
    """Normalize a single-variable proposition for structural witness lookup."""
    s = re.sub(rf"\b{re.escape(var_name)}\b", "_ARG_", prop)
    return re.sub(r"\s+", " ", s).strip()


def _clean_binder_name(name: str) -> str:
    cleaned = name.lstrip("_")
    return cleaned or "precondition"


def _binders_without_defaults(params: Sequence[ParamSpec]) -> tuple[list[str], list[str]]:
    """Render explicit binders without defaults, stripping leading `_` and updating dependent type refs."""
    renames: dict[str, str] = {}
    binders: list[str] = []
    arg_names: list[str] = []
    for param in params:
        if param.implicit or param.instance:
            continue
        name = _clean_binder_name(param.name)
        lean_type = param.type
        for old_name, new_name in renames.items():
            lean_type = re.sub(rf"\b{re.escape(old_name)}\b", new_name, lean_type)
        if name != param.name:
            renames[param.name] = name
        binders.append(f"({name} : {lean_type})")
        arg_names.append(name)
    return binders, arg_names


def _split_sentences(tokens: list[Tok]) -> list[list[Tok]]:
    """Split flattened inline tokens into sentences at top-level (depth 0) periods."""
    sentences: list[list[Tok]] = []
    cur: list[Tok] = []
    paren_depth = 0
    for token in tokens:
        if token.kind != "text":
            cur.append(token)
            continue
        text = token.val
        start = 0
        i = 0
        n = len(text)
        while i < n:
            ch = text[i]
            if ch == "(":
                paren_depth += 1
            elif ch == ")":
                paren_depth = max(0, paren_depth - 1)
            elif ch == "." and paren_depth == 0:
                next_ok = (i + 1 == n) or text[i + 1].isspace() or text[i + 1] in (")", "]", '"', "'")
                prev_ok = i == 0 or not text[i - 1].isdigit() or (i + 1 == n) or not text[i + 1].isdigit()
                if next_ok and prev_ok:
                    segment = text[start:i].strip()
                    if segment:
                        cur.append(Tok("text", segment))
                    if cur:
                        sentences.append(cur)
                        cur = []
                    start = i + 1
            i += 1
        tail = text[start:].strip()
        if tail:
            cur.append(Tok("text", tail))
    if cur:
        sentences.append(cur)
    return sentences


def _strip_outer_punctuation(tokens: list[Tok]) -> list[Tok]:
    out = [Tok(t.kind, t.val, dict(t.meta)) for t in tokens]
    while out and out[0].kind == "text":
        cleaned = out[0].val.lstrip(" ,;:.")
        if cleaned:
            out[0] = Tok("text", cleaned)
            break
        out.pop(0)
    while out and out[-1].kind == "text":
        cleaned = out[-1].val.rstrip(" ,;:.")
        if cleaned:
            out[-1] = Tok("text", cleaned)
            break
        out.pop()
    return out


def _split_top_level_regex(tokens: list[Tok], pat: re.Pattern[str], *, maxsplit: int = 0) -> list[list[Tok]]:
    """Split `tokens` at depth-0 matches of `pat` in `text` tokens."""
    parts: list[list[Tok]] = []
    cur: list[Tok] = []
    depth = 0
    splits_done = 0
    for token in tokens:
        if token.kind != "text":
            cur.append(token)
            continue
        text = token.val
        pos = 0
        i = 0
        n = len(text)
        while i < n:
            ch = text[i]
            if ch in ("(", "«"):
                depth += 1
                i += 1
                continue
            if ch in (")", "»"):
                depth = max(0, depth - 1)
                i += 1
                continue
            if depth == 0 and (maxsplit == 0 or splits_done < maxsplit):
                m = pat.match(text, i)
                if m:
                    pre = text[pos:i].strip()
                    if pre:
                        cur.append(Tok("text", pre))
                    parts.append(cur)
                    cur = []
                    splits_done += 1
                    i = m.end()
                    pos = i
                    continue
            i += 1
        tail = text[pos:].strip()
        if tail:
            cur.append(Tok("text", tail))
    if cur or parts:
        parts.append(cur)
    return parts


def _parse_tree_type_name(grammar_sym: Symbol, registry: SymbolRegistry) -> str:
    """Derive `<Base>ParseTree` from a grammar `<dfn>` (e.g. `ValidWidgetString` -> `ValidWidgetParseTree`)."""
    raw = registry.ref_for_lean(grammar_sym)
    if registry.namespace and raw.startswith(f"{registry.namespace}."):
        raw = raw[len(registry.namespace) + 1 :]
    parts = raw.rsplit(".", 1)
    prefix = (parts[0] + ".") if len(parts) == 2 else ""
    leaf = parts[-1]
    if leaf.endswith("String") and len(leaf) > len("String"):
        return f"{prefix}{leaf[:-len('String')]}ParseTree"
    return f"{prefix}{leaf}ParseTree"


def _project_invariant_hyp(
    registry: SymbolRegistry,
    have_inv_name: str,
    want_inv_name: str,
    hyp_expr: str,
) -> str | None:
    """Walk `inv_clause_deps` to project a superset invariant hypothesis via `.1` / `.2` (`P19`)."""
    have_leaf = have_inv_name.split(".")[-1]
    want_leaf = want_inv_name.split(".")[-1]
    if have_leaf == want_leaf:
        return hyp_expr
    sym = registry.find_by_type_name(have_inv_name) or registry.by_local_name.get(have_leaf)
    if sym is None:
        return None
    meta = sym.unit_meta or {}
    deps = meta.get("inv_clause_deps") or []
    total = int(meta.get("inv_clause_count") or 0)
    for clause_idx, dep_name in deps:
        # Lean right-associative conjunction `C0 ∧ (C1 ∧ C2)`: clause `i` is `.2^i.1` (or `.2^i` if last)
        proj = hyp_expr
        for _ in range(int(clause_idx)):
            proj = f"{proj}.2"
        if total == 0 or int(clause_idx) < total - 1:
            proj = f"{proj}.1"
        sub = _project_invariant_hyp(registry, dep_name, want_inv_name, proj)
        if sub is not None:
            return sub
    return None


@dataclass
class _BinderInfo:
    var_name: str
    lean_var: str
    lean_type: str
    pred_sym: Symbol | None = None
    grammar_sym: Symbol | None = None
    refined_sym: Symbol | None = None
    grammar_ctx_vars: tuple[str, ...] = ()


def _unqualify_same_spec_manual(text: str, registry: SymbolRegistry, namespace: str | None) -> str:
    """Inside `namespace <NS>`, render same-spec `lean-manual` symbols without the redundant `<NS>.` prefix."""
    if not namespace:
        return text
    prefix = f"{namespace}."
    manuals = sorted(
        {
            sym.manual
            for sym in registry.local_symbols.values()
            if sym.manual and sym.manual.startswith(prefix)
        },
        key=len,
        reverse=True,
    )
    out = text
    for manual_name in manuals:
        unqual = manual_name[len(prefix) :]
        out = re.sub(rf"\b{re.escape(manual_name)}\b", unqual, out)
    return out


class PropCompiler:
    """Unified first-order logic (`Prop`) compiler shared by `.theorem` blocks and `P20` Design B' invariants."""

    def __init__(
        self,
        registry: SymbolRegistry,
        source_name: str,
        *,
        witnesses: list[_WitnessRecord] | None = None,
    ) -> None:
        self.registry = registry
        self.source = source_name
        self.expr = ExprCompiler(registry, source_name)
        self.witnesses: list[_WitnessRecord] = witnesses if witnesses is not None else []
        self.used_invariants: list[str] = []

    def resolve_type_phrase(
        self,
        tokens: list[Tok],
        line: int,
    ) -> tuple[str, Symbol | None, Symbol | None, Symbol | None]:
        """Resolve a prose type phrase into `(lean_type, pred_sym, grammar_sym, refined_sym)`."""
        clean = _strip_outer_punctuation(tokens)
        if not clean:
            raise CompileError("Empty type annotation in proposition binder.", source=self.source, line=line)
        plain = " ".join(t.val.lower() for t in clean if t.kind == "text").strip()
        refs = [t for t in clean if t.kind == "ref"]

        # `null or a <T>` / `<T> or null` -> `Option <T>`
        if re.match(r"^(?:either\s+)?null\s+or\b", plain):
            rest = _split_top_level_regex(clean, re.compile(r"\bor\b", re.I), maxsplit=1)
            if len(rest) == 2:
                inner_ty, p_s, g_s, r_s = self.resolve_type_phrase(rest[1], line)
                return (f"Option ({inner_ty})" if " " in inner_ty else f"Option {inner_ty}"), p_s, g_s, r_s
        if re.search(r"\bor\s+null$", plain):
            rest = _split_top_level_regex(clean, re.compile(r"\bor\s+null$", re.I), maxsplit=1)
            if rest and rest[0]:
                inner_ty, p_s, g_s, r_s = self.resolve_type_phrase(rest[0], line)
                return (f"Option ({inner_ty})" if " " in inner_ty else f"Option {inner_ty}"), p_s, g_s, r_s

        # Strip trailing `relative to <var>...` for context-parameterized grammar types
        if re.search(r"\brelative\s+to\b", plain):
            rel_parts = _split_top_level_regex(clean, re.compile(r"\brelative\s+to\b", re.I), maxsplit=1)
            if len(rel_parts) == 2 and rel_parts[0]:
                return self.resolve_type_phrase(rel_parts[0], line)

        # `a <T1> or a <T2>` -> `Sum T1 T2`
        if re.search(r"\bor\b", plain):
            or_parts = _split_top_level_regex(clean, re.compile(r"\bor\b", re.I), maxsplit=1)
            if len(or_parts) == 2 and or_parts[0] and or_parts[1]:
                t1, _, _, _ = self.resolve_type_phrase(or_parts[0], line)
                t2, _, _, _ = self.resolve_type_phrase(or_parts[1], line)
                a1 = f"({t1})" if " " in t1 else t1
                a2 = f"({t2})" if " " in t2 else t2
                return f"Sum {a1} {a2}", None, None, None

        # `<container-type> of <T>s` (e.g. `a list of numbers`, `a bag of widgets`) -> `<Container> <T>`
        if re.match(r"^(?:a\s+)?list\s+of\b", plain):
            after_of = _split_top_level_regex(clean, re.compile(r"\bof\b", re.I), maxsplit=1)
            if len(after_of) == 2 and after_of[1]:
                elem_ty, _, _, _ = self.resolve_type_phrase(after_of[1], line)
                return (f"List ({elem_ty})" if " " in elem_ty else f"List {elem_ty}"), None, None, None
        if re.search(r"\bof\b", plain):
            of_parts = _split_top_level_regex(clean, re.compile(r"\bof\b", re.I), maxsplit=1)
            if len(of_parts) == 2 and of_parts[0] and of_parts[1]:
                container_refs = [t for t in of_parts[0] if t.kind == "ref"]
                if len(container_refs) == 1:
                    c_sym = self.registry.resolve_token(container_refs[0], line, required=False)
                    if c_sym is not None and c_sym.kind == "type":
                        c_name = self.registry.ref_for_lean(c_sym)
                        elem_ty, _, _, _ = self.resolve_type_phrase(of_parts[1], line)
                        return (f"{c_name} ({elem_ty})" if " " in elem_ty else f"{c_name} {elem_ty}"), None, None, None

        if len(refs) == 1:
            sym = self.registry.resolve_token(refs[0], line, required=True)
            assert sym is not None
            if sym.kind == "grammar":
                return "String", None, sym, None
            if sym.kind in ("predicate", "set"):
                carrier = _pred_carrier_type(sym)
                if sym.refined_type:
                    return self.registry.ref_for_lean_refined(sym), sym, None, sym
                if sym.value_type:
                    return sym.value_type, None, None, None
                return carrier, sym, None, None
            if sym.kind in ("type", "struct", "enum", "sum"):
                return self.registry.ref_for_lean(sym), None, None, None

        stripped = re.sub(r"^(?:a|an|the)\s+", "", plain).strip()
        if re.fullmatch(r"non-?negative\s+integers?", stripped):
            return "Nat", None, None, None
        if re.fullmatch(r"booleans?", stripped):
            return "Bool", None, None, None
        if re.fullmatch(r"strings?", stripped):
            return "String", None, None, None
        if re.fullmatch(r"code\s+points?", stripped):
            return "Char", None, None, None
        if re.fullmatch(r"bytes?", stripped):
            return "UInt8", None, None, None
        if re.fullmatch(r"byte\s+sequences?", stripped):
            return "List UInt8", None, None, None
        raise CompileError(
            f"Unrecognized type phrase in proposition binder: {tokens_to_str(tokens)}",
            source=self.source,
            line=line,
        )

    def _compile_expr_with_witnesses(
        self,
        tokens: list[Tok],
        env: dict[str, str],
        line: int,
        *,
        hyp_env: dict[str, str] | None = None,
    ) -> str:
        """Compile a value expression, synthesizing callee proof args from `hyp_env` / `witnesses`."""
        clean = _strip_outer_punctuation(tokens)
        plain = " ".join(t.val.lower() for t in clean if t.kind == "text").strip()
        # `the parse outcome of <var>` / `<var>'s parse outcome` (P19)
        if re.match(r"^(?:the\s+)?parse\s+outcome\s+of\b", plain):
            vars_in = [t for t in clean if t.kind == "var"]
            if len(vars_in) == 1:
                v_name = vars_in[0].val
                sm_field = env.get(f"_sm_env_field_{v_name}")
                if sm_field:
                    return f"(Bikeshed2Lean.StateMachineResult.toParseOutcome (·.{sm_field}) {env.get(v_name, sanitize_ident(v_name))})"
        if (
            len(clean) == 2
            and clean[0].kind == "var"
            and clean[1].kind == "text"
            and re.fullmatch(r"'s\s+parse\s+outcome", clean[1].val.strip(), re.I)
        ):
            v_name = clean[0].val
            sm_field = env.get(f"_sm_env_field_{v_name}")
            if sm_field:
                return f"(Bikeshed2Lean.StateMachineResult.toParseOutcome (·.{sm_field}) {env.get(v_name, sanitize_ident(v_name))})"

        call_env = dict(env)
        if hyp_env:
            for h_key, h_val in hyp_env.items():
                if h_key.startswith("_prop_") or h_key.startswith("_inv_") or h_key.startswith("_opt_inv_"):
                    call_env[h_key] = h_val
        for w_idx, w in enumerate(self.witnesses):
            call_env[f"_witness_{w_idx}"] = f"{w.theorem_name}|{w.arg_type}|{w.prop_template}"

        # Compiled state-machine call with `has_inv_witness=True` (P19):
        # bind `(invariants : <driver>_Invariants)`, wrap in `StateMachineResult.toParseOutcome (·.<primary_env_field>)`,
        # and synthesize precondition/invariant proof args via `_project_invariant_hyp`.
        sm_hit = next(
            (
                (idx, sym)
                for idx, tok in enumerate(clean)
                if tok.kind == "ref"
                and (sym := self.registry.resolve_token(tok, line, required=False)) is not None
                and sym.kind == "state-machine"
                and (sym.unit_meta or {}).get("has_inv_witness") is True
            ),
            None,
        )
        if sm_hit is not None:
            sm_idx, sm_sym = sm_hit
            return self._compile_state_machine_call_expr(sm_sym, clean[sm_idx + 1 :], call_env, hyp_env or {}, line)

        compiled = self.expr.compile_expr(clean, call_env, line)
        # If `compiled` called a function that requires a proof arg (e.g. via nested call where `compile_expr`
        # did not invoke `synthesize_call_proof_arg`), thread `_WitnessRecord` or `inv_clause_deps` projection.
        if hyp_env is not None or self.witnesses:
            hyps_map = hyp_env or {}
            for token in clean:
                if token.kind != "ref":
                    continue
                callee = self.registry.resolve_token(token, line, required=False)
                if callee is None or callee.kind not in ("algorithm", "state-machine"):
                    continue
                proof_params = [p for p in explicit_params(callee.params) if is_proof_param(p)]
                if not proof_params:
                    continue
                for pp in proof_params:
                    # 1. Try matching a `_WitnessRecord` (e.g. `packTiny_returns_tinyBytes input`)
                    matched_witness: str | None = None
                    if ".all " in pp.type:
                        for w in self.witnesses:
                            if w.prop_template.split(".all ")[-1] == pp.type.split(".all ")[-1].strip():
                                for v_k, v_e in env.items():
                                    if v_k.startswith("_"):
                                        continue
                                    if env.get(f"_ty_{v_k}", "").split(".")[-1] == w.arg_type.split(".")[-1]:
                                        matched_witness = f"({w.theorem_name} {v_e})"
                                        break
                            if matched_witness:
                                break
                    if matched_witness and matched_witness not in compiled:
                        tactic_m = re.search(r"\(by\s+first\s*\|[^)]+\)", compiled)
                        if tactic_m is not None:
                            compiled = compiled[: tactic_m.start()] + matched_witness + compiled[tactic_m.end() :]
                        elif compiled.startswith("(") and compiled.endswith(")"):
                            compiled = f"{compiled[:-1]} {matched_witness})"
                        else:
                            compiled = f"({compiled} {matched_witness})"
                        continue
                    # 2. Try matching an invariant hyp in `hyps_map` directly or via `inv_clause_deps`
                    m_inv = re.match(r"^([A-Za-z_][A-Za-z0-9_.']*)\s+([A-Za-z_][A-Za-z0-9_.']*)$", pp.type.strip())
                    if m_inv:
                        want_inv = m_inv.group(1)
                        for h_key, h_expr in hyps_map.items():
                            if h_key.startswith("_inv_"):
                                have_inv = h_key[len("_inv_") :].split(":", 1)[0]
                                proj = _project_invariant_hyp(self.registry, have_inv, want_inv, h_expr)
                                if proj is not None and proj not in compiled:
                                    tactic_m = re.search(r"\(by\s+first\s*\|[^)]+\)", compiled)
                                    if tactic_m is not None:
                                        compiled = compiled[: tactic_m.start()] + proj + compiled[tactic_m.end() :]
                                    elif compiled.startswith("(") and compiled.endswith(")"):
                                        compiled = f"{compiled[:-1]} {proj})"
                                    else:
                                        compiled = f"({compiled} {proj})"
                                    break
        return compiled

    def _compile_state_machine_call_expr(
        self,
        sm_sym: Symbol,
        arg_tokens: list[Tok],
        env: dict[str, str],
        hyps: dict[str, str],
        line: int,
    ) -> str:
        """Compile a `For any ...` call to a `has_inv_witness` state machine wrapped in `toParseOutcome`."""
        meta = sm_sym.unit_meta or {}
        driver = str(meta.get("inv_driver_name") or meta.get("driver_base") or f"{sm_sym.local_name}With")
        primary_env_field = str(meta.get("primary_env_field") or "record")
        context_names = {p.name for p in sm_sym.context_params}
        value_params = [
            p
            for p in explicit_params(sm_sym.params)
            if not is_proof_param(p) and p.name not in context_names
        ]
        proof_params = [p for p in explicit_params(sm_sym.params) if is_proof_param(p)]
        inv_pre_params: list[ParamSpec] = list(meta.get("inv_pre_params") or [])

        # Identify explicitly omitted `<var>`s (e.g. `<var>x</var> not passed` or `no <var>x</var>`)
        omitted_names: set[str] = set()
        supplied_vars: list[tuple[str, str]] = []  # (raw_name, sanitized_lower)
        for idx, tok in enumerate(arg_tokens):
            if tok.kind != "var":
                continue
            prev_text = arg_tokens[idx - 1].val.lower() if idx > 0 and arg_tokens[idx - 1].kind == "text" else ""
            next_text = arg_tokens[idx + 1].val.lower() if idx + 1 < len(arg_tokens) and arg_tokens[idx + 1].kind == "text" else ""
            is_omitted = bool(
                re.match(r"^\s*(?:is\s+)?(?:not\s+passed|not\s+given|omitted|null|none)\b", next_text)
                or re.search(r"\bno\s*$", prev_text)
            )
            norm = sanitize_ident(tok.val).lower()
            if is_omitted:
                omitted_names.add(norm)
            else:
                supplied_vars.append((tok.val, norm))

        args: list[str] = [env[p.name] for p in sm_sym.context_params if p.name in env]
        args.append(env.get("_inv_w_var", "invariants"))
        param_map: dict[str, str] = {}
        type_map: dict[str, str] = {}
        used_var_indices: set[int] = set()

        for param in value_params:
            p_key = param.name.lower()
            val_expr: str | None = None
            if p_key in omitted_names:
                val_expr = "none"
            else:
                # 1. Exact name match among supplied `<var>`s
                matched_idx = next(
                    (i for i, (_, norm) in enumerate(supplied_vars) if i not in used_var_indices and norm == p_key),
                    None,
                )
                if matched_idx is not None:
                    used_var_indices.add(matched_idx)
                    raw_v = supplied_vars[matched_idx][0]
                    val_expr = env.get(raw_v, sanitize_ident(raw_v))
                    v_ty = env.get(f"_ty_{raw_v}", "")
                    if param.type.startswith("Option ") and v_ty and not v_ty.startswith("Option "):
                        val_expr = f"(some {val_expr})"
                else:
                    # 2. Positional fallback to next unused supplied `<var>`
                    next_idx = next((i for i in range(len(supplied_vars)) if i not in used_var_indices), None)
                    if next_idx is not None and not (param.default is not None and param.type.startswith("Option ")):
                        used_var_indices.add(next_idx)
                        raw_v = supplied_vars[next_idx][0]
                        val_expr = env.get(raw_v, sanitize_ident(raw_v))
                        v_ty = env.get(f"_ty_{raw_v}", "")
                        if param.type.startswith("Option ") and v_ty and not v_ty.startswith("Option "):
                            val_expr = f"(some {val_expr})"
                    elif param.default is not None:
                        val_expr = param.default
                    elif param.type.startswith("Option "):
                        val_expr = "none"
                    elif param.name in env:
                        val_expr = env[param.name]
                    else:
                        val_expr = "default"
            args.append(val_expr)
            param_map[param.name] = val_expr
            type_map[param.name] = param.type

        for pp in proof_params + inv_pre_params:
            args.append(self._synthesize_sm_proof_arg(pp, param_map, type_map, env, hyps))

        sm_call = f"({driver} {' '.join(args)})"
        return f"(Bikeshed2Lean.StateMachineResult.toParseOutcome (·.{primary_env_field}) {sm_call})"

    def _synthesize_sm_proof_arg(
        self,
        pp: ParamSpec,
        param_map: dict[str, str],
        type_map: dict[str, str],
        env: dict[str, str],
        hyps: dict[str, str],
    ) -> str:
        """Synthesize a proof argument for a state-machine precondition/invariant parameter."""
        goal = pp.type.strip()
        for pname, pval in param_map.items():
            goal = re.sub(rf"\b{re.escape(pname)}\b", pval, goal)
        # 1. `Option.elim none True ...` is definitionally `True`
        if goal.startswith("Option.elim none True"):
            return "trivial"
        # 2. Direct hypothesis match
        norm_goal = re.sub(r"\s+", " ", goal).strip()
        for h_key, h_prop in hyps.items():
            if h_key.startswith("_prop_") and re.sub(r"\s+", " ", h_prop).strip() == norm_goal:
                return h_key[len("_prop_") :]
        # 3. `Option.elim <arg> True <WantInv>` via `_opt_inv_<HaveInv>:<arg>` projection
        m_opt = re.match(r"^Option\.elim\s+([A-Za-z_][A-Za-z0-9_.']*)\s+True\s+([A-Za-z_][A-Za-z0-9_.']*)$", goal)
        if m_opt:
            arg_name, want_inv = m_opt.group(1), m_opt.group(2)
            for h_key, h_expr in hyps.items():
                if h_key.startswith("_opt_inv_"):
                    have_inv, have_arg = h_key[len("_opt_inv_") :].split(":", 1)
                    if have_arg != arg_name:
                        continue
                    if have_inv.split(".")[-1] == want_inv.split(".")[-1]:
                        return h_expr
                    proj = _project_invariant_hyp(self.registry, have_inv, want_inv, "hv")
                    if proj is not None:
                        return f"(match {arg_name}, {h_expr} with | none, _ => trivial | some _, hv => {proj})"
        # 4. Direct `<WantInv> <arg>` via `_inv_<HaveInv>:<arg>` projection
        m_inv = re.match(r"^([A-Za-z_][A-Za-z0-9_.']*)\s+([A-Za-z_][A-Za-z0-9_.']*)$", goal)
        if m_inv:
            want_inv, arg_name = m_inv.group(1), m_inv.group(2)
            for h_key, h_expr in hyps.items():
                if h_key.startswith("_inv_"):
                    have_inv, have_arg = h_key[len("_inv_") :].split(":", 1)
                    if have_arg != arg_name:
                        continue
                    proj = _project_invariant_hyp(self.registry, have_inv, want_inv, h_expr)
                    if proj is not None:
                        return proj
        if pp.default == "by trivial":
            return "trivial"
        return self.expr.synthesize_call_proof_arg(pp.type, param_map, type_map, env)

    def compile_prop(
        self,
        tokens: list[Tok],
        env: dict[str, str],
        line: int,
        *,
        hyp_env: dict[str, str] | None = None,
    ) -> str:
        """Compile a first-order logic proposition from inline tokens into Lean `Prop`."""
        clean = _strip_outer_punctuation(tokens)
        if not clean:
            raise CompileError("Empty proposition.", source=self.source, line=line)
        hyps = dict(hyp_env or {})
        plain = " ".join(t.val.lower() for t in clean if t.kind == "text").strip()

        # 1. `P15` Unique existence: `there exists a unique <var>t</var> (a parse tree of a <a>G</a> [with <arg>]) such that <prop>`
        if re.match(r"^there\s+exists\s+a\s+unique\b", plain):
            return self._compile_exists_unique(clean, env, line, hyps)

        # 2. `P18` Local binding: `let <var>x</var> be <expr> [(updating <var>p</var> to <var>p'</var> ...)]; <prop>`
        if re.match(r"^let\b", plain):
            semi_parts = _split_top_level_regex(clean, re.compile(r";\s*"), maxsplit=1)
            if len(semi_parts) == 2 and semi_parts[0] and semi_parts[1]:
                return self._compile_let_prop(semi_parts[0], semi_parts[1], env, line, hyps)

        # 2b. Bounded universal quantification: `for every <var>x</var> in <seq>, <prop>`
        if re.match(r"^for\s+(?:every|each|all)\b", plain):
            comma_parts = _split_top_level_regex(clean, re.compile(r",\s*"), maxsplit=1)
            if len(comma_parts) == 2 and comma_parts[0] and comma_parts[1]:
                in_parts = _split_top_level_regex(comma_parts[0], re.compile(r"\b(?:in|of)\b", re.I), maxsplit=1)
                if len(in_parts) == 2 and in_parts[0] and in_parts[1]:
                    q_var = next((t for t in in_parts[0] if t.kind == "var"), None)
                    if q_var is not None:
                        seq_expr = _strip_outer_parens(
                            self._compile_expr_with_witnesses(in_parts[1], env, line, hyp_env=hyps)
                        )
                        seq_ty = self.expr._infer_tokens_type(in_parts[1], env, line)
                        elem_ty = list_elem_type(seq_ty, self.registry) or ""
                        if not elem_ty and seq_like_elem_type(seq_ty, self.registry) is not None:
                            elem_ty = seq_like_elem_type(seq_ty, self.registry) or ""
                            seq_arg = f"({seq_expr})" if " " in seq_expr else seq_expr
                            seq_expr = f"Bikeshed2Lean.SeqLike.toList {seq_arg}"
                        lean_q = sanitize_ident(q_var.val)
                        inner_env = dict(env)
                        inner_env[q_var.val] = lean_q
                        inner_env[lean_q] = lean_q
                        if elem_ty:
                            inner_env[f"_ty_{q_var.val}"] = elem_ty
                            inner_env[f"_ty_{lean_q}"] = elem_ty
                        body_prop = self.compile_prop(comma_parts[1], inner_env, line, hyp_env=hyps)
                        return f"∀ {lean_q} ∈ {seq_expr}, {body_prop}"

        # 3. Equivalence: `<A> if and only if <B>`
        iff_parts = _split_top_level_regex(clean, re.compile(r",?\s*\bif\s+and\s+only\s+if\b", re.I), maxsplit=1)
        if len(iff_parts) == 2 and iff_parts[0] and iff_parts[1]:
            lhs = self.compile_prop(iff_parts[0], env, line, hyp_env=hyps)
            rhs = self.compile_prop(iff_parts[1], env, line, hyp_env=hyps)
            return f"({lhs}) ↔ ({rhs})"

        # 4. Implication: `if <cond>, then <prop>` (with `P20` Design B' single-binder `Option.elim`!)
        if re.match(r"^if\b", plain):
            then_parts = _split_top_level_regex(clean, re.compile(r",\s*then\b", re.I), maxsplit=1)
            if len(then_parts) == 2 and then_parts[0] and then_parts[1]:
                cond_toks = _strip_outer_punctuation(
                    [Tok("text", re.sub(r"^if\b\s*", "", then_parts[0][0].val, flags=re.I))] + then_parts[0][1:]
                )
                opt_elim = self._try_compile_option_elim(cond_toks, then_parts[1], env, line, hyps)
                if opt_elim is not None:
                    return opt_elim
                cond_prop = self.compile_prop(cond_toks, env, line, hyp_env=hyps)
                body_prop = self.compile_prop(then_parts[1], env, line, hyp_env=hyps)
                return f"({cond_prop} → {body_prop})"

        # 5. `<A> only when <B>` / `<A> only if <B>`
        only_parts = _split_top_level_regex(clean, re.compile(r",?\s*\bonly\s+(?:when|if)\b", re.I), maxsplit=1)
        if len(only_parts) == 2 and only_parts[0] and only_parts[1]:
            lhs = self.compile_prop(only_parts[0], env, line, hyp_env=hyps)
            rhs = self.compile_prop(only_parts[1], env, line, hyp_env=hyps)
            return f"({lhs} → {rhs})"

        # 6. Top-level conjunction (`and`) / disjunction (`or`) when both sides are clauses
        and_parts = _split_top_level_regex(clean, re.compile(r",?\s*\band\b", re.I))
        if len(and_parts) >= 2 and all(self._looks_like_clause(p) for p in and_parts):
            compiled_parts = [self.compile_prop(p, env, line, hyp_env=hyps) for p in and_parts]
            return " ∧ ".join(f"({p})" for p in compiled_parts)

        or_parts = _split_top_level_regex(clean, re.compile(r",?\s*\bor\b(?!\s+equal\s+to\b)", re.I))
        if len(or_parts) >= 2 and all(self._looks_like_clause(p) for p in or_parts):
            compiled_parts = [self.compile_prop(p, env, line, hyp_env=hyps) for p in or_parts]
            return " ∨ ".join(f"({p})" for p in compiled_parts)

        return self._compile_atomic_prop(clean, env, line, hyps)

    def _looks_like_clause(self, tokens: list[Tok]) -> bool:
        text = " ".join(t.val.lower() for t in tokens if t.kind in ("text", "ref"))
        return bool(
            re.search(
                r"\b(?:is|are|has|have|does|do|satisfies|satisfy|renders|equals|equal|contains|contain|starts|ends|succeeds|succeed|returns|return)\b|=",
                text,
            )
        )

    def _compile_exists_unique(
        self,
        tokens: list[Tok],
        env: dict[str, str],
        line: int,
        hyps: dict[str, str],
    ) -> str:
        """P15: `there exists a unique <var>t</var> (a parse tree of a <a>G</a> [with <arg>]) such that <prop>`."""
        st_parts = _split_top_level_regex(tokens, re.compile(r"\bsuch\s+that\b", re.I), maxsplit=1)
        if len(st_parts) != 2 or not st_parts[0] or not st_parts[1]:
            raise CompileError(
                f"Expected `such that` in unique existence clause: {tokens_to_str(tokens)}",
                source=self.source,
                line=line,
            )
        head, body_toks = st_parts[0], st_parts[1]
        var_tok = next((t for t in head if t.kind == "var"), None)
        if var_tok is None:
            raise CompileError(
                f"Missing `<var>` binder in `there exists a unique ...`: {tokens_to_str(head)}",
                source=self.source,
                line=line,
            )
        grammar_ref = next(
            (
                (t, sym)
                for t in head
                if t.kind == "ref"
                and (sym := self.registry.resolve_token(t, line, required=False)) is not None
                and sym.kind == "grammar"
            ),
            None,
        )
        if grammar_ref is None:
            raise CompileError(
                f"Expected a grammar `<dfn>` reference in `there exists a unique ...`: {tokens_to_str(head)}",
                source=self.source,
                line=line,
            )
        g_tok, g_sym = grammar_ref
        tree_ty = _parse_tree_type_name(g_sym, self.registry)
        # Check for optional context args after the grammar ref inside parens (e.g. `with <var>base</var>` or `relative to <var>base</var>`)
        g_idx = head.index(g_tok)
        after_g = [t for t in head[g_idx + 1 :] if t.kind == "var"]
        if after_g:
            args_str = " ".join(env.get(v.val, sanitize_ident(v.val)) for v in after_g)
            tree_ty = f"{tree_ty} {args_str}"
        elif f"_gram_ctx_{g_sym.id}" in env:
            tree_ty = f"{tree_ty} {env[f'_gram_ctx_{g_sym.id}']}"
        lean_v = sanitize_ident(var_tok.val)
        inner_env = dict(env)
        inner_env[var_tok.val] = lean_v
        inner_env[f"_ty_{var_tok.val}"] = tree_ty
        inner_env[f"_ty_{lean_v}"] = tree_ty
        body_prop = self.compile_prop(body_toks, inner_env, line, hyp_env=hyps)
        return f"∃! ({lean_v} : {tree_ty}), {body_prop}"

    def _compile_let_prop(
        self,
        let_toks: list[Tok],
        body_toks: list[Tok],
        env: dict[str, str],
        line: int,
        hyps: dict[str, str],
    ) -> str:
        """P18: `let <var>x</var> be <expr> [(updating <var>p</var> to <var>p'</var> ...)]; <prop>`."""
        be_parts = _split_top_level_regex(let_toks, re.compile(r"\bbe\b", re.I), maxsplit=1)
        if len(be_parts) != 2 or not be_parts[0] or not be_parts[1]:
            raise CompileError(f"Expected `let <var> be <expr>`: {tokens_to_str(let_toks)}", source=self.source, line=line)
        lhs_var = next((t for t in be_parts[0] if t.kind == "var"), None)
        if lhs_var is None:
            raise CompileError(f"Expected `<var>` after `let`: {tokens_to_str(let_toks)}", source=self.source, line=line)
        rhs_toks = list(be_parts[1])

        # Check for trailing `(updating <var>p</var> to <var>p'</var> [and <var>q</var> to <var>q'</var>])`
        updating_pairs: list[tuple[str, str]] = []
        upd_idx: int | None = None
        upd_match: re.Match[str] | None = None
        p_depth = 0
        for idx, tok in enumerate(rhs_toks):
            if tok.kind == "text":
                if p_depth == 0:
                    m_u = re.search(r"\(\s*updating\b", tok.val, re.I)
                    if m_u is not None:
                        upd_idx = idx
                        upd_match = m_u
                        break
                p_depth += tok.val.count("(") - tok.val.count(")")
        if upd_idx is not None and upd_match is not None:
            before_toks = list(rhs_toks[:upd_idx])
            pre_text = rhs_toks[upd_idx].val[: upd_match.start()].strip()
            if pre_text:
                before_toks.append(Tok("text", pre_text))
            after_text = rhs_toks[upd_idx].val[upd_match.end() :].strip()
            upd_tail: list[Tok] = ([Tok("text", after_text)] if after_text else []) + list(rhs_toks[upd_idx + 1 :])
            rhs_toks = _strip_outer_punctuation(before_toks)
            if upd_tail and upd_tail[-1].kind == "text" and upd_tail[-1].val.rstrip().endswith(")"):
                upd_tail[-1] = Tok("text", upd_tail[-1].val.rstrip()[:-1].strip())
            for seg in _split_top_level_regex(upd_tail, re.compile(r",\s*(?:and\b)?|\band\b", re.I)):
                to_parts = _split_top_level_regex(seg, re.compile(r"\bto\b", re.I), maxsplit=1)
                if len(to_parts) == 2:
                    src_v = next((t.val for t in to_parts[0] if t.kind == "var"), None)
                    dst_v = next((t.val for t in to_parts[1] if t.kind == "var"), None)
                    if src_v and dst_v:
                        updating_pairs.append((src_v, dst_v))

        rhs_expr = self._compile_expr_with_witnesses(rhs_toks, env, line, hyp_env=hyps)
        rhs_ty = self.expr._infer_tokens_type(rhs_toks, env, line)
        lean_x = sanitize_ident(lhs_var.val)
        inner_env = dict(env)
        inner_env[lhs_var.val] = lean_x
        if rhs_ty:
            inner_env[f"_ty_{lhs_var.val}"] = rhs_ty
            inner_env[f"_ty_{lean_x}"] = rhs_ty
        for tok in rhs_toks:
            if tok.kind == "ref":
                rsym = self.registry.resolve_token(tok, line, required=False)
                if rsym is not None and (rsym.kind == "state-machine" or rsym.effect == "state-machine"):
                    sm_meta = rsym.unit_meta or {}
                    if sm_meta.get("primary_env_field"):
                        inner_env[f"_sm_env_field_{lhs_var.val}"] = str(sm_meta["primary_env_field"])
                        if sm_meta.get("primary_env_type"):
                            inner_env[f"_sm_env_type_{lhs_var.val}"] = str(sm_meta["primary_env_type"])
                    break

        if updating_pairs:
            binders = [lean_x]
            for src_v, dst_v in updating_pairs:
                lean_dst = sanitize_ident(dst_v)
                binders.append(lean_dst)
                inner_env[dst_v] = lean_dst
                src_ty = env.get(f"_ty_{src_v}", "")
                if src_ty:
                    inner_env[f"_ty_{dst_v}"] = src_ty
                    inner_env[f"_ty_{lean_dst}"] = src_ty
            body_prop = self.compile_prop(body_toks, inner_env, line, hyp_env=hyps)
            return f"let ({', '.join(binders)}) := {rhs_expr}; {body_prop}"

        body_prop = self.compile_prop(body_toks, inner_env, line, hyp_env=hyps)
        return f"let {lean_x} := {rhs_expr}; {body_prop}"

    def _try_compile_option_elim(
        self,
        cond_toks: list[Tok],
        body_toks: list[Tok],
        env: dict[str, str],
        line: int,
        hyps: dict[str, str],
    ) -> str | None:
        """P20 Design B': `if <var>x</var>'s <field> is non-null, then ...` -> `Option.elim x.field True (fun val => ...)`."""
        cond_plain = " ".join(t.val.lower() for t in cond_toks if t.kind == "text").strip()
        if not re.search(r"\bis\s+(?:non-?null|not\s+null)\s*$", cond_plain):
            return None
        is_parts = _split_top_level_regex(cond_toks, re.compile(r"\bis\s+(?:non-?null|not\s+null)\s*$", re.I), maxsplit=1)
        if not is_parts or not is_parts[0]:
            return None
        subj_toks = _strip_outer_punctuation(is_parts[0])
        subj_ty = self.expr._infer_tokens_type(subj_toks, env, line)
        if not subj_ty.startswith("Option "):
            return None
        inner_ty = subj_ty[len("Option ") :].strip()
        if inner_ty.startswith("(") and inner_ty.endswith(")"):
            inner_ty = inner_ty[1:-1].strip()
        subj_expr = self.expr.compile_expr(subj_toks, env, line)
        binder = sanitize_ident(subj_expr.split(".")[-1]) if "." in subj_expr else "val"
        if binder in env.values():
            binder = f"{binder}Val"
        inner_env = dict(env)
        inner_env["it"] = binder
        inner_env[f"_ty_it"] = inner_ty
        inner_env[binder] = binder
        inner_env[f"_ty_{binder}"] = inner_ty
        # Rewrite repeated `<var>x</var>'s <field>` in `body_toks` to `Tok("var", binder)` if identical to `subj_toks`
        rewritten = self._replace_token_subseq(body_toks, subj_toks, Tok("var", binder))
        body_prop = self.compile_prop(rewritten, inner_env, line, hyp_env=hyps)
        subj_arg = f"({subj_expr})" if " " in subj_expr else subj_expr
        eta_m = re.fullmatch(rf"([A-Za-z_][A-Za-z0-9_.']*)\s+{re.escape(binder)}", body_prop.strip())
        if eta_m is not None:
            return f"Option.elim {subj_arg} True {eta_m.group(1)}"
        return f"Option.elim {subj_arg} True (fun {binder} => {body_prop})"

    @staticmethod
    def _replace_token_subseq(tokens: list[Tok], needle: list[Tok], replacement: Tok) -> list[Tok]:
        if not needle:
            return tokens
        n_len = len(needle)
        out: list[Tok] = []
        i = 0
        while i < len(tokens):
            if i + n_len <= len(tokens) and all(
                tokens[i + j].kind == needle[j].kind and tokens[i + j].val.strip().lower() == needle[j].val.strip().lower()
                for j in range(n_len)
            ):
                out.append(replacement)
                i += n_len
            else:
                out.append(tokens[i])
                i += 1
        return out

    def _compile_atomic_prop(
        self,
        tokens: list[Tok],
        env: dict[str, str],
        line: int,
        hyps: dict[str, str],
    ) -> str:
        plain = " ".join(t.val.lower() for t in tokens if t.kind == "text").strip()

        # 1. `P15`: `<t> renders to <x>`
        if re.search(r"\brenders\s+to\b", plain):
            parts = _split_top_level_regex(tokens, re.compile(r"\brenders\s+to\b", re.I), maxsplit=1)
            if len(parts) == 2 and parts[0] and parts[1]:
                lhs = self._compile_expr_with_witnesses(parts[0], env, line, hyp_env=hyps)
                rhs = self._compile_expr_with_witnesses(parts[1], env, line, hyp_env=hyps)
                return f"{lhs}.render = {rhs}"

        # 1b. Parser outcome: `<call> succeeds with no <error-ref>` -> `(∃ parsed, <call> = ⟨some parsed, []⟩)`
        if re.search(r"\bsucceeds?\s+with\s+no\b", plain):
            parts = _split_top_level_regex(tokens, re.compile(r"\bsucceeds?\s+with\s+no\b", re.I), maxsplit=1)
            if len(parts) == 2 and parts[0]:
                call_expr = _strip_outer_parens(self._compile_expr_with_witnesses(parts[0], env, line, hyp_env=hyps))
                return f"(∃ parsed, {call_expr} = ⟨some parsed, []⟩)"

        # 1c. Parser outcome: `<call> returns <var>x</var> (with or without <error-ref>)` -> `(∃ errors, <call> = ⟨some x, errors⟩)`
        if re.search(r"\breturns?\b", plain) and re.search(r"\(\s*with\s+or\s+without\b", plain):
            parts = _split_top_level_regex(tokens, re.compile(r"\breturns?\b", re.I), maxsplit=1)
            if len(parts) == 2 and parts[0] and parts[1]:
                call_expr = _strip_outer_parens(self._compile_expr_with_witnesses(parts[0], env, line, hyp_env=hyps))
                ret_var = next((t for t in parts[1] if t.kind == "var"), None)
                if ret_var is not None:
                    lean_ret = env.get(ret_var.val, sanitize_ident(ret_var.val))
                    return f"(∃ errors, {call_expr} = ⟨some {lean_ret}, errors⟩)"

        # 2. `<lhs> [does not] satisfy [the] <inv-or-pred-ref>`
        if re.search(r"\bsatisfies\b|\bsatisfy\b", plain):
            parts = _split_top_level_regex(tokens, re.compile(r"\b(?:does\s+not\s+satisfy|satisfies|satisfy)\b", re.I), maxsplit=1)
            if len(parts) == 2 and parts[0] and parts[1]:
                neg = bool(re.search(r"\bdoes\s+not\s+satisfy\b", plain))
                lhs = self._compile_expr_with_witnesses(parts[0], env, line, hyp_env=hyps)
                inv_ref = next((t for t in parts[1] if t.kind == "ref"), None)
                if inv_ref is not None:
                    inv_sym = self.registry.resolve_token(inv_ref, line, required=True)
                    assert inv_sym is not None
                    if inv_sym.kind == "invariant":
                        inv_fn = self.registry.ref_for_lean(inv_sym)
                        self.used_invariants.append(inv_fn)
                        return f"¬({inv_fn} {lhs})" if neg else f"{inv_fn} {lhs}"
                    if inv_sym.invariant_fn:
                        self.used_invariants.append(inv_sym.invariant_fn)
                        return f"¬({inv_sym.invariant_fn} {lhs})" if neg else f"{inv_sym.invariant_fn} {lhs}"
                    if inv_sym.kind in ("predicate", "set", "algorithm"):
                        pred_fn = self.registry.ref_for_lean(inv_sym)
                        if inv_sym.return_type == "Prop":
                            return f"¬({pred_fn} {lhs})" if neg else f"{pred_fn} {lhs}"
                        want = "false" if neg else "true"
                        return f"{pred_fn} {lhs} = {want}"

        # 3. `<lhs> does not contain any <set-ref>`
        if re.search(r"\bdoes\s+not\s+contain\s+any\b", plain):
            parts = _split_top_level_regex(tokens, re.compile(r"\bdoes\s+not\s+contain\s+any\b", re.I), maxsplit=1)
            if len(parts) == 2 and parts[0] and parts[1]:
                lhs = self._compile_expr_with_witnesses(parts[0], env, line, hyp_env=hyps)
                lhs_ty = self.expr._infer_tokens_type(parts[0], env, line)
                set_ref = next((t for t in parts[1] if t.kind == "ref"), None)
                if set_ref is not None:
                    set_sym = self.registry.resolve_token(set_ref, line, required=True)
                    assert set_sym is not None
                    set_fn = self.registry.ref_for_lean(set_sym)
                    # Unwrap nested wrapper/refined types (e.g. Domain -> CoreText -> String)
                    cur_e = lhs if " " not in lhs else f"({lhs})"
                    cur_ty = lhs_ty
                    for _ in range(4):
                        ref_t = self.registry.find_refined_type(cur_ty)
                        if ref_t is not None:
                            cur_e = f"{cur_e}.val"
                            cur_ty = ref_t.refined_base or "String"
                            continue
                        wrap_t = self.registry.find_wrapper_type(cur_ty)
                        if wrap_t is not None:
                            cur_e = f"{cur_e}.val"
                            cur_ty = (
                                (wrap_t.fields[0].type if wrap_t.fields else None)
                                or (wrap_t.unit_meta or {}).get("wrapped_type")
                                or wrap_t.value_type
                                or (wrap_t.type if wrap_t.type and wrap_t.type != "Type" else None)
                                or "String"
                            )
                            continue
                        break
                    lhs_chars = f"{cur_e}.toList"
                    return f"∀ char ∈ {lhs_chars}, {set_fn} char = false"

        # 3b. `all <items> in <seq> are <pred-ref>` -> `(<seq>).all <pred> = true`
        if re.match(r"^all\b", plain) and re.search(r"\bin\b", plain) and re.search(r"\bare\b", plain):
            in_parts = _split_top_level_regex(tokens, re.compile(r"\bin\b", re.I), maxsplit=1)
            if len(in_parts) == 2 and in_parts[1]:
                are_parts = _split_top_level_regex(in_parts[1], re.compile(r"\bare\b", re.I), maxsplit=1)
                if len(are_parts) == 2 and are_parts[0] and are_parts[1]:
                    seq_e = _strip_outer_parens(self._compile_expr_with_witnesses(are_parts[0], env, line, hyp_env=hyps))
                    seq_ty = self.expr._infer_tokens_type(are_parts[0], env, line)
                    if seq_like_elem_type(seq_ty, self.registry) is not None:
                        seq_arg = f"({seq_e})" if " " in seq_e else seq_e
                        seq_e = f"Bikeshed2Lean.SeqLike.toList {seq_arg}"
                    pred_ref = next((t for t in are_parts[1] if t.kind == "ref"), None)
                    if pred_ref is not None:
                        pred_sym = self.registry.resolve_token(pred_ref, line, required=True)
                        assert pred_sym is not None
                        return f"({seq_e}).all {self.registry.ref_for_lean(pred_sym)} = true"

        # 4. `<lhs> has <N> <field-ref>`
        has_num_m = re.search(r"\bhas\s+(\d+)\b", plain)
        if has_num_m:
            parts = _split_top_level_regex(tokens, re.compile(r"\bhas\s+\d+\b", re.I), maxsplit=1)
            if len(parts) == 2 and parts[0]:
                lhs = self._compile_expr_with_witnesses(parts[0], env, line, hyp_env=hyps)
                n_val = has_num_m.group(1)
                return f"({lhs}).length = {n_val}"

        # 5. Direct `=` / `≠` comparison
        eq_parts = _split_top_level_regex(tokens, re.compile(r"\s*(≠|=)\s*"), maxsplit=1)
        if len(eq_parts) == 2 and eq_parts[0] and eq_parts[1]:
            is_neq = any(t.kind == "text" and "≠" in t.val for t in tokens)
            lhs = _strip_outer_parens(self._compile_expr_with_witnesses(eq_parts[0], env, line, hyp_env=hyps))
            rhs = _strip_outer_parens(self._compile_expr_with_witnesses(eq_parts[1], env, line, hyp_env=hyps))
            return f"{lhs} ≠ {rhs}" if is_neq else f"{lhs} = {rhs}"

        # 6. Copula / equality (`<lhs> is [not] ...` / `<lhs> [does not] equal[s] <rhs>`)
        copula_pat = re.compile(
            r"\b(?:is\s+not(?:\s+equal\s+to)?|is(?:\s+equal\s+to)?(?!\s+(?:greater|less)\s+than\b|\s+in\s+the\s+range\b)|does\s+not\s+equal|equals)\b",
            re.I,
        )
        cop_parts = _split_top_level_regex(tokens, copula_pat, maxsplit=1)
        if len(cop_parts) == 2 and cop_parts[0] and cop_parts[1]:
            neg = bool(re.search(r"\b(?:is\s+not|does\s+not\s+equal)\b", plain))
            lhs_toks = _strip_outer_punctuation(cop_parts[0])
            rhs_toks = _strip_outer_punctuation(cop_parts[1])
            lhs_expr = self._compile_expr_with_witnesses(lhs_toks, env, line, hyp_env=hyps)
            lhs_ty = self.expr._infer_tokens_type(lhs_toks, env, line)
            rhs_plain = " ".join(t.val.lower() for t in rhs_toks if t.kind == "text").strip()
            rhs_refs = [t for t in rhs_toks if t.kind == "ref"]

            if rhs_plain in ("non-null", "nonnull"):
                return f"{lhs_expr} = none" if neg else f"{lhs_expr} ≠ none"
            if rhs_plain == "null":
                return f"{lhs_expr} ≠ none" if neg else f"{lhs_expr} = none"
            if rhs_plain in ("non-empty", "nonempty"):
                val_e = f"{lhs_expr}.val" if (self.registry.find_refined_type(lhs_ty) or self.registry.find_wrapper_type(lhs_ty)) else lhs_expr
                empty_lit = "[]" if (lhs_ty.startswith("List ") or list_elem_type(lhs_ty, self.registry) is not None) else '""'
                return f"{val_e} = {empty_lit}" if neg else f"{val_e} ≠ {empty_lit}"
            if rhs_plain in ("the empty string", "empty string"):
                val_e = f"{lhs_expr}.val" if (self.registry.find_refined_type(lhs_ty) or self.registry.find_wrapper_type(lhs_ty)) else lhs_expr
                return f'{val_e} ≠ ""' if neg else f'{val_e} = ""'
            if rhs_plain in ("a list", "a non-empty list") or (
                len(rhs_refs) == 1 and (rhs_refs[0].lt or rhs_refs[0].val).lower().strip() == "list"
            ):
                sum_sym = self.registry.find_sum_type(lhs_ty)
                if sum_sym is not None and sum_sym.ctors:
                    list_ctor = next((c for c in sum_sym.ctors if c.is_list), None)
                    if list_ctor is not None:
                        is_ne = "non-empty" in rhs_plain or "nonempty" in rhs_plain
                        if is_ne:
                            return f"(∃ items, {lhs_expr} = .{list_ctor.ctor} items ∧ items ≠ [])"
                        if sum_sym.manual is None:
                            cap = list_ctor.ctor[0].upper() + list_ctor.ctor[1:]
                            want = "false" if neg else "true"
                            return f"{sum_sym.local_name}.is{cap} {lhs_expr} = {want}"
                        yes_p, no_p = ("False", "True") if neg else ("True", "False")
                        return f"(match {lhs_expr} with | .{list_ctor.ctor} _ => {yes_p} | _ => {no_p})"

            # Single-ref RHS: grammar, predicate/set, or sum variant
            if len(rhs_refs) == 1 and not any(t.kind in ("code", "cp", "byte") for t in rhs_toks):
                r_sym = self.registry.resolve_token(rhs_refs[0], line, required=False)
                if r_sym is not None:
                    if r_sym.kind == "grammar":
                        g_fn = self.registry.ref_for_lean(r_sym)
                        extra_vars = [t for t in rhs_toks if t.kind == "var"]
                        arg_str = " ".join(env.get(v.val, sanitize_ident(v.val)) for v in extra_vars)
                        val_e = f"{lhs_expr}.val" if (self.registry.find_refined_type(lhs_ty) or self.registry.find_wrapper_type(lhs_ty)) else lhs_expr
                        call = f"{g_fn} {arg_str} {val_e}" if arg_str else f"{g_fn} {val_e}"
                        return f"¬({call})" if neg else call
                    sv = self.registry.sum_variant_by_ref_id.get(r_sym.id)
                    lhs_base_ty = lhs_ty[len("Option ") :].strip() if lhs_ty.startswith("Option ") else lhs_ty
                    lhs_sum = self.registry.find_sum_type(lhs_base_ty) if lhs_base_ty else None
                    if sv is not None and (
                        r_sym.kind not in ("predicate", "set")
                        or (lhs_sum is not None and lhs_sum.local_name == sv[0].local_name)
                    ):
                        parent_sum, cspec = sv
                        if lhs_ty.startswith("Option "):
                            inner_pat = f"(.{cspec.ctor} _)" if cspec.payload_type else f".{cspec.ctor}"
                            yes_p, no_p = ("False", "True") if neg else ("True", "False")
                            return f"(match {lhs_expr} with | some {inner_pat} => {yes_p} | _ => {no_p})"
                        if parent_sum.manual is None:
                            cap = cspec.ctor[0].upper() + cspec.ctor[1:]
                            want = "false" if neg else "true"
                            return f"{parent_sum.local_name}.is{cap} {lhs_expr} = {want}"
                        pat = f".{cspec.ctor} _" if cspec.payload_type else f".{cspec.ctor}"
                        yes_p, no_p = ("False", "True") if neg else ("True", "False")
                        return f"(match {lhs_expr} with | {pat} => {yes_p} | _ => {no_p})"
                    if r_sym.kind in ("predicate", "set"):
                        p_fn = self.registry.ref_for_lean(r_sym)
                        val_e = f"{lhs_expr}.val" if (self.registry.find_refined_type(lhs_ty) and _pred_carrier_type(r_sym) == "String") else lhs_expr
                        want = "false" if neg else "true"
                        return f"{p_fn} {val_e} = {want}"

            # Two-ref RHS: `<lower-fn> <grammar-ref>` (e.g. `is a lowercase valid tag string`)
            if len(rhs_refs) == 2:
                s0 = self.registry.resolve_token(rhs_refs[0], line, required=False)
                s1 = self.registry.resolve_token(rhs_refs[1], line, required=False)
                if s0 is not None and s0.kind == "algorithm" and s1 is not None and s1.kind == "grammar":
                    val_e = f"{lhs_expr}.val" if (self.registry.find_refined_type(lhs_ty) or self.registry.find_wrapper_type(lhs_ty)) else lhs_expr
                    return f"{self.registry.ref_for_lean(s1)} {val_e} ∧ {self.registry.ref_for_lean(s0)} {val_e} = {val_e}"

            rhs_expr = _strip_outer_parens(self._compile_expr_with_witnesses(rhs_toks, env, line, hyp_env=hyps))
            lhs_cmp = _strip_outer_parens(lhs_expr)
            if (self.registry.find_refined_type(lhs_ty) or self.registry.find_wrapper_type(lhs_ty)) and rhs_expr.startswith('"'):
                lhs_cmp = f"{lhs_cmp}.val"
            return f"{lhs_cmp} ≠ {rhs_expr}" if neg else f"{lhs_cmp} = {rhs_expr}"

        # 6b. `<lhs> [does not have a/an | has a/an] <unary-bool-ref>` (e.g. `<p> <a lt="is not routed">is not routed</a>`, `<p> has an <a for=packet>opaque body</a>`)
        if len(tokens) >= 2 and tokens[-1].kind == "ref":
            r_sym = self.registry.resolve_token(tokens[-1], line, required=False)
            if r_sym is not None and r_sym.kind in ("predicate", "set", "algorithm", "alias"):
                non_proof = [p for p in explicit_params(r_sym.params) if not is_proof_param(p)]
                if len(non_proof) <= 1 and (r_sym.return_type == "Bool" or r_sym.kind in ("predicate", "set", "alias")):
                    lhs_toks_pred = list(tokens[:-1])
                    want_bool = "true"
                    if lhs_toks_pred and lhs_toks_pred[-1].kind == "text":
                        tail_t = lhs_toks_pred[-1].val
                        if re.search(r"\bdoes\s+not\s+have(?:\s+(?:a|an))?\s*$", tail_t, re.I):
                            want_bool = "false"
                            trimmed = re.sub(r"\bdoes\s+not\s+have(?:\s+(?:a|an))?\s*$", "", tail_t, flags=re.I).strip()
                            if trimmed:
                                lhs_toks_pred[-1] = Tok("text", trimmed)
                            else:
                                lhs_toks_pred.pop()
                        elif re.search(r"\bhas(?:\s+(?:a|an))?\s*$", tail_t, re.I):
                            trimmed = re.sub(r"\bhas(?:\s+(?:a|an))?\s*$", "", tail_t, flags=re.I).strip()
                            if trimmed:
                                lhs_toks_pred[-1] = Tok("text", trimmed)
                            else:
                                lhs_toks_pred.pop()
                    if lhs_toks_pred:
                        lhs_e = _strip_outer_parens(self._compile_expr_with_witnesses(lhs_toks_pred, env, line, hyp_env=hyps))
                        non_empty_lhs = [t for t in lhs_toks_pred if t.kind != "text" or t.val.strip()]
                        if (
                            len(non_empty_lhs) == 1
                            and non_empty_lhs[0].kind == "var"
                            and not (non_proof and "StateMachineResult" in non_proof[0].type)
                        ):
                            sm_field = env.get(f"_sm_env_field_{non_empty_lhs[0].val}")
                            if sm_field:
                                lhs_e = f"{lhs_e}.env.{sm_field}"
                        lhs_arg = f"({lhs_e})" if " " in lhs_e else lhs_e
                        return f"{self.registry.ref_for_lean(r_sym)} {lhs_arg} = {want_bool}"

        # 7. Fallback: compile as boolean condition via `ExprCompiler`
        cond_expr = self.expr.compile_cond(("raw", tokens), env, line)
        if re.search(r"[≤≥<>]", cond_expr) and not re.search(r"&&|\|\||==|!=", cond_expr):
            return _strip_outer_parens(cond_expr)
        return f"({cond_expr}) = true"

    def parse_binder_item(self, tokens: list[Tok], line: int) -> _BinderInfo:
        """Parse `<var>x</var> (a <T>)` [such that ...] into `_BinderInfo`."""
        clean = _strip_outer_punctuation(tokens)
        var_tok = next((t for t in clean if t.kind == "var"), None)
        if var_tok is None:
            raise CompileError(
                f"Expected `<var>` binder in quantified proposition: {tokens_to_str(tokens)}",
                source=self.source,
                line=line,
            )
        var_idx = clean.index(var_tok)
        after_var = clean[var_idx + 1 :]
        # Extract parenthetical `(a <T>)`
        paren_toks: list[Tok] = []
        depth = 0
        started = False
        for t in after_var:
            if t.kind == "text":
                buf: list[str] = []
                for ch in t.val:
                    if ch == "(":
                        if started:
                            buf.append(ch)
                        depth += 1
                        started = True
                    elif ch == ")":
                        depth -= 1
                        if depth == 0:
                            s_part = "".join(buf).strip()
                            if s_part:
                                paren_toks.append(Tok("text", s_part))
                            buf = []
                            break
                        buf.append(ch)
                    elif started:
                        buf.append(ch)
                s_part = "".join(buf).strip()
                if s_part and started:
                    paren_toks.append(Tok("text", s_part))
                if started and depth == 0:
                    break
            elif started:
                paren_toks.append(t)
        if not paren_toks:
            raise CompileError(
                f"Binder `<var>{var_tok.val}</var>` requires an explicit parenthetical type `(a <type>)`.",
                source=self.source,
                line=line,
            )
        grammar_ctx_vars: tuple[str, ...] = ()
        paren_plain = " ".join(t.val.lower() for t in paren_toks if t.kind == "text").strip()
        if re.search(r"\brelative\s+to\b", paren_plain):
            rel_parts = _split_top_level_regex(paren_toks, re.compile(r"\brelative\s+to\b", re.I), maxsplit=1)
            if len(rel_parts) == 2 and rel_parts[0]:
                grammar_ctx_vars = tuple(t.val for t in rel_parts[1] if t.kind == "var")
                paren_toks = rel_parts[0]
        lean_ty, pred_sym, gram_sym, ref_sym = self.resolve_type_phrase(paren_toks, line)
        return _BinderInfo(
            var_name=var_tok.val,
            lean_var=sanitize_ident(var_tok.val),
            lean_type=lean_ty,
            pred_sym=pred_sym,
            grammar_sym=gram_sym,
            refined_sym=ref_sym,
            grammar_ctx_vars=grammar_ctx_vars,
        )

    def compile_theorem_sentence(
        self,
        tokens: list[Tok],
        *,
        namespace: str | None,
        explicit_name: str | None,
        anchor_id: str,
        prose: str,
        line: int,
        bullet_token_lists: list[list[Tok]] | None = None,
    ) -> CompiledTheorem:
        """Compile a `.theorem` prose sentence (`For any ...` or `Whenever the preconditions of <algo> hold, ...`)."""
        clean = _strip_outer_punctuation(tokens)
        if not clean:
            raise CompileError(
                "Opted-in theorem block contains no compilable prose or `lean-signature`.",
                source=self.source,
                line=line,
            )
        plain = " ".join(t.val.lower() for t in clean if t.kind == "text").strip()
        derived_name = explicit_name or sanitize_ident(bs_lean.deriveLeanName(anchor_id, "const"))

        # Form A (P19): `Whenever the preconditions of <algo> hold, let <var>result</var> be the result of running <algo> [with ...]; <prop>`
        if re.match(r"^whenever\s+the\s+preconditions?\s+of\b", plain):
            return self._compile_whenever_preconditions(
                clean,
                name=derived_name,
                namespace=namespace,
                anchor_id=anchor_id,
                prose=prose,
                line=line,
                bullet_token_lists=bullet_token_lists,
            )

        # Form B (General FOL): `For any <binders> [such that <hyp>], <prop>`
        if re.match(r"^for\s+(?:any|all)\b", plain):
            return self._compile_for_any_theorem(
                clean,
                name=derived_name,
                namespace=namespace,
                anchor_id=anchor_id,
                prose=prose,
                line=line,
                bullet_token_lists=bullet_token_lists,
            )

        raise CompileError(
            f"Unrecognized theorem prose: {tokens_to_str(clean)!r}. "
            "Use `For any <var>x</var> (a <type>), ...`, `Whenever the preconditions of <a>algo</a> hold, ...`, "
            "or an explicit `lean-signature`.",
            source=self.source,
            line=line,
        )

    def _compile_for_any_theorem(
        self,
        tokens: list[Tok],
        *,
        name: str,
        namespace: str | None,
        anchor_id: str,
        prose: str,
        line: int,
        bullet_token_lists: list[list[Tok]] | None = None,
    ) -> CompiledTheorem:
        # Strip leading `For any` / `For all`
        rest = [Tok("text", re.sub(r"^for\s+(?:any|all)\b\s*", "", tokens[0].val, flags=re.I))] + tokens[1:]
        # Split quantifier prefix from body at top-level `,`
        comma_parts = _split_top_level_regex(rest, re.compile(r",\s*"))
        if len(comma_parts) < 2 and not bullet_token_lists:
            raise CompileError(
                f"Expected `,` separating `For any ...` binders from proposition: {tokens_to_str(tokens)}",
                source=self.source,
                line=line,
            )

        # Group leading parts that are binders (or `and <binder>` / `such that <hyp>`) vs the body proposition
        binder_chunks: list[list[Tok]] = []
        hyp_chunks: list[list[Tok]] = []
        body_start_idx = 0
        for idx, part in enumerate(comma_parts):
            p_plain = " ".join(t.val.lower() for t in part if t.kind == "text").strip()
            part_before_st = _split_top_level_regex(part, re.compile(r"\bsuch\s+that\b", re.I), maxsplit=1)[0]
            p_st_plain = " ".join(t.val.lower() for t in part_before_st if t.kind == "text").strip()
            has_binder = (
                any(t.kind == "var" for t in part_before_st)
                and "(" in p_st_plain
                and ")" in p_st_plain
                and not re.match(r"^(?:for\s+(?:every|each|all)|there\s+exists|let|if)\b", p_st_plain)
            )
            if idx == 0 or (has_binder and not self._looks_like_clause(part_before_st)):
                st_split = _split_top_level_regex(part, re.compile(r"\bsuch\s+that\b", re.I), maxsplit=1)
                for sub in _split_top_level_regex(st_split[0], re.compile(r"\band\b", re.I)):
                    if sub:
                        binder_chunks.append(sub)
                if len(st_split) == 2 and st_split[1]:
                    hyp_chunks.append(st_split[1])
                body_start_idx = idx + 1
            elif re.match(r"^(?:and\s+)?such\s+that\b", p_plain):
                stripped_h = [Tok("text", re.sub(r"^(?:and\s+)?such\s+that\b\s*", "", part[0].val, flags=re.I))] + part[1:]
                hyp_chunks.append(stripped_h)
                body_start_idx = idx + 1
            elif (
                hyp_chunks
                and re.match(r"^then\b", p_plain)
                and re.match(
                    r"^if\b",
                    " ".join(t.val.lower() for t in hyp_chunks[-1] if t.kind == "text").strip(),
                )
            ):
                prev_h = hyp_chunks[-1]
                if prev_h and prev_h[-1].kind == "text":
                    prev_h[-1] = Tok("text", prev_h[-1].val + ", ")
                else:
                    prev_h.append(Tok("text", ", "))
                for tok in part:
                    if tok.kind == "text" and prev_h and prev_h[-1].kind == "text":
                        prev_h[-1] = Tok("text", prev_h[-1].val + tok.val)
                    else:
                        prev_h.append(tok)
                body_start_idx = idx + 1
            else:
                break

        if not binder_chunks or (body_start_idx >= len(comma_parts) and not bullet_token_lists):
            raise CompileError(
                f"Could not separate `For any` binders from proposition body: {tokens_to_str(tokens)}",
                source=self.source,
                line=line,
            )

        body_toks: list[Tok] = []
        for idx, part in enumerate(comma_parts[body_start_idx:]):
            if idx > 0:
                if body_toks and body_toks[-1].kind == "text":
                    body_toks[-1] = Tok("text", body_toks[-1].val + ", ")
                else:
                    body_toks.append(Tok("text", ", "))
            for tok in part:
                if tok.kind == "text" and body_toks and body_toks[-1].kind == "text":
                    body_toks[-1] = Tok("text", body_toks[-1].val + tok.val)
                else:
                    body_toks.append(tok)

        # Inspect which refined types or `has_inv_witness` state machines are called in the theorem body/hyps
        callees_in_body: list[Symbol] = []
        scan_lists: list[list[Tok]] = [body_toks] + list(hyp_chunks) + list(bullet_token_lists or [])
        for tok_list in scan_lists:
            for t in tok_list:
                if t.kind == "ref":
                    sym = self.registry.resolve_token(t, line, required=False)
                    if sym is not None and sym.kind in ("algorithm", "state-machine"):
                        callees_in_body.append(sym)

        env: dict[str, str] = {}
        hyps: dict[str, str] = {}
        type_binders: list[str] = []
        proof_binders: list[str] = []

        # P19: If the theorem calls a compiled state machine with `has_inv_witness=True`, bind `(invariants : <driver>_Invariants)`
        for callee in callees_in_body:
            meta = callee.unit_meta or {}
            if callee.kind == "state-machine" and meta.get("has_inv_witness") is True:
                driver = str(meta.get("inv_driver_name") or meta.get("driver_base") or f"{callee.local_name}With")
                bundle = str(meta.get("inv_bundle_name") or f"{driver}_Invariants")
                if "invariants" not in env:
                    type_binders.append(f"(invariants : {bundle})")
                    env["invariants"] = "invariants"
                    env["_ty_invariants"] = bundle
                    env["_inv_w_var"] = "invariants"
                break

        parsed_binders: list[_BinderInfo] = []
        for chunk in binder_chunks:
            binfo = self.parse_binder_item(chunk, line)
            parsed_binders.append(binfo)
            use_refined = False
            if binfo.refined_sym is not None:
                for callee in callees_in_body:
                    spec_p, _ = _specialize_text_params(callee)
                    if any(_is_refined_type_of(p.type, binfo.refined_sym, self.registry) for p in spec_p):
                        use_refined = True
                        break
            if binfo.refined_sym is not None and not use_refined:
                carrier = _pred_carrier_type(binfo.refined_sym)
                pred_fn = self.registry.ref_for_lean(binfo.refined_sym)
                env[binfo.var_name] = binfo.lean_var
                env[f"_ty_{binfo.var_name}"] = carrier
                env[f"_ty_{binfo.lean_var}"] = carrier
                type_binders.append(f"({binfo.lean_var} : {carrier})")
                hyp_name = f"{binfo.lean_var}Valid"
                hyp_prop = f"{pred_fn} {binfo.lean_var} = true"
                proof_binders.append(f"({hyp_name} : {hyp_prop})")
                hyps[f"_pred_{pred_fn}:{binfo.lean_var}"] = hyp_name
                hyps[f"_prop_{hyp_name}"] = hyp_prop
            elif binfo.pred_sym is not None and binfo.refined_sym is None:
                carrier = _pred_carrier_type(binfo.pred_sym)
                pred_fn = self.registry.ref_for_lean(binfo.pred_sym)
                env[binfo.var_name] = binfo.lean_var
                env[f"_ty_{binfo.var_name}"] = carrier
                env[f"_ty_{binfo.lean_var}"] = carrier
                type_binders.append(f"({binfo.lean_var} : {carrier})")
                hyp_name = f"{binfo.lean_var}Valid"
                hyp_prop = f"{pred_fn} {binfo.lean_var} = true"
                proof_binders.append(f"({hyp_name} : {hyp_prop})")
                hyps[f"_pred_{pred_fn}:{binfo.lean_var}"] = hyp_name
                hyps[f"_prop_{hyp_name}"] = hyp_prop
            elif binfo.grammar_sym is not None:
                g_fn = self.registry.ref_for_lean(binfo.grammar_sym)
                env[binfo.var_name] = binfo.lean_var
                env[f"_ty_{binfo.var_name}"] = "String"
                env[f"_ty_{binfo.lean_var}"] = "String"
                type_binders.append(f"({binfo.lean_var} : String)")
                hyp_name = f"{binfo.lean_var}Valid"
                if binfo.grammar_ctx_vars:
                    ctx_args = " ".join(env.get(cv, sanitize_ident(cv)) for cv in binfo.grammar_ctx_vars)
                    hyp_prop = f"{g_fn} {ctx_args} {binfo.lean_var}"
                    env[f"_gram_ctx_{binfo.grammar_sym.id}"] = ctx_args
                else:
                    hyp_prop = f"{g_fn} {binfo.lean_var}"
                proof_binders.append(f"({hyp_name} : {hyp_prop})")
                hyps[f"_gram_{g_fn}:{binfo.lean_var}"] = hyp_name
                hyps[f"_prop_{hyp_name}"] = hyp_prop
            else:
                env[binfo.var_name] = binfo.lean_var
                env[f"_ty_{binfo.var_name}"] = binfo.lean_type
                env[f"_ty_{binfo.lean_var}"] = binfo.lean_type
                type_binders.append(f"({binfo.lean_var} : {binfo.lean_type})")

        for h_idx, h_chunk in enumerate(hyp_chunks):
            h_prop = self.compile_prop(h_chunk, env, line, hyp_env=hyps)
            h_name = f"h{h_idx + 1}" if len(hyp_chunks) > 1 else "precondition"
            proof_binders.append(f"({h_name} : {h_prop})")
            hyps[f"_prop_{h_name}"] = h_prop
            # Record invariant hypotheses for `inv_clause_deps` projection (`P19`)
            m_inv = re.match(r"^([A-Za-z_][A-Za-z0-9_.']*)\s+([A-Za-z_][A-Za-z0-9_.']*)$", h_prop.strip())
            if m_inv:
                hyps[f"_inv_{m_inv.group(1)}:{m_inv.group(2)}"] = h_name
            m_opt_inv = re.match(r"^Option\.elim\s+([A-Za-z_][A-Za-z0-9_.']*)\s+True\s+([A-Za-z_][A-Za-z0-9_.']*)$", h_prop.strip())
            if m_opt_inv:
                hyps[f"_opt_inv_{m_opt_inv.group(2)}:{m_opt_inv.group(1)}"] = h_name

        sig_binders = type_binders + proof_binders
        if bullet_token_lists:
            compiled_bullets = [self.compile_prop(bt, env, line, hyp_env=hyps) for bt in bullet_token_lists]
            consequent = (
                compiled_bullets[0]
                if len(compiled_bullets) == 1
                else " ∧ ".join(f"({p})" for p in compiled_bullets)
            )
            if body_toks:
                lead_clean = _strip_outer_punctuation(body_toks)
                lead_plain = " ".join(t.val.lower() for t in lead_clean if t.kind == "text").strip()
                if re.match(r"^if\b", lead_plain):
                    cond_toks = list(lead_clean)
                    cond_toks[0] = Tok("text", re.sub(r"^if\b\s*", "", cond_toks[0].val, flags=re.I))
                    if cond_toks[-1].kind == "text":
                        cond_toks[-1] = Tok("text", re.sub(r",?\s*\bthen\s*$", "", cond_toks[-1].val, flags=re.I))
                    cond_prop = self.compile_prop(_strip_outer_punctuation(cond_toks), env, line, hyp_env=hyps)
                    body_prop = f"({cond_prop} → {consequent})"
                else:
                    raise CompileError(
                        f"Unsupported lead-in clause before bulleted theorem list: {tokens_to_str(lead_clean)!r}",
                        source=self.source,
                        line=line,
                    )
            else:
                body_prop = consequent
        else:
            body_prop = self.compile_prop(body_toks, env, line, hyp_env=hyps)
        signature = _unqualify_same_spec_manual(f"{' '.join(sig_binders)} : {body_prop}", self.registry, namespace)

        # Record `_WitnessRecord` if this theorem proves `.all <pred> = true` for a single arg
        if len(parsed_binders) == 1 and ".all " in body_prop and body_prop.endswith("= true"):
            b0 = parsed_binders[0]
            self.witnesses.append(
                _WitnessRecord(
                    theorem_name=name,
                    arg_type=env.get(f"_ty_{b0.var_name}", b0.lean_type),
                    prop_template=_normalize_prop_template(body_prop, b0.lean_var),
                )
            )

        return CompiledTheorem(
            name=name,
            lean_name=bs_lean.qualifyLeanName(name, namespace),
            signature=signature,
            line=line,
            source_kind="prose",
            anchor_id=anchor_id,
            prose=prose,
        )

    def _compile_whenever_preconditions(
        self,
        tokens: list[Tok],
        *,
        name: str,
        namespace: str | None,
        anchor_id: str,
        prose: str,
        line: int,
        bullet_token_lists: list[list[Tok]] | None = None,
    ) -> CompiledTheorem:
        """P19: `Whenever the preconditions of <algo> hold, let <var>result</var> be the result of running <algo> [with ...]; <prop>`."""
        comma_parts = _split_top_level_regex(tokens, re.compile(r",\s*"), maxsplit=1)
        if len(comma_parts) != 2 or not comma_parts[0] or not comma_parts[1]:
            raise CompileError(
                f"Expected `,` after `Whenever the preconditions of <algo> hold`: {tokens_to_str(tokens)}",
                source=self.source,
                line=line,
            )
        head_toks, tail_toks = comma_parts[0], comma_parts[1]
        algo_ref = next(
            (
                sym
                for t in head_toks
                if t.kind == "ref"
                and (sym := self.registry.resolve_token(t, line, required=False)) is not None
                and sym.kind in ("algorithm", "state-machine")
            ),
            None,
        )
        if algo_ref is None:
            raise CompileError(
                f"Expected an algorithm or state-machine reference in `Whenever the preconditions of ... hold`: {tokens_to_str(head_toks)}",
                source=self.source,
                line=line,
            )
        spec_params, ret_ty = _specialize_text_params(algo_ref)
        meta = algo_ref.unit_meta or {}
        if algo_ref.kind == "state-machine" and meta.get("has_inv_witness") is True:
            driver = str(meta.get("inv_driver_name") or meta.get("driver_base") or f"{algo_ref.local_name}With")
            bundle = str(meta.get("inv_bundle_name") or f"{driver}_Invariants")
            context_names = {p.name for p in algo_ref.context_params}
            ctx_p = [p for p in spec_params if p.name in context_names]
            non_ctx_p = [p for p in spec_params if p.name not in context_names]
            inv_pre_p: list[ParamSpec] = list(meta.get("inv_pre_params") or [])
            full_params = ctx_p + [ParamSpec(name="invariants", type=bundle)] + non_ctx_p + inv_pre_p
            fn_name = driver
        else:
            full_params = spec_params
            fn_name = self.registry.ref_for_lean(algo_ref)
        binders, arg_names = _binders_without_defaults(full_params)
        env: dict[str, str] = {}
        hyps: dict[str, str] = {}
        for param, clean_name in zip([p for p in full_params if not p.implicit and not p.instance], arg_names):
            env[param.name] = clean_name
            env[clean_name] = clean_name
            env[f"_ty_{param.name}"] = param.type
            env[f"_ty_{clean_name}"] = param.type
            if is_proof_param(param):
                hyps[f"_prop_{clean_name}"] = param.type
                m_inv = re.match(r"^([A-Za-z_][A-Za-z0-9_.']*)\s+([A-Za-z_][A-Za-z0-9_.']*)$", param.type.strip())
                if m_inv:
                    hyps[f"_inv_{m_inv.group(1)}:{m_inv.group(2)}"] = clean_name

        # If `tail_toks` starts with `let <var>result</var> be ...; <prop>`, bind `result` to the full call with `arg_names`
        semi_parts = _split_top_level_regex(tail_toks, re.compile(r";\s*"), maxsplit=1)
        if len(semi_parts) == 2 and semi_parts[0] and semi_parts[1]:
            let_head = semi_parts[0]
            res_var = next((t for t in let_head if t.kind == "var"), None)
            if res_var is not None:
                lean_res = sanitize_ident(res_var.val)
                fn_call = f"({fn_name} {' '.join(arg_names)})" if arg_names else fn_name
                env[res_var.val] = lean_res
                env[f"_ty_{res_var.val}"] = ret_ty
                env[f"_ty_{lean_res}"] = ret_ty
                if meta.get("primary_env_field"):
                    env[f"_sm_env_field_{res_var.val}"] = str(meta["primary_env_field"])
                    if meta.get("primary_env_type"):
                        env[f"_sm_env_type_{res_var.val}"] = str(meta["primary_env_type"])
                body_prop = self.compile_prop(semi_parts[1], env, line, hyp_env=hyps)
                signature = _unqualify_same_spec_manual(
                    f"{' '.join(binders)} : let {lean_res} := {fn_call}; {body_prop}",
                    self.registry,
                    namespace,
                )
                return CompiledTheorem(
                    name=name,
                    lean_name=bs_lean.qualifyLeanName(name, namespace),
                    signature=signature,
                    line=line,
                    source_kind="prose",
                    anchor_id=anchor_id,
                    prose=prose,
                )

        if bullet_token_lists:
            compiled_bullets = [self.compile_prop(bt, env, line, hyp_env=hyps) for bt in bullet_token_lists]
            body_prop = (
                compiled_bullets[0]
                if len(compiled_bullets) == 1
                else " ∧ ".join(f"({p})" for p in compiled_bullets)
            )
        else:
            body_prop = self.compile_prop(tail_toks, env, line, hyp_env=hyps)
        raw_sig = f"{' '.join(binders)} : {body_prop}" if binders else f": {body_prop}"
        signature = _unqualify_same_spec_manual(raw_sig, self.registry, namespace)
        return CompiledTheorem(
            name=name,
            lean_name=bs_lean.qualifyLeanName(name, namespace),
            signature=signature,
            line=line,
            source_kind="prose",
            anchor_id=anchor_id,
            prose=prose,
        )


def _validate_required_theorem_id(theorem_el: Element, *, source_name: str) -> str:
    """Validate that an opted-in `.theorem` container carries a non-empty, whitespace-free `id`."""
    raw_id = el_attr(theorem_el, "id")
    if raw_id is None or not raw_id.strip():
        raise CompileError(
            "Opted-in theorem element must have a non-empty 'id' attribute.",
            source=source_name,
            line=el_line(theorem_el),
        )
    if any(ch.isspace() for ch in raw_id):
        raise CompileError(
            f"Opted-in theorem element 'id' must not contain whitespace, got '{raw_id}'.",
            source=source_name,
            line=el_line(theorem_el),
        )
    return raw_id


def _check_no_descendant_lean_opt_in(
    theorem_el: Element,
    non_theorem_ignored: frozenset[str],
    *,
    source_name: str,
) -> None:
    """Reject Lean opt-in attributes on strict descendants of a `.theorem` block (one theorem per block)."""

    def walk(node: Element) -> None:
        for child in node.children:
            if not isinstance(child, Element):
                continue
            if el_has_attr(child, "data-lean-ignore") or is_ignored(child, non_theorem_ignored):
                continue
            if el_has_lean_attr(child):
                if child.tag == "var":
                    extra_attrs = [
                        attr_name
                        for attr_name in (child.attrs or {})
                        if (attr_name in ("data-lean", "lean") or attr_name.startswith(("data-lean-", "lean-")))
                        and attr_name not in ("data-lean-type", "lean-type", "data-lean-ignore", "lean-ignore")
                    ] + [
                        attr_name
                        for attr_name in (child.rareBs or {})
                        if (attr_name == "bs-lean" or attr_name.startswith("bs-lean-"))
                        and attr_name not in ("bs-lean-type", "bs-lean-ignore")
                    ]
                    if not extra_attrs:
                        walk(child)
                        continue
                raise CompileError(
                    "Lean opt-in attributes are not allowed on descendants of a `.theorem` block; "
                    "place them directly on the `.theorem` element (one theorem per block).",
                    source=source_name,
                    line=el_line(child) or el_line(theorem_el),
                )
            walk(child)

    walk(theorem_el)


def _strip_bullet_conjunction_tail(tokens: list[Tok]) -> list[Tok]:
    """Strip trailing `; and` / `, and` / punctuation from a bulleted conjunct `<li>`."""
    cleaned = _strip_outer_punctuation(tokens)
    if cleaned and cleaned[-1].kind == "text":
        trimmed = re.sub(r"\s*[;,]\s*and\s*$", "", cleaned[-1].val, flags=re.I).strip()
        if trimmed:
            cleaned[-1] = Tok("text", trimmed)
        else:
            cleaned.pop()
    return _strip_outer_punctuation(cleaned)


def _collect_single_div_item(
    div_el: Element,
    non_theorem_ignored: frozenset[str],
    *,
    source_name: str,
) -> tuple[Element, list[Element]]:
    """Return `(lead_el, bullet_els)` for a prose `<div class=theorem>` block.

    Accepts either a single `<p>` / `<li>` item, OR a single lead-in `<p>` ending in `:`
    followed immediately by a single `<ul>` of conjunct `<li>` clauses.
    """
    direct_blocks = [
        child
        for child in div_el.children
        if isinstance(child, Element)
        and not (el_has_attr(child, "data-lean-ignore") or is_ignored(child, non_theorem_ignored))
        and child.tag in ("p", "ul", "ol")
    ]
    if (
        len(direct_blocks) == 2
        and direct_blocks[0].tag == "p"
        and direct_blocks[1].tag == "ul"
        and clean_whitespace(el_text(direct_blocks[0], non_theorem_ignored)).endswith(":")
    ):
        bullet_lis = [
            child
            for child in direct_blocks[1].children
            if isinstance(child, Element)
            and child.tag == "li"
            and not (el_has_attr(child, "data-lean-ignore") or is_ignored(child, non_theorem_ignored))
        ]
        if not bullet_lis:
            raise CompileError(
                "Bulleted `<div class=theorem>` `<ul>` contains no non-ignored `<li>` items.",
                source=source_name,
                line=el_line(direct_blocks[1]) or el_line(div_el),
            )
        return direct_blocks[0], bullet_lis

    items: list[Element] = []

    def walk_list(list_el: Element) -> None:
        for child in list_el.children:
            if not isinstance(child, Element):
                continue
            if el_has_attr(child, "data-lean-ignore") or is_ignored(child, non_theorem_ignored):
                continue
            if child.tag == "li":
                items.append(child)
            elif child.tag in ("ul", "ol"):
                walk_list(child)

    for child in div_el.children:
        if not isinstance(child, Element):
            continue
        if el_has_attr(child, "data-lean-ignore") or is_ignored(child, non_theorem_ignored):
            continue
        if child.tag in ("ul", "ol"):
            walk_list(child)
        elif child.tag == "p":
            items.append(child)

    if not items:
        raise CompileError(
            "Opted-in `<div class=theorem>` contains no non-ignored `<p>` or `<li>` item.",
            source=source_name,
            line=el_line(div_el),
        )
    if len(items) > 1:
        raise CompileError(
            f"Opted-in `<div class=theorem>` must contain a single `<p>` or `<li>` item (found {len(items)}); "
            "split multiple theorems into separate `.theorem` blocks.",
            source=source_name,
            line=el_line(div_el),
        )
    return items[0], []


def _extract_theorem_prose(block_el: Element, non_theorem_ignored: frozenset[str]) -> str:
    """Extract normalized, Lean-doc-comment-safe prose from an enclosing theorem block element."""

    def render_inline(node: Element) -> str:
        parts: list[str] = []
        for child in node.children:
            if isinstance(child, str):
                parts.append(child)
                continue
            if not isinstance(child, Element):
                continue
            if el_has_attr(child, "data-lean-ignore") or is_ignored(child, non_theorem_ignored):
                continue
            if child.tag == "code":
                has_semantic_child = any(
                    isinstance(gc, Element) and gc.tag in ("a", "var")
                    for gc in child.children
                )
                if has_semantic_child:
                    parts.append(render_inline(child))
                else:
                    raw = clean_whitespace(el_text(child, non_theorem_ignored))
                    if "`" in raw:
                        parts.append(f"`` {raw} ``")
                    else:
                        parts.append(f"`{raw}`")
            elif child.tag in ("ul", "ol"):
                item_texts: list[str] = []
                for li in child.children:
                    if not isinstance(li, Element) or li.tag != "li":
                        continue
                    if el_has_attr(li, "data-lean-ignore") or is_ignored(li, non_theorem_ignored):
                        continue
                    li_text = clean_whitespace(render_inline(li))
                    if li_text:
                        item_texts.append(li_text)
                if item_texts:
                    joined_items = "; ".join(
                        item.rstrip(".;") if idx < len(item_texts) - 1 else item
                        for idx, item in enumerate(item_texts)
                    )
                    if parts and not parts[-1].endswith(" "):
                        parts.append(" ")
                    parts.append(joined_items)
            elif child.tag in ("p", "li", "div"):
                sub = clean_whitespace(render_inline(child))
                if sub:
                    if parts and not parts[-1].endswith(" "):
                        parts.append(" ")
                    parts.append(sub)
            else:
                parts.append(render_inline(child))
        return "".join(parts)

    text = clean_whitespace(render_inline(block_el))
    text = re.sub(r"\(\s+", "(", text)
    text = re.sub(r"\s+([.,;:!?)])", r"\1", text)
    while "/-" in text or "-/" in text:
        text = text.replace("/-", "/ -").replace("-/", "- /")
    return text


def compile_theorems(
    root: Element,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    *,
    source_name: str,
    namespace: str | None,
    theorem_class: str = "theorem",
) -> list[CompiledTheorem]:
    """Compile all explicitly opted-in `.theorem` blocks in `root` plus auto-emitted `Nonempty <driver>_Invariants` (`P19`)."""
    theorem_classes = frozenset({"theorem", theorem_class.lower()})
    non_theorem_ignored = ignored_classes - theorem_classes
    theorem_els = collect_opted_in_theorems(root, ignored_classes, theorem_class=theorem_class)
    all_theorems: list[CompiledTheorem] = []
    witnesses: list[_WitnessRecord] = []
    prop_compiler = PropCompiler(registry, source_name, witnesses=witnesses)
    seen_names: dict[str, int] = {}

    for theorem_el in theorem_els:
        container_id = _validate_required_theorem_id(theorem_el, source_name=source_name)
        _check_no_descendant_lean_opt_in(theorem_el, non_theorem_ignored, source_name=source_name)
        line = el_line(theorem_el)
        raw_name = (el_attr(theorem_el, "bs-lean-name") or "").strip()
        explicit_name = _strip_namespace_prefix(raw_name, namespace) if raw_name else None
        raw_signature = el_attr(theorem_el, "bs-lean-signature")
        block_prose = _extract_theorem_prose(theorem_el, non_theorem_ignored)

        if raw_signature is not None:
            if not explicit_name:
                raise CompileError(
                    "Theorem block with `lean-signature` requires a `lean-name` attribute.",
                    source=source_name,
                    line=line,
                )
            signature = normalize_theorem_signature(raw_signature, source_name=source_name, line=line)
            theorem = CompiledTheorem(
                name=explicit_name,
                lean_name=bs_lean.qualifyLeanName(explicit_name, namespace),
                signature=signature,
                line=line,
                source_kind="signature",
                anchor_id=container_id,
                prose=block_prose,
            )
        else:
            if theorem_el.tag == "div":
                target_el, bullet_els = _collect_single_div_item(
                    theorem_el, non_theorem_ignored, source_name=source_name
                )
            else:
                target_el, bullet_els = theorem_el, []
            tokens = tokenize_inline(target_el, non_theorem_ignored)
            sentences = _split_sentences(tokens)
            if not sentences:
                raise CompileError(
                    "Opted-in theorem block contains no compilable prose or `lean-signature`.",
                    source=source_name,
                    line=line,
                )
            if len(sentences) != 1:
                raise CompileError(
                    f"Opted-in `.theorem` block must contain a single sentence (found {len(sentences)}); "
                    "split multiple theorems into separate `.theorem` blocks or annotate with `lean-name` + `lean-signature`.",
                    source=source_name,
                    line=line,
                )
            bullet_token_lists: list[list[Tok]] | None = None
            if bullet_els:
                bullet_token_lists = []
                for bullet_el in bullet_els:
                    b_toks = _strip_bullet_conjunction_tail(tokenize_inline(bullet_el, non_theorem_ignored))
                    if not b_toks:
                        raise CompileError(
                            "Bulleted `<div class=theorem>` contains an empty `<li>` clause.",
                            source=source_name,
                            line=el_line(bullet_el) or line,
                        )
                    bullet_token_lists.append(b_toks)
            theorem = prop_compiler.compile_theorem_sentence(
                sentences[0],
                namespace=namespace,
                explicit_name=explicit_name,
                anchor_id=container_id,
                prose=block_prose,
                line=line,
                bullet_token_lists=bullet_token_lists,
            )

        if theorem.name in seen_names:
            raise CompileError(
                f"Duplicate compiled theorem name '{theorem.name}' (previously defined at line {seen_names[theorem.name]}).",
                source=source_name,
                line=theorem.line,
            )
        seen_names[theorem.name] = theorem.line
        all_theorems.append(theorem)

    # P19: Auto-emit `Nonempty <driver>_Invariants` for every compiled state machine with `has_inv_witness=True`
    id_lines: dict[str, int] = {}
    for el in root.iterElements():
        el_id = el.get("id")
        if el_id and el_id not in id_lines:
            id_lines[el_id] = el_line(el)

    for sym in registry.local_symbols.values():
        meta = sym.unit_meta or {}
        if sym.kind == "state-machine" and meta.get("has_inv_witness") is True:
            driver = str(meta.get("inv_driver_name") or meta.get("driver_base") or f"{sym.local_name}With")
            auto_name = f"{driver}_state_assertions_hold"
            if auto_name not in seen_names:
                sym_line = id_lines.get(sym.id, 0)
                seen_names[auto_name] = sym_line
                all_theorems.append(
                    CompiledTheorem(
                        name=auto_name,
                        lean_name=bs_lean.qualifyLeanName(auto_name, namespace),
                        signature=f": Nonempty {driver}_Invariants",
                        line=sym_line,
                        source_kind="auto",
                        anchor_id=sym.id,
                        prose=f"All state-machine invariant assertions for `{driver}` are satisfiable.",
                    )
                )

    return all_theorems


def render_challenge_lean(
    theorems: Sequence[CompiledTheorem],
    *,
    namespace: str,
    source_name: str,
    spec_module: str | None = None,
) -> str:
    """Render `<Namespace>/Challenge.lean` containing `public theorem ... := by sorry` obligations."""
    import_module = spec_module or f"{namespace}.Spec"
    lines: list[str] = [
        "module",
        "",
        f"public import {import_module}",
        "",
        "/-!",
        "AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.",
        f"Compiled mechanically by `bikeshed2lean.py` from `{source_name}`.",
        "-/",
        "",
        "-- Challenge files intentionally carry `sorry` proof obligations checked by `lake comparator`;",
        "-- silence only `warn.sorry` so package-level `warningAsError = true` still catches other warnings.",
        "set_option warn.sorry false",
        "",
        f"namespace {namespace}",
        "",
        "public section",
        "",
    ]
    for theorem in theorems:
        provenance = f"Compiled from `{source_name}`:L{theorem.line} (`#{theorem.anchor_id}`)."
        if not theorem.prose:
            lines.append(f"/-- {provenance} -/")
        elif len(theorem.prose) <= 96:
            lines.append(f"/-- {theorem.prose}")
            lines.append(f"{provenance} -/")
        else:
            wrapped = textwrap.fill(
                theorem.prose,
                width=96,
                break_long_words=False,
                break_on_hyphens=False,
            )
            lines.append("/--")
            lines.append(wrapped)
            lines.append("")
            lines.append(provenance)
            lines.append("-/")
        lines.append(f"public theorem {theorem.name} {theorem.signature} := by")
        lines.append("  sorry")
        lines.append("")
    lines.append("end")
    lines.append("")
    lines.append(f"end {namespace}")
    return "\n".join(lines).rstrip() + "\n"


def build_comparator_config(
    theorems: Sequence[CompiledTheorem],
    *,
    namespace: str,
    permitted_axioms: Sequence[str] = DEFAULT_PERMITTED_AXIOMS,
) -> dict[str, Any]:
    """Build a `Lake.Check.Config` JSON dictionary for `lake comparator`."""
    return {
        "challenge_module": f"{namespace}.Challenge",
        "solution_module": f"{namespace}.Solution",
        "theorem_names": [theorem.lean_name for theorem in theorems],
        "permitted_axioms": list(permitted_axioms),
    }
