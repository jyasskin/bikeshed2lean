"""Spec-agnostic compilation of opted-in `.theorem` blocks to Lean 4 `Challenge.lean` and `comparator.json`."""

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
    clean_ws,
    collect_opted_in_theorems,
    el_attr,
    el_has_attr,
    el_has_lean_attr,
    el_line,
    el_text,
    is_ignored,
    tokenize_inline,
)
from .symbols import (
    ParamSpec,
    Symbol,
    SymbolRegistry,
    explicit_params,
    extract_text_typeclasses,
    is_proof_param,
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
    source_kind: str  # "prose" or "signature"
    anchor_id: str
    prose: str


@dataclass
class _ProseContext:
    last_input_sym: Symbol | None = None
    last_parser_sym: Symbol | None = None


@dataclass
class _WitnessRecord:
    thm_name: str
    arg_ty: str
    prop_template: str


def _lower_first(name: str) -> str:
    if not name:
        return name
    return name[0].lower() + name[1:]


def _pred_noun_camel(sym: Symbol) -> str:
    """Derive a lowerCamelCase noun phrase from a predicate/set symbol (e.g. 'digit rune' -> 'digitRune')."""
    if sym.link_texts:
        primary = sym.link_texts[0].strip()
        if primary.lower().startswith("is ") and len(primary) > 3:
            primary = primary[3:].strip()
        derived = bs_lean.deriveLeanName(primary, "const")
        if derived and derived != "unnamed":
            return derived
    stem = sym.local_name
    if stem.startswith("is") and len(stem) > 2 and stem[2].isupper():
        stem = stem[2:]
    m_lead = re.match(r"^([A-Z]+)([A-Z][a-z].*)$", stem)
    if m_lead:
        return m_lead.group(1).lower() + m_lead.group(2)
    if stem.isupper():
        return stem.lower()
    return _lower_first(stem)


def _pluralize_noun(noun: str) -> str:
    return noun if noun.endswith("s") else f"{noun}s"


def _var_for_type(ty: str) -> str:
    leaf = ty.strip().split(".")[-1]
    if leaf == "String":
        return "input"
    if leaf == "Char":
        return "char"
    if leaf == "UInt8":
        return "byte"
    if leaf == "Nat":
        return "count"
    return "value"


def _strip_namespace_prefix(name: str, namespace: str | None) -> str:
    s = name.strip()
    if namespace and s.startswith(namespace + "."):
        return s[len(namespace) + 1 :]
    return s


def _normalize_whitespace_outside_literals(sig: str) -> str:
    """Collapse newlines/runs of whitespace outside string/char literals into single spaces."""
    out: list[str] = []
    i = 0
    n = len(sig)
    in_space = False
    while i < n:
        ch = sig[i]
        if ch == '"':
            if in_space and out:
                out.append(" ")
            in_space = False
            out.append(ch)
            i += 1
            while i < n:
                out.append(sig[i])
                if sig[i] == "\\" and i + 1 < n:
                    i += 1
                    out.append(sig[i])
                    i += 1
                    continue
                if sig[i] == '"':
                    i += 1
                    break
                i += 1
            continue
        if ch == "'" and (i == 0 or not (sig[i - 1].isalnum() or sig[i - 1] in ("_", "'"))):
            j = i + 1
            if j < n and sig[j] == "\\":
                j += 2
                while j < n and sig[j] != "'" and not sig[j].isspace():
                    j += 1
            elif j < n and sig[j] != "'":
                j += 1
            if j < n and sig[j] == "'":
                if in_space and out:
                    out.append(" ")
                in_space = False
                out.append(sig[i : j + 1])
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


def _has_leading_binders_and_colon(sig: str) -> bool:
    """Return True if `sig` begins with one or more balanced binder groups followed by `:`."""
    n = len(sig)
    i = 0
    groups = 0
    close_for = {"(": ")", "[": "]", "{": "}"}
    while i < n:
        while i < n and sig[i].isspace():
            i += 1
        if i >= n:
            return False
        if sig[i] == ":":
            return groups > 0
        if sig[i] not in close_for:
            return False
        open_ch = sig[i]
        close_ch = close_for[open_ch]
        depth = 0
        j = i
        while j < n:
            ch = sig[j]
            if ch == '"':
                j += 1
                while j < n:
                    if sig[j] == "\\" and j + 1 < n:
                        j += 2
                        continue
                    if sig[j] == '"':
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


def normalize_theorem_signature(raw_sig: str, *, source_name: str, line: int) -> str:
    """Validate and normalize an explicit `lean-signature` into `<binders> : <prop>` or `: <prop>`."""
    err = bs_lean.validateLeanSignature(raw_sig)
    if err is not None:
        raise CompileError(err, source=source_name, line=line)
    sig = _normalize_whitespace_outside_literals(raw_sig)
    if sig.startswith(":"):
        return sig
    if _has_leading_binders_and_colon(sig):
        return sig
    return f": {sig}"


def _specialize_text_params(sym: Symbol) -> tuple[list[ParamSpec], str]:
    """Instantiate `[StringLike S C]` -> `(String, Char)` and `[CharLike C]` -> `Char` on `sym`."""
    sl_map, cl_set = extract_text_typeclasses(sym.params)
    subst: dict[str, str] = {}
    for s_var, c_var in sl_map.items():
        subst[s_var] = "String"
        subst[c_var] = "Char"
    for c_var in cl_set:
        subst.setdefault(c_var, "Char")

    def apply_subst(ty: str) -> str:
        out = ty
        for k, v in subst.items():
            out = re.sub(rf"\b{re.escape(k)}\b", v, out)
        return out

    spec_params: list[ParamSpec] = []
    for p in explicit_params(sym.params):
        spec_params.append(
            ParamSpec(
                name=p.name,
                type=apply_subst(p.type),
                default=p.default,
                optional=p.optional,
            )
        )
    return spec_params, apply_subst(sym.return_type)


def _pred_carrier_type(pred_sym: Symbol) -> str:
    """Infer the unrefined carrier Lean type of a predicate or set symbol."""
    if pred_sym.refined_base:
        return pred_sym.refined_base
    spec_ps, _ = _specialize_text_params(pred_sym)
    for p in spec_ps:
        if not is_proof_param(p) and p.type:
            return p.type
    if pred_sym.value_type and not pred_sym.refined_type:
        return pred_sym.value_type
    return "String"


def _is_refined_type_of(ty: str, pred_sym: Symbol, reg: SymbolRegistry) -> bool:
    """Return True if Lean type `ty` is the refinement struct generated for `pred_sym`."""
    if not pred_sym.refined_type:
        return False
    cand = reg.find_refined_type(ty)
    return cand is not None and cand.lean_name == pred_sym.lean_name


def _needs_val_unwrap(expr_ty: str, pred_sym: Symbol, reg: SymbolRegistry) -> bool:
    """Return True if `expr_ty` is a refinement struct whose `.val` matches `pred_sym`'s carrier."""
    if not expr_ty:
        return False
    ref_sym = reg.find_refined_type(expr_ty)
    if ref_sym is None:
        return False
    carrier = _pred_carrier_type(pred_sym)
    ref_carrier = _pred_carrier_type(ref_sym)
    return carrier == ref_carrier


def _normalize_prop_template(prop: str, var_name: str) -> str:
    """Normalize a single-variable proposition for structural witness lookup."""
    s = re.sub(rf"\b{re.escape(var_name)}\b", "_ARG_", prop)
    return re.sub(r"\s+", " ", s).strip()


def _split_sentences(toks: list[Tok]) -> list[list[Tok]]:
    """Split flattened inline tokens into sentences at top-level (depth 0) periods."""
    sentences: list[list[Tok]] = []
    cur: list[Tok] = []
    paren_depth = 0

    for tok in toks:
        if tok.kind != "text":
            cur.append(tok)
            continue
        text = tok.val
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
                    seg = text[start:i].strip()
                    if seg:
                        cur.append(Tok("text", seg))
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


def _tag_sentence(
    toks: list[Tok],
    reg: SymbolRegistry,
    line: int,
) -> tuple[str, list[tuple[Tok, Symbol | None]], list[str]]:
    """Convert `toks` into placeholder-tagged text (`@R0@`, `@V0@`) plus lookup tables."""
    parts: list[str] = []
    refs: list[tuple[Tok, Symbol | None]] = []
    vars_list: list[str] = []
    for tok in toks:
        if tok.kind == "ref":
            idx = len(refs)
            sym = reg.resolve_tok(tok, line, required=False)
            refs.append((tok, sym))
            parts.append(f"@R{idx}@")
        elif tok.kind == "var":
            idx = len(vars_list)
            vars_list.append(tok.val)
            parts.append(f"@V{idx}@")
        elif tok.kind == "code":
            parts.append(f"`{tok.val}`")
        else:
            parts.append(tok.val)
    text = re.sub(r"\s+", " ", " ".join(parts)).strip()
    # Normalize spaces before punctuation (e.g. `@R0@ ,` -> `@R0@,`).
    text = re.sub(r"\s+([,.;:)])", r"\1", text)
    text = re.sub(r"\(\s+", "(", text)
    # Strip trailing sentence/clause punctuation and leading discourse connectors.
    text = text.rstrip(".,;").strip()
    text = re.sub(
        r"^(?:furthermore|moreover|additionally|in addition|also)\s*,?\s+",
        "",
        text,
        flags=re.IGNORECASE,
    )
    return text, refs, vars_list


def _require_ref(
    refs: list[tuple[Tok, Symbol | None]],
    idx: int,
    *,
    role: str,
    source_name: str,
    line: int,
) -> Symbol:
    tok, sym = refs[idx]
    if sym is None:
        raise CompileError(
            f"Unresolved {role} link '{tok.val}' (href='{tok.href}') inside opted-in theorem.",
            source=source_name,
            line=line,
        )
    return sym


def _require_predicate(sym: Symbol, *, source_name: str, line: int) -> None:
    if sym.kind not in ("predicate", "set"):
        raise CompileError(
            f"Theorem expected a predicate/set symbol, but '{sym.lean_name}' has kind '{sym.kind}'.",
            source=source_name,
            line=line,
        )


def _require_callable(sym: Symbol, *, source_name: str, line: int) -> None:
    if sym.kind not in ("algorithm", "state-machine", "predicate", "set", "lookup-table"):
        raise CompileError(
            f"Theorem expected a callable symbol, but '{sym.lean_name}' has kind '{sym.kind}'.",
            source=source_name,
            line=line,
        )


def _clean_binder_name(name: str) -> str:
    cleaned = name.lstrip("_")
    return cleaned or "precondition"


def _binders_without_defaults(params: Sequence[ParamSpec]) -> tuple[list[str], list[str]]:
    """Render explicit binders without defaults, stripping leading `_` and updating dependent type refs."""
    renames: dict[str, str] = {}
    binders: list[str] = []
    arg_names: list[str] = []
    for p in params:
        if p.implicit or p.instance:
            continue
        nm = _clean_binder_name(p.name)
        ty = p.type
        for old_nm, new_nm in renames.items():
            ty = re.sub(rf"\b{re.escape(old_nm)}\b", new_nm, ty)
        if nm != p.name:
            renames[p.name] = nm
        binders.append(f"({nm} : {ty})")
        arg_names.append(nm)
    return binders, arg_names


# Pattern 1: Subtype containment (`Every <a>A</a> is a(n) <a>B</a>`)
_RE_SUBTYPE = re.compile(
    r"^every\s+@R(\d+)@\s+is\s+(?:also\s+)?(?:an?\s+)?@R(\d+)@$",
    re.IGNORECASE,
)

# Pattern 2: Input-refinement return preservation (`Applying <a>f1</a>, ... to a(n)/any <a>A</a> ... returns ...`)
_RE_APPLYING = re.compile(
    r"^applying\s+(?P<fns>@R\d+@(?:(?:\s*,\s*|\s*,?\s+(?:or|and)\s+)@R\d+@)*)\s+"
    r"to\s+(?:an?|any)\s+@R(?P<in_r>\d+)@"
    r"(?:\s+on\s+any\s+(?:[A-Za-z-]+\s+)?@R(?P<extra_r>\d+)@)?\s+"
    r"returns\s+(?P<ret>.+)$",
    re.IGNORECASE,
)
_RE_RET_ALL = re.compile(
    r"^(?:an?\s+)?@R(\d+)@\s+whose\s+(?:@R\d+@|[A-Za-z]+)\s+(?:are|is)\s+all\s+@R(\d+)@$",
    re.IGNORECASE,
)
_RE_RET_LIST = re.compile(
    r"^(?:an?\s+)?(?:@R(\d+)@|list)\s+of\s+@R(\d+)@s?$",
    re.IGNORECASE,
)
_RE_RET_PRED = re.compile(r"^(?:an?\s+)?@R(\d+)@$", re.IGNORECASE)

# Pattern 3a: Precondition-guarded return preservation
_RE_PRECOND = re.compile(
    r"^whenever\s+the\s+precondition\s+of\s+@R(?P<fn_r>\d+)@\s+holds"
    r"(?:\s*\((?:[^()]*|\([^()]*\))*\))?\s*,\s*"
    r"(?:the\s+result\s+is\s+always|@R\d+@\s+always\s+returns?)\s+"
    r"(?:an?\s+)?@R(?P<ret_r>\d+)@$",
    re.IGNORECASE,
)

# Pattern 3b: Unconditional return preservation
_RE_ALWAYS_RETURNS = re.compile(
    r"^(?:for\s+any\s+@R\d+@\s*,\s*)?(?:both\s+)?the\s+"
    r"(?P<fns>@R\d+@(?:(?:\s*,\s*|\s*,?\s+and\s+)(?:the\s+)?@R\d+@)*)\s+"
    r"always\s+returns?\s+(?:an?\s+)?@R(?P<ret_r>\d+)@$",
    re.IGNORECASE,
)

# Pattern 4a: Mutual inverses
_RE_MUTUAL_INV = re.compile(
    r"^@R(\d+)@\s+and\s+@R(\d+)@\s+are\s+mutual\s+inverses(?:\s+between\s+.+|\s*:\s*.+)?$",
    re.IGNORECASE,
)

# Pattern 4b: Single-direction left inverse
_RE_LEFT_INV_A = re.compile(
    r"^@R(\d+)@\s+is\s+a\s+left\s+inverse\s+of\s+@R(\d+)@(?:\s+on\s+(?:any|all)\s+.+)?$",
    re.IGNORECASE,
)
_RE_LEFT_INV_B = re.compile(
    r"^@R(\d+)@\s+the\s+@R(\d+)@\s+of\s+(?:any|an?)\s+@R\d+@\s+returns\s+that\s+@R\d+@$",
    re.IGNORECASE,
)
_RE_LEFT_INV_C = re.compile(
    r"^(?:for\s+any\s+[^,]*?@V(?P<v0>\d+)@(?:\s*\((?:[^()]*|\([^()]*\))*\))?\s*,\s*)?"
    r"@R(?P<outer>\d+)@\s+applied\s+to\s+the\s+result\s+of\s+@R(?P<inner>\d+)@\s+"
    r"on\s+@V(?P<v1>\d+)@\s+returns\s+@V(?P<v2>\d+)@$",
    re.IGNORECASE,
)

# Pattern 5: Zero-error grammar equivalence
_RE_ZERO_ERROR_EQUIV = re.compile(
    r"^(?:for\s+any\s+@R(?P<in_r>\d+)@\s*,\s*)?"
    r"(?:running\s+)?(?:the\s+@R(?P<parser_r>\d+)@|it)"
    r"(?P<flags>(?:\s+with\s+(?:@V\d+@|`[^`]+`|[A-Za-z_][A-Za-z0-9_']*)\s+set\s+to\s+(?:true|false))*)?\s+"
    r"succeeds\s+with\s+no\s+(?:@R\d+@|(?:[A-Za-z-]+\s+)?errors?)\s+"
    r"if\s+and\s+only\s+if\s+the\s+input\s+is\s+"
    r"(?P<empty>the\s+empty\s+string\s+or\s+)?(?:an?\s+)?@R(?P<gram_r>\d+)@"
    r"(?P<unique>(?:\s*,?\s*\(?\s*and\s+every\s+(?:non-empty\s+)?such\s+input\s+has\s+a\s+unique\s+(?:grammar\s+)?derivation\s*\)?)?)$",
    re.IGNORECASE,
)
_RE_FLAG_BINDING = re.compile(
    r"with\s+(?:@V(?P<v>\d+)@|`(?P<code>[^`]+)`|(?P<word>[A-Za-z_][A-Za-z0-9_']*))\s+set\s+to\s+(?P<val>true|false)",
    re.IGNORECASE,
)


def _match_param_name(raw: str, params: Sequence[ParamSpec]) -> ParamSpec | None:
    norm = re.sub(r"[^a-z0-9]", "", raw.lower())
    for p in params:
        if p.name.lower() == raw.lower() or re.sub(r"[^a-z0-9]", "", p.name.lower()) == norm:
            return p
    return None


def _compile_prose_sentence(
    toks: list[Tok],
    reg: SymbolRegistry,
    *,
    source_name: str,
    line: int,
    namespace: str | None,
    explicit_name: str | None,
    prose_ctx: _ProseContext,
    witnesses: list[_WitnessRecord],
    anchor_id: str,
    prose: str,
) -> list[CompiledTheorem]:
    tagged, refs, vars_list = _tag_sentence(toks, reg, line)
    if not tagged:
        return []

    def make_thm(local_name: str, sig: str, *, witness: _WitnessRecord | None = None) -> CompiledTheorem:
        if witness is not None:
            witnesses.append(witness)
        return CompiledTheorem(
            name=local_name,
            lean_name=bs_lean.qualifyLeanName(local_name, namespace),
            signature=sig,
            line=line,
            source_kind="prose",
            anchor_id=anchor_id,
            prose=prose,
        )

    # Pattern 1: Subtype containment (`Every <a>A</a> is an <a>B</a>`)
    m_sub = _RE_SUBTYPE.match(tagged)
    if m_sub:
        sym_a = _require_ref(refs, int(m_sub.group(1)), role="source predicate", source_name=source_name, line=line)
        sym_b = _require_ref(refs, int(m_sub.group(2)), role="target predicate", source_name=source_name, line=line)
        _require_predicate(sym_a, source_name=source_name, line=line)
        _require_predicate(sym_b, source_name=source_name, line=line)
        carrier = _pred_carrier_type(sym_a)
        v = _var_for_type(carrier)
        pa = reg.ref_for_lean(sym_a)
        pb = reg.ref_for_lean(sym_b)
        name = explicit_name or f"{_pred_noun_camel(sym_a)}_is_{_pred_noun_camel(sym_b)}"
        sig = f"({v} : {carrier}) (inputValid : {pa} {v} = true) : {pb} {v} = true"
        return [make_thm(name, sig)]

    # Pattern 2: `Applying <a>f1</a>, ... to an <a>A</a> [on any <a>D</a>] returns ...`
    m_app = _RE_APPLYING.match(tagged)
    if m_app:
        fn_idxs = [int(x) for x in re.findall(r"@R(\d+)@", m_app.group("fns"))]
        fn_syms = [
            _require_ref(refs, idx, role="function", source_name=source_name, line=line)
            for idx in fn_idxs
        ]
        for fs in fn_syms:
            _require_callable(fs, source_name=source_name, line=line)
        in_sym = _require_ref(refs, int(m_app.group("in_r")), role="input predicate", source_name=source_name, line=line)
        _require_predicate(in_sym, source_name=source_name, line=line)
        if explicit_name and len(fn_syms) > 1:
            raise CompileError(
                "Explicit `lean-name` cannot be applied to a prose theorem that emits multiple Lean theorems; "
                "omit `lean-name` or split into separate annotated items.",
                source=source_name,
                line=line,
            )
        ret_str = m_app.group("ret").strip()
        in_pred_ref = reg.ref_for_lean(in_sym)
        in_carrier = _pred_carrier_type(in_sym)
        out_thms: list[CompiledTheorem] = []

        # Sub-pattern 2a: `returns a <a>S</a> whose <a>elems</a> are all <a>P</a>`
        m_all = _RE_RET_ALL.match(ret_str)
        if m_all:
            elem_pred = _require_ref(refs, int(m_all.group(2)), role="element predicate", source_name=source_name, line=line)
            _require_predicate(elem_pred, source_name=source_name, line=line)
            elem_pred_ref = reg.ref_for_lean(elem_pred)
            for fn_sym in fn_syms:
                spec_ps, ret_ty = _specialize_text_params(fn_sym)
                data_ps = [p for p in spec_ps if not is_proof_param(p)]
                if not data_ps:
                    raise CompileError(
                        f"Function '{fn_sym.lean_name}' has no explicit input parameters.",
                        source=source_name,
                        line=line,
                    )
                p0_ty = data_ps[0].type or in_carrier
                v = _var_for_type(p0_ty) if not _is_refined_type_of(p0_ty, in_sym, reg) else _var_for_type(in_carrier)
                fn_ref = reg.ref_for_lean(fn_sym)
                call_expr = f"{fn_ref} {v}"
                seq_call = (
                    f"(Bikeshed2Lean.SeqLike.toList ({call_expr}))"
                    if seq_like_elem_type(ret_ty, reg) is not None
                    else f"({call_expr})"
                )
                name = explicit_name or f"{fn_sym.local_name}_returns_{_pluralize_noun(_pred_noun_camel(elem_pred))}"
                if _is_refined_type_of(p0_ty, in_sym, reg):
                    prop = f"{seq_call}.all {elem_pred_ref} = true"
                    sig = f"({v} : {p0_ty}) : {prop}"
                    wit = _WitnessRecord(name, p0_ty, _normalize_prop_template(prop, v))
                    out_thms.append(make_thm(name, sig, witness=wit))
                else:
                    prop = f"{seq_call}.all {elem_pred_ref} = true"
                    sig = f"({v} : {p0_ty}) (inputValid : {in_pred_ref} {v} = true) : {prop}"
                    out_thms.append(make_thm(name, sig))
            return out_thms

        # Sub-pattern 2b: `returns a [<a>list</a>] of <a>B</a>s`
        m_list = _RE_RET_LIST.match(ret_str)
        if m_list:
            ret_pred = _require_ref(refs, int(m_list.group(2)), role="result element predicate", source_name=source_name, line=line)
            _require_predicate(ret_pred, source_name=source_name, line=line)
            ret_pred_ref = reg.ref_for_lean(ret_pred)
            for fn_sym in fn_syms:
                spec_ps, ret_ty = _specialize_text_params(fn_sym)
                data_ps = [p for p in spec_ps if not is_proof_param(p)]
                if not data_ps:
                    raise CompileError(
                        f"Function '{fn_sym.lean_name}' has no explicit input parameters.",
                        source=source_name,
                        line=line,
                    )
                p0_ty = data_ps[0].type or in_carrier
                v0 = _var_for_type(in_carrier)
                binders = [f"({v0} : {p0_ty})"]
                call_args = [v0]
                if len(data_ps) >= 2:
                    p1 = data_ps[1]
                    p1_ty = p1.type or "Char"
                    v1 = "delimiter" if p1_ty == "Char" else _clean_binder_name(p1.name)
                    if v1 == v0:
                        v1 = f"{v1}2"
                    binders.append(f"({v1} : {p1_ty})")
                    call_args.append(v1)
                if not _is_refined_type_of(p0_ty, in_sym, reg):
                    binders.append(f"(inputValid : {in_pred_ref} {v0} = true)")
                fn_ref = reg.ref_for_lean(fn_sym)
                call_expr = f"{fn_ref} {' '.join(call_args)}"
                elem_ty = ret_ty[5:].strip() if ret_ty.startswith("List ") else ""
                item_expr = "item.val" if _needs_val_unwrap(elem_ty, ret_pred, reg) else "item"
                name = explicit_name or (
                    f"{fn_sym.local_name}_preserves_{_pred_noun_camel(in_sym)}"
                    if ret_pred.id == in_sym.id
                    else f"{fn_sym.local_name}_returns_{_pluralize_noun(_pred_noun_camel(ret_pred))}"
                )
                sig = f"{' '.join(binders)} : ∀ item ∈ {call_expr}, {ret_pred_ref} {item_expr} = true"
                out_thms.append(make_thm(name, sig))
            return out_thms

        # Sub-pattern 2c: `returns a(n) <a>B</a>`
        m_pred = _RE_RET_PRED.match(ret_str)
        if m_pred:
            ret_pred = _require_ref(refs, int(m_pred.group(1)), role="result predicate", source_name=source_name, line=line)
            _require_predicate(ret_pred, source_name=source_name, line=line)
            ret_pred_ref = reg.ref_for_lean(ret_pred)
            for fn_sym in fn_syms:
                spec_ps, ret_ty = _specialize_text_params(fn_sym)
                data_ps = [p for p in spec_ps if not is_proof_param(p)]
                if not data_ps:
                    raise CompileError(
                        f"Function '{fn_sym.lean_name}' has no explicit input parameters.",
                        source=source_name,
                        line=line,
                    )
                p0_ty = data_ps[0].type or in_carrier
                v0 = _var_for_type(in_carrier)
                binders = [f"({v0} : {p0_ty})"]
                call_args = [v0]
                for extra_p in data_ps[1:]:
                    if extra_p.default is not None:
                        continue
                    enm = _clean_binder_name(extra_p.name)
                    if enm == v0:
                        enm = f"{enm}2"
                    binders.append(f"({enm} : {extra_p.type})")
                    call_args.append(enm)
                if not _is_refined_type_of(p0_ty, in_sym, reg):
                    binders.append(f"(inputValid : {in_pred_ref} {v0} = true)")
                fn_ref = reg.ref_for_lean(fn_sym)
                call_expr = f"{fn_ref} {' '.join(call_args)}"
                target = f"({call_expr}).val" if _needs_val_unwrap(ret_ty, ret_pred, reg) else f"({call_expr})"
                name = explicit_name or (
                    f"{fn_sym.local_name}_preserves_{_pred_noun_camel(in_sym)}"
                    if ret_pred.id == in_sym.id
                    else f"{fn_sym.local_name}_returns_{_pred_noun_camel(ret_pred)}"
                )
                sig = f"{' '.join(binders)} : {ret_pred_ref} {target} = true"
                out_thms.append(make_thm(name, sig))
            return out_thms

    # Pattern 3a: Precondition-guarded return preservation
    m_pre = _RE_PRECOND.match(tagged)
    if m_pre:
        fn_sym = _require_ref(refs, int(m_pre.group("fn_r")), role="function", source_name=source_name, line=line)
        ret_pred = _require_ref(refs, int(m_pre.group("ret_r")), role="result predicate", source_name=source_name, line=line)
        _require_callable(fn_sym, source_name=source_name, line=line)
        _require_predicate(ret_pred, source_name=source_name, line=line)
        spec_ps, ret_ty = _specialize_text_params(fn_sym)
        binders, arg_names = _binders_without_defaults(spec_ps)
        fn_ref = reg.ref_for_lean(fn_sym)
        ret_pred_ref = reg.ref_for_lean(ret_pred)
        call_expr = f"{fn_ref} {' '.join(arg_names)}" if arg_names else fn_ref
        target = f"({call_expr}).val" if _needs_val_unwrap(ret_ty, ret_pred, reg) else f"({call_expr})"
        name = explicit_name or f"{fn_sym.local_name}_returns_{_pred_noun_camel(ret_pred)}"
        binder_str = " ".join(binders)
        sig = (f"{binder_str} : " if binder_str else ": ") + f"{ret_pred_ref} {target} = true"
        return [make_thm(name, sig)]

    # Pattern 3b: Unconditional return preservation (`The <a>f1</a>, ... always return a(n) <a>B</a>`)
    m_alw = _RE_ALWAYS_RETURNS.match(tagged)
    if m_alw:
        fn_idxs = [int(x) for x in re.findall(r"@R(\d+)@", m_alw.group("fns"))]
        fn_syms = [
            _require_ref(refs, idx, role="function", source_name=source_name, line=line)
            for idx in fn_idxs
        ]
        for fs in fn_syms:
            _require_callable(fs, source_name=source_name, line=line)
        ret_pred = _require_ref(refs, int(m_alw.group("ret_r")), role="result predicate", source_name=source_name, line=line)
        _require_predicate(ret_pred, source_name=source_name, line=line)
        if explicit_name and len(fn_syms) > 1:
            raise CompileError(
                "Explicit `lean-name` cannot be applied to a prose theorem that emits multiple Lean theorems; "
                "omit `lean-name` or split into separate annotated items.",
                source=source_name,
                line=line,
            )
        ret_pred_ref = reg.ref_for_lean(ret_pred)
        out_thms = []
        for fn_sym in fn_syms:
            spec_ps, ret_ty = _specialize_text_params(fn_sym)
            binders, arg_names = _binders_without_defaults(spec_ps)
            fn_ref = reg.ref_for_lean(fn_sym)
            call_expr = f"{fn_ref} {' '.join(arg_names)}" if arg_names else fn_ref
            target = f"({call_expr}).val" if _needs_val_unwrap(ret_ty, ret_pred, reg) else f"({call_expr})"
            name = explicit_name or f"{fn_sym.local_name}_returns_{_pred_noun_camel(ret_pred)}"
            binder_str = " ".join(binders)
            sig = (f"{binder_str} : " if binder_str else ": ") + f"{ret_pred_ref} {target} = true"
            out_thms.append(make_thm(name, sig))
        return out_thms

    # Pattern 4a: Mutual inverses (`<a>f</a> and <a>g</a> are mutual inverses ...`)
    m_mi = _RE_MUTUAL_INV.match(tagged)
    if m_mi:
        if explicit_name:
            raise CompileError(
                "Explicit `lean-name` cannot be applied to a mutual-inverse theorem that emits two Lean theorems; "
                "omit `lean-name` or split into separate annotated items.",
                source=source_name,
                line=line,
            )
        f_sym = _require_ref(refs, int(m_mi.group(1)), role="first inverse function", source_name=source_name, line=line)
        g_sym = _require_ref(refs, int(m_mi.group(2)), role="second inverse function", source_name=source_name, line=line)
        _require_callable(f_sym, source_name=source_name, line=line)
        _require_callable(g_sym, source_name=source_name, line=line)

        def build_roundtrip(outer_sym: Symbol, inner_sym: Symbol) -> CompiledTheorem:
            in_ps, _ = _specialize_text_params(inner_sym)
            out_ps, _ = _specialize_text_params(outer_sym)
            in_data = [p for p in in_ps if not is_proof_param(p) and p.default is None]
            in_proofs = [p for p in in_ps if is_proof_param(p)]
            out_data = [p for p in out_ps if not is_proof_param(p) and p.default is None]
            out_proofs = [p for p in out_ps if is_proof_param(p)]
            if len(in_data) != 1 or len(out_data) != 1:
                raise CompileError(
                    f"Mutual-inverse prose requires unary functions (ignoring optional/proof params), "
                    f"got '{inner_sym.lean_name}' and '{outer_sym.lean_name}'.",
                    source=source_name,
                    line=line,
                )
            x_param = in_data[0]
            x_ty = x_param.type
            x_var = _clean_binder_name(x_param.name)
            binders = [f"({x_var} : {x_ty})"]
            in_args = [x_var]
            for ip in in_proofs:
                pnm = _clean_binder_name(ip.name)
                pty = re.sub(rf"\b{re.escape(x_param.name)}\b", x_var, ip.type)
                binders.append(f"({pnm} : {pty})")
                in_args.append(pnm)

            inner_ref = reg.ref_for_lean(inner_sym)
            outer_ref = reg.ref_for_lean(outer_sym)
            inner_call = f"{inner_ref} {' '.join(in_args)}"
            out_args = [f"({inner_call})"]

            out_x_name = out_data[0].name
            for idx_op, op in enumerate(out_proofs):
                expected_prop = re.sub(rf"\b{re.escape(out_x_name)}\b", f"({inner_call})", op.type)
                expected_tmpl = _normalize_prop_template(expected_prop, x_var)
                found_wit: _WitnessRecord | None = None
                for w in reversed(witnesses):
                    if w.arg_ty == x_ty and w.prop_template == expected_tmpl:
                        found_wit = w
                        break
                if found_wit is not None:
                    out_args.append(f"({found_wit.thm_name} {x_var})")
                else:
                    h_nm = "precondition" if len(out_proofs) == 1 else f"precondition{idx_op + 1}"
                    binders.append(f"({h_nm} : {expected_prop})")
                    out_args.append(h_nm)

            thm_name = f"{outer_sym.local_name}_inverts_{inner_sym.local_name}"
            sig = f"{' '.join(binders)} : {outer_ref} {' '.join(out_args)} = {x_var}"
            return make_thm(thm_name, sig)

        return [build_roundtrip(g_sym, f_sym), build_roundtrip(f_sym, g_sym)]

    # Pattern 4b: Single-direction left inverse
    m_li = _RE_LEFT_INV_A.match(tagged) or _RE_LEFT_INV_B.match(tagged)
    left_inv_pair: tuple[int, int] | None = None
    if m_li is not None:
        left_inv_pair = (int(m_li.group(1)), int(m_li.group(2)))
    else:
        m_li_c = _RE_LEFT_INV_C.match(tagged)
        if m_li_c is not None:
            v1 = vars_list[int(m_li_c.group("v1"))]
            v2 = vars_list[int(m_li_c.group("v2"))]
            v0 = vars_list[int(m_li_c.group("v0"))] if m_li_c.group("v0") is not None else v1
            if v0 == v1 == v2:
                left_inv_pair = (int(m_li_c.group("outer")), int(m_li_c.group("inner")))
    if left_inv_pair is not None:
        outer_idx, inner_idx = left_inv_pair
        outer_sym = _require_ref(refs, outer_idx, role="outer inverse function", source_name=source_name, line=line)
        inner_sym = _require_ref(refs, inner_idx, role="inner function", source_name=source_name, line=line)
        _require_callable(outer_sym, source_name=source_name, line=line)
        _require_callable(inner_sym, source_name=source_name, line=line)
        in_ps, _ = _specialize_text_params(inner_sym)
        in_data = [p for p in in_ps if not is_proof_param(p) and p.default is None]
        if len(in_data) != 1:
            raise CompileError(
                f"Left-inverse prose requires a unary inner function, got '{inner_sym.lean_name}'.",
                source=source_name,
                line=line,
            )
        x_var = _clean_binder_name(in_data[0].name)
        x_ty = in_data[0].type
        name = explicit_name or f"{outer_sym.local_name}_inverts_{inner_sym.local_name}"
        sig = f"({x_var} : {x_ty}) : {reg.ref_for_lean(outer_sym)} ({reg.ref_for_lean(inner_sym)} {x_var}) = {x_var}"
        return [make_thm(name, sig)]

    # Pattern 5: Zero-error grammar equivalence
    m_eq = _RE_ZERO_ERROR_EQUIV.match(tagged)
    if m_eq:
        if m_eq.group("unique"):
            raise CompileError(
                "Unique-derivation clause cannot be compiled from prose alone because the derivation type "
                "is not declared as a compiled symbol; wrap the equivalence clause in `<span lean>` and "
                "the uniqueness clause in `<span lean-name=\"...\" lean-signature=\"...\">`.",
                source=source_name,
                line=line,
            )
        if m_eq.group("parser_r") is not None:
            parser_sym = _require_ref(
                refs, int(m_eq.group("parser_r")), role="parser", source_name=source_name, line=line
            )
        elif prose_ctx.last_parser_sym is not None:
            parser_sym = prose_ctx.last_parser_sym
        else:
            raise CompileError(
                "Pronoun 'it' in zero-error equivalence theorem has no preceding parser reference in this theorem block.",
                source=source_name,
                line=line,
            )
        if parser_sym.effect != "parse":
            raise CompileError(
                f"Zero-error equivalence requires a `parse`-effect algorithm, but '{parser_sym.lean_name}' has effect '{parser_sym.effect}'.",
                source=source_name,
                line=line,
            )

        eq_in_sym: Symbol | None = None
        if m_eq.group("in_r") is not None:
            eq_in_sym = _require_ref(refs, int(m_eq.group("in_r")), role="input type", source_name=source_name, line=line)
        elif prose_ctx.last_input_sym is not None:
            eq_in_sym = prose_ctx.last_input_sym

        prose_ctx.last_parser_sym = parser_sym
        if eq_in_sym is not None:
            prose_ctx.last_input_sym = eq_in_sym

        gram_sym = _require_ref(refs, int(m_eq.group("gram_r")), role="grammar", source_name=source_name, line=line)
        if gram_sym.kind != "grammar":
            raise CompileError(
                f"Zero-error equivalence RHS expected a `grammar` symbol, but '{gram_sym.lean_name}' has kind '{gram_sym.kind}'.",
                source=source_name,
                line=line,
            )

        p_params, _ = _specialize_text_params(parser_sym)
        data_ps = [p for p in p_params if not is_proof_param(p)]
        if not data_ps:
            raise CompileError(
                f"Parser '{parser_sym.lean_name}' has no explicit input parameter.",
                source=source_name,
                line=line,
            )
        in_ty = data_ps[0].type or "String"

        flag_vals: dict[str, str] = {}
        raw_flags = m_eq.group("flags") or ""
        for fm in _RE_FLAG_BINDING.finditer(raw_flags):
            raw_flag = (
                vars_list[int(fm.group("v"))]
                if fm.group("v") is not None
                else (fm.group("code") or fm.group("word") or "")
            )
            matched_p = _match_param_name(raw_flag, data_ps[1:])
            if matched_p is None:
                raise CompileError(
                    f"Unknown parser flag '{raw_flag}' for '{parser_sym.lean_name}'.",
                    source=source_name,
                    line=line,
                )
            flag_vals[matched_p.name] = fm.group("val").lower()

        call_args = ["input"]
        for extra_p in data_ps[1:]:
            if extra_p.name in flag_vals:
                call_args.append(flag_vals[extra_p.name])
            elif extra_p.default is not None:
                continue
            else:
                raise CompileError(
                    f"Parser '{parser_sym.lean_name}' requires parameter '{extra_p.name}' which is not bound in theorem prose.",
                    source=source_name,
                    line=line,
                )

        gram_ps, _ = _specialize_text_params(gram_sym)
        gram_data = [p for p in gram_ps if not is_proof_param(p)]
        if len(gram_data) > 1:
            raise CompileError(
                f"Grammar '{gram_sym.lean_name}' requires extra context parameters; use `lean-signature`.",
                source=source_name,
                line=line,
            )
        gram_in_ty = gram_data[0].type if gram_data else "String"
        ref_in = reg.find_refined_type(in_ty)
        s_gram = "input.val" if (ref_in is not None and gram_in_ty == _pred_carrier_type(ref_in)) else "input"

        parser_call = f"{reg.ref_for_lean(parser_sym)} {' '.join(call_args)}"
        gram_call = f"{reg.ref_for_lean(gram_sym)} {s_gram}"
        rhs = f'{s_gram} = "" ∨ {gram_call}' if m_eq.group("empty") else gram_call
        name = explicit_name or f"{parser_sym.local_name}_zero_errors_iff_{_lower_first(gram_sym.local_name)}"
        sig = f"(input : {in_ty}) : (∃ parsed, {parser_call} = ⟨some parsed, []⟩) ↔ {rhs}"
        return [make_thm(name, sig)]

    raise CompileError(
        f"Unrecognized opted-in theorem prose: {tagged!r}. "
        "Use a supported theorem prose pattern or annotate with `lean-name=\"...\" lean-signature=\"...\"`.",
        source=source_name,
        line=line,
    )


def _find_annotated_spans(el: Element, non_thm_ignored: frozenset[str]) -> list[Element]:
    """Collect descendant `<span>` elements carrying Lean opt-in attributes in document order."""
    out: list[Element] = []

    def walk(node: Element) -> None:
        for ch in node.children:
            if not isinstance(ch, Element):
                continue
            if el_has_attr(ch, "data-lean-ignore") or is_ignored(ch, non_thm_ignored):
                continue
            if ch.tag == "span" and el_has_lean_attr(ch):
                out.append(ch)
                continue
            walk(ch)

    walk(el)
    return out


def _validate_required_theorem_id(thm_el: Element, *, source_name: str) -> str:
    """Validate that an opted-in `.theorem` container carries a non-empty, whitespace-free `id`."""
    raw_id = el_attr(thm_el, "id")
    if raw_id is None or not raw_id.strip():
        raise CompileError(
            "Opted-in theorem element must have a non-empty 'id' attribute.",
            source=source_name,
            line=el_line(thm_el),
        )
    if any(ch.isspace() for ch in raw_id):
        raise CompileError(
            f"Opted-in theorem element 'id' must not contain whitespace, got '{raw_id}'.",
            source=source_name,
            line=el_line(thm_el),
        )
    return raw_id


def _resolve_item_anchor_id(
    el: Element,
    fallback_id: str,
    *,
    source_name: str,
    stop_el: Element | None = None,
) -> str:
    """Prefer the nearest explicit `id` on `el` (up to `stop_el`), falling back to `fallback_id`."""
    cur: Element | None = el
    while cur is not None and cur is not stop_el:
        raw_id = el_attr(cur, "id")
        if raw_id is not None:
            if not raw_id.strip():
                raise CompileError(
                    "Theorem item 'id' attribute must be non-empty.",
                    source=source_name,
                    line=el_line(cur),
                )
            if any(ch.isspace() for ch in raw_id):
                raise CompileError(
                    f"Theorem item 'id' must not contain whitespace, got '{raw_id}'.",
                    source=source_name,
                    line=el_line(cur),
                )
            return raw_id
        cur = cur.parent
    return fallback_id


def _extract_theorem_prose(block_el: Element, non_thm_ignored: frozenset[str]) -> str:
    """Extract normalized, Lean-doc-comment-safe prose from an enclosing theorem block element."""
    parts: list[str] = []

    def has_semantic_child(node: Element) -> bool:
        for sub in node.children:
            if isinstance(sub, Element):
                if sub.tag in ("a", "dfn", "var"):
                    return True
                if has_semantic_child(sub):
                    return True
        return False

    def walk(node: Element) -> None:
        for ch in node.children:
            if isinstance(ch, str):
                parts.append(ch)
                continue
            if el_has_attr(ch, "data-lean-ignore") or is_ignored(ch, non_thm_ignored):
                continue
            if ch.tag in ("span", "div", "a") and ch.classes and "marker" in ch.classes:
                continue
            if ch.tag == "a" and ch.classes and "self-link" in ch.classes:
                continue
            if ch.tag == "br":
                parts.append(" ")
                continue
            if ch.tag == "code" and not has_semantic_child(ch):
                raw_text = el_text(ch, non_thm_ignored)
                code_txt = clean_ws(raw_text)
                if not code_txt and raw_text:
                    code_txt = " "
                if code_txt:
                    if "`" in code_txt:
                        max_run = max(len(m.group(0)) for m in re.finditer(r"`+", code_txt))
                        fence = "`" * (max_run + 1)
                        parts.append(f"{fence} {code_txt} {fence}")
                    else:
                        parts.append(f"`{code_txt}`")
                continue
            if ch.tag == "sup":
                sup_txt = clean_ws(el_text(ch, non_thm_ignored))
                if sup_txt:
                    parts.append(f"^({sup_txt})" if " " in sup_txt else f"^{sup_txt}")
                continue
            is_block = ch.tag in ("p", "li", "div", "ul", "ol", "dl", "dt", "dd", "tr")
            if is_block:
                parts.append(" ")
            walk(ch)
            if is_block:
                parts.append(" ")

    walk(block_el)
    text = clean_ws("".join(parts))
    text = re.sub(r"\s+([,.;:)])", r"\1", text)
    text = re.sub(r"\(\s+", "(", text)
    while "/-" in text or "-/" in text:
        text = text.replace("/-", "/ -").replace("-/", "- /")
    text = re.sub(r" {2,}", " ", text)
    return text.strip()


def _compile_theorem_item(
    el: Element,
    reg: SymbolRegistry,
    non_thm_ignored: frozenset[str],
    *,
    source_name: str,
    namespace: str | None,
    prose_ctx: _ProseContext,
    witnesses: list[_WitnessRecord],
    anchor_id: str,
    block_prose: str,
) -> list[CompiledTheorem]:
    line = el_line(el)
    raw_name = (el_attr(el, "bs-lean-name") or "").strip()
    explicit_name = _strip_namespace_prefix(raw_name, namespace) if raw_name else None
    raw_sig = el_attr(el, "bs-lean-signature")

    if raw_sig is not None:
        if not explicit_name:
            raise CompileError(
                "Theorem item with `lean-signature` requires a `lean-name` attribute.",
                source=source_name,
                line=line,
            )
        sig = normalize_theorem_signature(raw_sig, source_name=source_name, line=line)
        return [
            CompiledTheorem(
                name=explicit_name,
                lean_name=bs_lean.qualifyLeanName(explicit_name, namespace),
                signature=sig,
                line=line,
                source_kind="signature",
                anchor_id=anchor_id,
                prose=block_prose,
            )
        ]

    # If `<p>` or `<li>` contains annotated `<span>` sub-items, compile each `<span>` in order.
    if el.tag != "span":
        spans = _find_annotated_spans(el, non_thm_ignored)
        if spans:
            if explicit_name:
                raise CompileError(
                    "Do not place `lean-name` on an enclosing theorem item that splits into annotated `<span>` items; "
                    "put `lean-name` on each `<span>` instead.",
                    source=source_name,
                    line=line,
                )
            out: list[CompiledTheorem] = []
            for sp in spans:
                sp_anchor = _resolve_item_anchor_id(sp, anchor_id, source_name=source_name, stop_el=el)
                out.extend(
                    _compile_theorem_item(
                        sp,
                        reg,
                        non_thm_ignored,
                        source_name=source_name,
                        namespace=namespace,
                        prose_ctx=prose_ctx,
                        witnesses=witnesses,
                        anchor_id=sp_anchor,
                        block_prose=block_prose,
                    )
                )
            return out

    toks = tokenize_inline(el, non_thm_ignored)
    sentences = _split_sentences(toks)
    if not sentences:
        raise CompileError(
            "Opted-in theorem item contains no compilable prose or `lean-signature`.",
            source=source_name,
            line=line,
        )
    if explicit_name and len(sentences) > 1:
        raise CompileError(
            "Explicit `lean-name` cannot be applied to a multi-sentence prose theorem; "
            "omit `lean-name` or wrap each sentence in its own annotated `<span>`.",
            source=source_name,
            line=line,
        )
    out = []
    for sent in sentences:
        out.extend(
            _compile_prose_sentence(
                sent,
                reg,
                source_name=source_name,
                line=line,
                namespace=namespace,
                explicit_name=explicit_name,
                prose_ctx=prose_ctx,
                witnesses=witnesses,
                anchor_id=anchor_id,
                prose=block_prose,
            )
        )
    return out


def _collect_div_theorem_items(
    div_el: Element,
    non_thm_ignored: frozenset[str],
    *,
    div_opted_in: bool,
) -> list[Element]:
    """Collect theorem sub-items (`<li>` / `<p>`) inside a `<div class=theorem>` block."""
    list_items: list[Element] = []
    para_items: list[Element] = []

    def item_is_opted_in(item: Element) -> bool:
        return el_has_lean_attr(item) or bool(_find_annotated_spans(item, non_thm_ignored))

    def walk_list(lst: Element) -> None:
        for ch in lst.children:
            if not isinstance(ch, Element):
                continue
            if el_has_attr(ch, "data-lean-ignore") or is_ignored(ch, non_thm_ignored):
                continue
            if ch.tag == "li":
                if div_opted_in or item_is_opted_in(ch):
                    list_items.append(ch)
            elif ch.tag in ("ul", "ol"):
                walk_list(ch)

    for ch in div_el.children:
        if not isinstance(ch, Element):
            continue
        if el_has_attr(ch, "data-lean-ignore") or is_ignored(ch, non_thm_ignored):
            continue
        if ch.tag in ("ul", "ol"):
            walk_list(ch)
        elif ch.tag == "p":
            para_items.append(ch)

    if list_items:
        # When a `<div class=theorem>` contains a list of theorem items, treat unannotated `<p>`
        # lead-ins as prose headers unless the `<p>` (or a `<span>` inside it) is explicitly opted in.
        explicit_paras = [p for p in para_items if item_is_opted_in(p)]
        wanted_ids = {id(x) for x in explicit_paras} | {id(x) for x in list_items}
        ordered: list[Element] = []

        def gather_ordered(node: Element) -> None:
            for ch in node.children:
                if not isinstance(ch, Element):
                    continue
                if id(ch) in wanted_ids:
                    ordered.append(ch)
                elif ch.tag in ("ul", "ol"):
                    gather_ordered(ch)

        gather_ordered(div_el)
        return ordered

    if div_opted_in:
        return para_items
    return [p for p in para_items if item_is_opted_in(p)]


def compile_theorems(
    root: Element,
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
    *,
    theorem_class: str = "theorem",
    source_name: str = "<string>",
    namespace: str | None = None,
) -> list[CompiledTheorem]:
    """Compile all explicitly opted-in `.theorem` blocks in `root` into Lean challenge declarations."""
    thm_classes = frozenset({"theorem", theorem_class.lower()})
    non_thm_ignored = ignored_classes - thm_classes
    thm_els = collect_opted_in_theorems(root, ignored_classes, theorem_class=theorem_class)
    all_thms: list[CompiledTheorem] = []
    witnesses: list[_WitnessRecord] = []
    seen_names: dict[str, int] = {}

    for thm_el in thm_els:
        container_id = _validate_required_theorem_id(thm_el, source_name=source_name)
        prose_ctx = _ProseContext()
        if thm_el.tag == "div" and el_attr(thm_el, "bs-lean-signature") is None:
            items = _collect_div_theorem_items(
                thm_el,
                non_thm_ignored,
                div_opted_in=el_has_lean_attr(thm_el),
            )
            if not items:
                raise CompileError(
                    "Opted-in `<div class=theorem>` contains no non-ignored `<p>` or `<li>` items.",
                    source=source_name,
                    line=el_line(thm_el),
                )
            block_thms: list[CompiledTheorem] = []
            for item in items:
                item_anchor = _resolve_item_anchor_id(
                    item,
                    container_id,
                    source_name=source_name,
                    stop_el=thm_el,
                )
                item_prose = _extract_theorem_prose(item, non_thm_ignored)
                block_thms.extend(
                    _compile_theorem_item(
                        item,
                        reg,
                        non_thm_ignored,
                        source_name=source_name,
                        namespace=namespace,
                        prose_ctx=prose_ctx,
                        witnesses=witnesses,
                        anchor_id=item_anchor,
                        block_prose=item_prose,
                    )
                )
        else:
            block_prose = _extract_theorem_prose(thm_el, non_thm_ignored)
            block_thms = _compile_theorem_item(
                thm_el,
                reg,
                non_thm_ignored,
                source_name=source_name,
                namespace=namespace,
                prose_ctx=prose_ctx,
                witnesses=witnesses,
                anchor_id=container_id,
                block_prose=block_prose,
            )

        for thm in block_thms:
            if thm.name in seen_names:
                raise CompileError(
                    f"Duplicate compiled theorem name '{thm.name}' (previously defined at line {seen_names[thm.name]}).",
                    source=source_name,
                    line=thm.line,
                )
            seen_names[thm.name] = thm.line
            all_thms.append(thm)

    return all_thms


def render_challenge_lean(
    theorems: Sequence[CompiledTheorem],
    *,
    namespace: str,
    source_name: str,
    spec_module: str | None = None,
) -> str:
    """Render `<Namespace>/Challenge.lean` containing `public theorem ... := by sorry` obligations."""
    import_mod = spec_module or f"{namespace}.Spec"
    lines: list[str] = [
        "module",
        "",
        f"public import {import_mod}",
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
    for thm in theorems:
        provenance = f"Compiled from `{source_name}`:L{thm.line} (`#{thm.anchor_id}`)."
        if not thm.prose:
            lines.append(f"/-- {provenance} -/")
        elif len(thm.prose) <= 96:
            lines.append(f"/-- {thm.prose}")
            lines.append(f"{provenance} -/")
        else:
            wrapped = textwrap.fill(
                thm.prose,
                width=96,
                break_long_words=False,
                break_on_hyphens=False,
            )
            lines.append("/--")
            lines.append(wrapped)
            lines.append("")
            lines.append(provenance)
            lines.append("-/")
        lines.append(f"public theorem {thm.name} {thm.signature} := by")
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
        "theorem_names": [thm.lean_name for thm in theorems],
        "permitted_axioms": list(permitted_axioms),
    }
