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
    clean_whitespace,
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
class _WitnessRecord:
    theorem_name: str
    arg_type: str
    prop_template: str


def _lower_first(name: str) -> str:
    if not name:
        return name
    return name[0].lower() + name[1:]


def _pred_noun_camel(symbol: Symbol) -> str:
    """Derive a lowerCamelCase noun phrase from a predicate/set symbol (e.g. 'digit rune' -> 'digitRune')."""
    if symbol.link_texts:
        primary = symbol.link_texts[0].strip()
        if primary.lower().startswith("is ") and len(primary) > 3:
            primary = primary[3:].strip()
        derived = bs_lean.deriveLeanName(primary, "const")
        if derived and derived != "unnamed":
            return derived
    stem = symbol.local_name
    if stem.startswith("is") and len(stem) > 2 and stem[2].isupper():
        stem = stem[2:]
    leading_match = re.match(r"^([A-Z]+)([A-Z][a-z].*)$", stem)
    if leading_match:
        return leading_match.group(1).lower() + leading_match.group(2)
    if stem.isupper():
        return stem.lower()
    return _lower_first(stem)


def _pluralize_noun(noun: str) -> str:
    return noun if noun.endswith("s") else f"{noun}s"


def _var_for_type(lean_type: str) -> str:
    leaf = lean_type.strip().split(".")[-1]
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


def _needs_val_unwrap(expr_type: str, pred_symbol: Symbol, registry: SymbolRegistry) -> bool:
    """Return True if `expr_ty` is a refinement struct whose `.val` matches `pred_sym`'s carrier."""
    if not expr_type:
        return False
    ref_symbol = registry.find_refined_type(expr_type)
    if ref_symbol is None:
        return False
    carrier = _pred_carrier_type(pred_symbol)
    ref_carrier = _pred_carrier_type(ref_symbol)
    return carrier == ref_carrier


def _normalize_prop_template(prop: str, var_name: str) -> str:
    """Normalize a single-variable proposition for structural witness lookup."""
    s = re.sub(rf"\b{re.escape(var_name)}\b", "_ARG_", prop)
    return re.sub(r"\s+", " ", s).strip()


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


def _tag_sentence(
    tokens: list[Tok],
    registry: SymbolRegistry,
    line: int,
) -> tuple[str, list[tuple[Tok, Symbol | None]], list[str]]:
    """Convert `toks` into placeholder-tagged text (`@R0@`, `@V0@`) plus lookup tables."""
    parts: list[str] = []
    refs: list[tuple[Tok, Symbol | None]] = []
    vars_list: list[str] = []
    for token in tokens:
        if token.kind == "ref":
            idx = len(refs)
            symbol = registry.resolve_token(token, line, required=False)
            refs.append((token, symbol))
            parts.append(f"@R{idx}@")
        elif token.kind == "var":
            idx = len(vars_list)
            vars_list.append(token.val)
            parts.append(f"@V{idx}@")
        elif token.kind == "code":
            parts.append(f"`{token.val}`")
        else:
            parts.append(token.val)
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
    token, symbol = refs[idx]
    if symbol is None:
        raise CompileError(
            f"Unresolved {role} link '{token.val}' (href='{token.href}') inside opted-in theorem.",
            source=source_name,
            line=line,
        )
    return symbol


def _require_predicate(symbol: Symbol, *, source_name: str, line: int) -> None:
    if symbol.kind not in ("predicate", "set"):
        raise CompileError(
            f"Theorem expected a predicate/set symbol, but '{symbol.lean_name}' has kind '{symbol.kind}'.",
            source=source_name,
            line=line,
        )


def _require_callable(symbol: Symbol, *, source_name: str, line: int) -> None:
    if symbol.kind not in ("algorithm", "state-machine", "predicate", "set", "lookup-table"):
        raise CompileError(
            f"Theorem expected a callable symbol, but '{symbol.lean_name}' has kind '{symbol.kind}'.",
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


# Pattern 1: Subtype containment (`Every <a>A</a> is a(n) <a>B</a>`)
_RE_SUBTYPE = re.compile(
    r"^every\s+@R(\d+)@\s+is\s+(?:also\s+)?(?:an?\s+)?@R(\d+)@$",
    re.IGNORECASE,
)

# Pattern 2: Input-refinement return preservation (`Applying <a>f</a> to a(n)/any <a>A</a> [on any <a>D</a>] returns ...`)
_RE_APPLYING = re.compile(
    r"^applying\s+@R(?P<fn_r>\d+)@\s+"
    r"to\s+(?:an?|any)\s+@R(?P<in_r>\d+)@"
    r"(?:\s+on\s+any\s+(?:[A-Za-z-]+\s+)?@R(?P<extra_r>\d+)@)?\s+"
    r"returns\s+(?P<ret>.+)$",
    re.IGNORECASE,
)
_RE_RETURN_ALL = re.compile(
    r"^(?:an?\s+)?@R(\d+)@\s+whose\s+(?:@R\d+@|[A-Za-z]+)\s+(?:are|is)\s+all\s+@R(\d+)@$",
    re.IGNORECASE,
)
_RE_RETURN_LIST = re.compile(
    r"^(?:an?\s+)?(?:@R(\d+)@|list)\s+of\s+@R(\d+)@s?$",
    re.IGNORECASE,
)
_RE_RETURN_PREDICATE = re.compile(r"^(?:an?\s+)?@R(\d+)@$", re.IGNORECASE)

# Pattern 3a: Precondition-guarded return preservation
_RE_PRECONDITION = re.compile(
    r"^whenever\s+the\s+precondition\s+of\s+@R(?P<fn_r>\d+)@\s+holds"
    r"(?:\s*\((?:[^()]*|\([^()]*\))*\))?\s*,\s*"
    r"(?:the\s+result\s+is\s+always|@R\d+@\s+always\s+returns?)\s+"
    r"(?:an?\s+)?@R(?P<ret_r>\d+)@$",
    re.IGNORECASE,
)

# Pattern 3b: Unconditional return preservation (`[For any <a>T</a>,] [the] <a>f</a> [(for any/all ...)] always returns a(n) <a>B</a>`)
_RE_ALWAYS_RETURNS = re.compile(
    r"^(?:for\s+any\s+@R\d+@\s*,\s*)?(?:the\s+)?"
    r"@R(?P<fn_r>\d+)@"
    r"(?:\s*\((?P<paren>for\s+(?:any|all)\s+[^()]*)\))?\s+"
    r"always\s+returns?\s+(?:an?\s+)?@R(?P<ret_r>\d+)@$",
    re.IGNORECASE,
)
_RE_CONDITIONAL_OR_EXCLUSION_WORD = re.compile(
    r"\b(?:when|if|unless|with|without|not|only|except|given|where)\b",
    re.IGNORECASE,
)

# Pattern 4: Single-direction left inverse
_RE_LEFT_INVERSE_A = re.compile(
    r"^@R(\d+)@\s+is\s+a\s+left\s+inverse\s+of\s+@R(\d+)@(?:\s+on\s+(?:(?:any|all)\s+)?.+)?$",
    re.IGNORECASE,
)
_RE_LEFT_INVERSE_B = re.compile(
    r"^@R(\d+)@\s+the\s+@R(\d+)@\s+of\s+(?:any|an?)\s+@R\d+@"
    r"(?:\s+whose\s+(?:@R\d+@|[A-Za-z]+)\s+(?:are|is)\s+all\s+@R(?P<qual_pred>\d+)@)?\s+"
    r"returns\s+that\s+@R\d+@$",
    re.IGNORECASE,
)
_RE_LEFT_INVERSE_C = re.compile(
    r"^(?:for\s+any\s+[^,]*?@V(?P<v0>\d+)@(?:\s*\((?:[^()]*|\([^()]*\))*\))?\s*,\s*)?"
    r"@R(?P<outer>\d+)@\s+applied\s+to\s+the\s+result\s+of\s+@R(?P<inner>\d+)@\s+"
    r"on\s+@V(?P<v1>\d+)@\s+returns\s+@V(?P<v2>\d+)@$",
    re.IGNORECASE,
)

# Pattern 5: Zero-error grammar equivalence
_RE_ZERO_ERROR_EQUIV = re.compile(
    r"^(?:for\s+any\s+@R(?P<in_r>\d+)@\s*,\s*)?"
    r"(?:running\s+)?(?:the\s+)?@R(?P<parser_r>\d+)@"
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
    for param in params:
        if param.name.lower() == raw.lower() or re.sub(r"[^a-z0-9]", "", param.name.lower()) == norm:
            return param
    return None


def _compile_prose_sentence(
    tokens: list[Tok],
    registry: SymbolRegistry,
    *,
    source_name: str,
    line: int,
    namespace: str | None,
    explicit_name: str | None,
    witnesses: list[_WitnessRecord],
    anchor_id: str,
    prose: str,
) -> CompiledTheorem:
    tagged, refs, vars_list = _tag_sentence(tokens, registry, line)
    if not tagged:
        raise CompileError(
            "Opted-in theorem block contains no compilable prose or `lean-signature`.",
            source=source_name,
            line=line,
        )

    def make_theorem(local_name: str, signature: str, *, witness: _WitnessRecord | None = None) -> CompiledTheorem:
        if witness is not None:
            witnesses.append(witness)
        return CompiledTheorem(
            name=local_name,
            lean_name=bs_lean.qualifyLeanName(local_name, namespace),
            signature=signature,
            line=line,
            source_kind="prose",
            anchor_id=anchor_id,
            prose=prose,
        )

    # Pattern 1: Subtype containment (`Every <a>A</a> is an <a>B</a>`)
    sub_match = _RE_SUBTYPE.match(tagged)
    if sub_match:
        symbol_a = _require_ref(refs, int(sub_match.group(1)), role="source predicate", source_name=source_name, line=line)
        symbol_b = _require_ref(refs, int(sub_match.group(2)), role="target predicate", source_name=source_name, line=line)
        _require_predicate(symbol_a, source_name=source_name, line=line)
        _require_predicate(symbol_b, source_name=source_name, line=line)
        carrier = _pred_carrier_type(symbol_a)
        v = _var_for_type(carrier)
        param_a = registry.ref_for_lean(symbol_a)
        param_b = registry.ref_for_lean(symbol_b)
        name = explicit_name or f"{_pred_noun_camel(symbol_a)}_is_{_pred_noun_camel(symbol_b)}"
        signature = f"({v} : {carrier}) (inputValid : {param_a} {v} = true) : {param_b} {v} = true"
        return make_theorem(name, signature)

    # Pattern 2: `Applying <a>f</a> to an <a>A</a> [on any <a>D</a>] returns ...`
    applying_match = _RE_APPLYING.match(tagged)
    if applying_match:
        func_symbol = _require_ref(refs, int(applying_match.group("fn_r")), role="function", source_name=source_name, line=line)
        _require_callable(func_symbol, source_name=source_name, line=line)
        input_symbol = _require_ref(refs, int(applying_match.group("in_r")), role="input predicate", source_name=source_name, line=line)
        _require_predicate(input_symbol, source_name=source_name, line=line)
        ret_str = applying_match.group("ret").strip()
        in_pred_ref = registry.ref_for_lean(input_symbol)
        in_carrier = _pred_carrier_type(input_symbol)
        specialized_params, return_type = _specialize_text_params(func_symbol)
        data_params = [param for param in specialized_params if not is_proof_param(param)]
        if not data_params:
            raise CompileError(
                f"Function '{func_symbol.lean_name}' has no explicit input parameters.",
                source=source_name,
                line=line,
            )
        fn_ref = registry.ref_for_lean(func_symbol)

        # Sub-pattern 2a: `returns a <a>S</a> whose <a>elems</a> are all <a>P</a>`
        return_all_match = _RE_RETURN_ALL.match(ret_str)
        if return_all_match:
            elem_pred = _require_ref(refs, int(return_all_match.group(2)), role="element predicate", source_name=source_name, line=line)
            _require_predicate(elem_pred, source_name=source_name, line=line)
            elem_pred_ref = registry.ref_for_lean(elem_pred)
            param0_type = data_params[0].type or in_carrier
            v = _var_for_type(param0_type) if not _is_refined_type_of(param0_type, input_symbol, registry) else _var_for_type(in_carrier)
            call_expr = f"{fn_ref} {v}"
            seq_call = (
                f"(Bikeshed2Lean.SeqLike.toList ({call_expr}))"
                if seq_like_elem_type(return_type, registry) is not None
                else f"({call_expr})"
            )
            name = explicit_name or f"{func_symbol.local_name}_returns_{_pluralize_noun(_pred_noun_camel(elem_pred))}"
            prop = f"{seq_call}.all {elem_pred_ref} = true"
            if _is_refined_type_of(param0_type, input_symbol, registry):
                signature = f"({v} : {param0_type}) : {prop}"
                witness = _WitnessRecord(name, param0_type, _normalize_prop_template(prop, v))
                return make_theorem(name, signature, witness=witness)
            signature = f"({v} : {param0_type}) (inputValid : {in_pred_ref} {v} = true) : {prop}"
            return make_theorem(name, signature)

        # Sub-pattern 2b: `returns a [<a>list</a>] of <a>B</a>s`
        return_list_match = _RE_RETURN_LIST.match(ret_str)
        if return_list_match:
            ret_pred = _require_ref(refs, int(return_list_match.group(2)), role="result element predicate", source_name=source_name, line=line)
            _require_predicate(ret_pred, source_name=source_name, line=line)
            ret_pred_ref = registry.ref_for_lean(ret_pred)
            param0_type = data_params[0].type or in_carrier
            var0 = _var_for_type(in_carrier)
            binders = [f"({var0} : {param0_type})"]
            call_args = [var0]
            if len(data_params) >= 2:
                param1 = data_params[1]
                param1_type = param1.type or "Char"
                var1 = "delimiter" if param1_type == "Char" else _clean_binder_name(param1.name)
                if var1 == var0:
                    var1 = f"{var1}2"
                binders.append(f"({var1} : {param1_type})")
                call_args.append(var1)
            if not _is_refined_type_of(param0_type, input_symbol, registry):
                binders.append(f"(inputValid : {in_pred_ref} {var0} = true)")
            call_expr = f"{fn_ref} {' '.join(call_args)}"
            elem_type = return_type[5:].strip() if return_type.startswith("List ") else ""
            item_expr = "item.val" if _needs_val_unwrap(elem_type, ret_pred, registry) else "item"
            name = explicit_name or (
                f"{func_symbol.local_name}_preserves_{_pred_noun_camel(input_symbol)}"
                if ret_pred.id == input_symbol.id
                else f"{func_symbol.local_name}_returns_{_pluralize_noun(_pred_noun_camel(ret_pred))}"
            )
            signature = f"{' '.join(binders)} : ∀ item ∈ {call_expr}, {ret_pred_ref} {item_expr} = true"
            return make_theorem(name, signature)

        # Sub-pattern 2c: `returns a(n) <a>B</a>`
        return_pred_match = _RE_RETURN_PREDICATE.match(ret_str)
        if return_pred_match:
            ret_pred = _require_ref(refs, int(return_pred_match.group(1)), role="result predicate", source_name=source_name, line=line)
            _require_predicate(ret_pred, source_name=source_name, line=line)
            ret_pred_ref = registry.ref_for_lean(ret_pred)
            param0_type = data_params[0].type or in_carrier
            var0 = _var_for_type(in_carrier)
            binders = [f"({var0} : {param0_type})"]
            call_args = [var0]
            for extra_param in data_params[1:]:
                if extra_param.default is not None:
                    continue
                extra_name = _clean_binder_name(extra_param.name)
                if extra_name == var0:
                    extra_name = f"{extra_name}2"
                binders.append(f"({extra_name} : {extra_param.type})")
                call_args.append(extra_name)
            if not _is_refined_type_of(param0_type, input_symbol, registry):
                binders.append(f"(inputValid : {in_pred_ref} {var0} = true)")
            call_expr = f"{fn_ref} {' '.join(call_args)}"
            target = f"({call_expr}).val" if _needs_val_unwrap(return_type, ret_pred, registry) else f"({call_expr})"
            name = explicit_name or (
                f"{func_symbol.local_name}_preserves_{_pred_noun_camel(input_symbol)}"
                if ret_pred.id == input_symbol.id
                else f"{func_symbol.local_name}_returns_{_pred_noun_camel(ret_pred)}"
            )
            signature = f"{' '.join(binders)} : {ret_pred_ref} {target} = true"
            return make_theorem(name, signature)

    # Pattern 3a: Precondition-guarded return preservation
    precond_match = _RE_PRECONDITION.match(tagged)
    if precond_match:
        func_symbol = _require_ref(refs, int(precond_match.group("fn_r")), role="function", source_name=source_name, line=line)
        ret_pred = _require_ref(refs, int(precond_match.group("ret_r")), role="result predicate", source_name=source_name, line=line)
        _require_callable(func_symbol, source_name=source_name, line=line)
        _require_predicate(ret_pred, source_name=source_name, line=line)
        specialized_params, return_type = _specialize_text_params(func_symbol)
        binders, arg_names = _binders_without_defaults(specialized_params)
        fn_ref = registry.ref_for_lean(func_symbol)
        ret_pred_ref = registry.ref_for_lean(ret_pred)
        call_expr = f"{fn_ref} {' '.join(arg_names)}" if arg_names else fn_ref
        target = f"({call_expr}).val" if _needs_val_unwrap(return_type, ret_pred, registry) else f"({call_expr})"
        name = explicit_name or f"{func_symbol.local_name}_returns_{_pred_noun_camel(ret_pred)}"
        binder_str = " ".join(binders)
        signature = (f"{binder_str} : " if binder_str else ": ") + f"{ret_pred_ref} {target} = true"
        return make_theorem(name, signature)

    # Pattern 3b: Unconditional return preservation (`[For any <a>T</a>,] [the] <a>f</a> [(for any/all ...)] always returns a(n) <a>B</a>`)
    always_match = _RE_ALWAYS_RETURNS.match(tagged)
    if always_match:
        paren_text = always_match.group("paren")
        if paren_text is not None and _RE_CONDITIONAL_OR_EXCLUSION_WORD.search(paren_text):
            raise CompileError(
                f"Parenthetical '({paren_text})' in unconditional return theorem contains conditional or exclusion wording; "
                "use a conditional theorem pattern or annotate with `lean-name=\"...\" lean-signature=\"...\"`.",
                source=source_name,
                line=line,
            )
        func_symbol = _require_ref(refs, int(always_match.group("fn_r")), role="function", source_name=source_name, line=line)
        _require_callable(func_symbol, source_name=source_name, line=line)
        ret_pred = _require_ref(refs, int(always_match.group("ret_r")), role="result predicate", source_name=source_name, line=line)
        _require_predicate(ret_pred, source_name=source_name, line=line)
        ret_pred_ref = registry.ref_for_lean(ret_pred)
        specialized_params, return_type = _specialize_text_params(func_symbol)
        binders, arg_names = _binders_without_defaults(specialized_params)
        fn_ref = registry.ref_for_lean(func_symbol)
        call_expr = f"{fn_ref} {' '.join(arg_names)}" if arg_names else fn_ref
        target = f"({call_expr}).val" if _needs_val_unwrap(return_type, ret_pred, registry) else f"({call_expr})"
        name = explicit_name or f"{func_symbol.local_name}_returns_{_pred_noun_camel(ret_pred)}"
        binder_str = " ".join(binders)
        signature = (f"{binder_str} : " if binder_str else ": ") + f"{ret_pred_ref} {target} = true"
        return make_theorem(name, signature)

    # Pattern 4: Single-direction left inverse (threading input/output proof params and prior witness theorems)
    left_inv_a_match = _RE_LEFT_INVERSE_A.match(tagged)
    left_inv_b_match = None if left_inv_a_match is not None else _RE_LEFT_INVERSE_B.match(tagged)
    left_inverse_pair: tuple[int, int] | None = None
    left_inverse_qual_pred_idx: int | None = None
    if left_inv_a_match is not None:
        left_inverse_pair = (int(left_inv_a_match.group(1)), int(left_inv_a_match.group(2)))
    elif left_inv_b_match is not None:
        left_inverse_pair = (int(left_inv_b_match.group(1)), int(left_inv_b_match.group(2)))
        if left_inv_b_match.group("qual_pred") is not None:
            left_inverse_qual_pred_idx = int(left_inv_b_match.group("qual_pred"))
    else:
        left_inv_c_match = _RE_LEFT_INVERSE_C.match(tagged)
        if left_inv_c_match is not None:
            var1 = vars_list[int(left_inv_c_match.group("v1"))]
            var2 = vars_list[int(left_inv_c_match.group("v2"))]
            var0 = vars_list[int(left_inv_c_match.group("v0"))] if left_inv_c_match.group("v0") is not None else var1
            if var0 == var1 == var2:
                left_inverse_pair = (int(left_inv_c_match.group("outer")), int(left_inv_c_match.group("inner")))
    if left_inverse_pair is not None:
        outer_idx, inner_idx = left_inverse_pair
        outer_symbol = _require_ref(refs, outer_idx, role="outer inverse function", source_name=source_name, line=line)
        inner_symbol = _require_ref(refs, inner_idx, role="inner function", source_name=source_name, line=line)
        _require_callable(outer_symbol, source_name=source_name, line=line)
        _require_callable(inner_symbol, source_name=source_name, line=line)
        input_params, _ = _specialize_text_params(inner_symbol)
        output_params, _ = _specialize_text_params(outer_symbol)
        in_data = [param for param in input_params if not is_proof_param(param) and param.default is None]
        in_proofs = [param for param in input_params if is_proof_param(param)]
        out_data = [param for param in output_params if not is_proof_param(param) and param.default is None]
        out_proofs = [param for param in output_params if is_proof_param(param)]
        if len(in_data) != 1 or len(out_data) != 1:
            raise CompileError(
                f"Left-inverse prose requires unary functions (ignoring optional/proof params), "
                f"got '{inner_symbol.lean_name}' and '{outer_symbol.lean_name}'.",
                source=source_name,
                line=line,
            )
        if left_inverse_qual_pred_idx is not None:
            qual_pred_symbol = _require_ref(
                refs, left_inverse_qual_pred_idx, role="input qualifier predicate", source_name=source_name, line=line
            )
            _require_predicate(qual_pred_symbol, source_name=source_name, line=line)
            qual_pred_names = {qual_pred_symbol.local_name, registry.ref_for_lean(qual_pred_symbol)}
            if not in_proofs or not any(
                any(re.search(rf"\b{re.escape(pred_name)}\b", proof_param.type) for pred_name in qual_pred_names)
                for proof_param in in_proofs
            ):
                raise CompileError(
                    f"Left-inverse qualifier predicate '{qual_pred_symbol.lean_name}' is not reflected in "
                    f"'{inner_symbol.lean_name}' preconditions; annotate with `lean-name=\"...\" lean-signature=\"...\"`.",
                    source=source_name,
                    line=line,
                )
        x_param = in_data[0]
        input_var_type = x_param.type
        x_var = _clean_binder_name(x_param.name)
        binders = [f"({x_var} : {input_var_type})"]
        in_args = [x_var]
        for input_param in in_proofs:
            param_name = _clean_binder_name(input_param.name)
            param_type = re.sub(rf"\b{re.escape(x_param.name)}\b", x_var, input_param.type)
            binders.append(f"({param_name} : {param_type})")
            in_args.append(param_name)

        inner_ref = registry.ref_for_lean(inner_symbol)
        outer_ref = registry.ref_for_lean(outer_symbol)
        inner_call = f"{inner_ref} {' '.join(in_args)}"
        out_args = [f"({inner_call})"]

        out_x_name = out_data[0].name
        for proof_idx, out_proof in enumerate(out_proofs):
            expected_prop = re.sub(rf"\b{re.escape(out_x_name)}\b", f"({inner_call})", out_proof.type)
            expected_template = _normalize_prop_template(expected_prop, x_var)
            found_witness: _WitnessRecord | None = None
            for witness in reversed(witnesses):
                if witness.arg_type == input_var_type and witness.prop_template == expected_template:
                    found_witness = witness
                    break
            if found_witness is not None:
                out_args.append(f"({found_witness.theorem_name} {x_var})")
            else:
                hyp_name = "precondition" if len(out_proofs) == 1 else f"precondition{proof_idx + 1}"
                binders.append(f"({hyp_name} : {expected_prop})")
                out_args.append(hyp_name)

        name = explicit_name or f"{outer_symbol.local_name}_inverts_{inner_symbol.local_name}"
        signature = f"{' '.join(binders)} : {outer_ref} {' '.join(out_args)} = {x_var}"
        return make_theorem(name, signature)

    # Pattern 5: Zero-error grammar equivalence
    equiv_match = _RE_ZERO_ERROR_EQUIV.match(tagged)
    if equiv_match:
        if equiv_match.group("unique"):
            raise CompileError(
                "Unique-derivation clause cannot be compiled from prose alone because the derivation type "
                "is not declared as a compiled symbol; split the equivalence and uniqueness statements into "
                "separate `.theorem` blocks and annotate the uniqueness block with `lean-name=\"...\" lean-signature=\"...\"`.",
                source=source_name,
                line=line,
            )
        parser_symbol = _require_ref(
            refs, int(equiv_match.group("parser_r")), role="parser", source_name=source_name, line=line
        )
        if parser_symbol.effect != "parse":
            raise CompileError(
                f"Zero-error equivalence requires a `parse`-effect algorithm, but '{parser_symbol.lean_name}' has effect '{parser_symbol.effect}'.",
                source=source_name,
                line=line,
            )
        if equiv_match.group("in_r") is not None:
            _require_ref(refs, int(equiv_match.group("in_r")), role="input type", source_name=source_name, line=line)

        grammar_symbol = _require_ref(refs, int(equiv_match.group("gram_r")), role="grammar", source_name=source_name, line=line)
        if grammar_symbol.kind != "grammar":
            raise CompileError(
                f"Zero-error equivalence RHS expected a `grammar` symbol, but '{grammar_symbol.lean_name}' has kind '{grammar_symbol.kind}'.",
                source=source_name,
                line=line,
            )

        parser_params, _ = _specialize_text_params(parser_symbol)
        data_params = [param for param in parser_params if not is_proof_param(param)]
        if not data_params:
            raise CompileError(
                f"Parser '{parser_symbol.lean_name}' has no explicit input parameter.",
                source=source_name,
                line=line,
            )
        input_type = data_params[0].type or "String"

        flag_vals: dict[str, str] = {}
        raw_flags = equiv_match.group("flags") or ""
        for flag_match in _RE_FLAG_BINDING.finditer(raw_flags):
            raw_flag = (
                vars_list[int(flag_match.group("v"))]
                if flag_match.group("v") is not None
                else (flag_match.group("code") or flag_match.group("word") or "")
            )
            matched_param = _match_param_name(raw_flag, data_params[1:])
            if matched_param is None:
                raise CompileError(
                    f"Unknown parser flag '{raw_flag}' for '{parser_symbol.lean_name}'.",
                    source=source_name,
                    line=line,
                )
            flag_vals[matched_param.name] = flag_match.group("val").lower()

        call_args = ["input"]
        for extra_param in data_params[1:]:
            if extra_param.name in flag_vals:
                call_args.append(flag_vals[extra_param.name])
            elif extra_param.default is not None:
                continue
            else:
                raise CompileError(
                    f"Parser '{parser_symbol.lean_name}' requires parameter '{extra_param.name}' which is not bound in theorem prose.",
                    source=source_name,
                    line=line,
                )

        grammar_params, _ = _specialize_text_params(grammar_symbol)
        gram_data = [param for param in grammar_params if not is_proof_param(param)]
        if len(gram_data) > 1:
            raise CompileError(
                f"Grammar '{grammar_symbol.lean_name}' requires extra context parameters; use `lean-signature`.",
                source=source_name,
                line=line,
            )
        grammar_input_type = gram_data[0].type if gram_data else "String"
        ref_in = registry.find_refined_type(input_type)
        source_grammar = "input.val" if (ref_in is not None and grammar_input_type == _pred_carrier_type(ref_in)) else "input"

        parser_call = f"{registry.ref_for_lean(parser_symbol)} {' '.join(call_args)}"
        gram_call = f"{registry.ref_for_lean(grammar_symbol)} {source_grammar}"
        rhs = f'{source_grammar} = "" ∨ {gram_call}' if equiv_match.group("empty") else gram_call
        name = explicit_name or f"{parser_symbol.local_name}_zero_errors_iff_{_lower_first(grammar_symbol.local_name)}"
        signature = f"(input : {input_type}) : (∃ parsed, {parser_call} = ⟨some parsed, []⟩) ↔ {rhs}"
        return make_theorem(name, signature)

    raise CompileError(
        f"Unrecognized opted-in theorem prose: {tagged!r}. "
        "Use a supported theorem prose pattern or annotate with `lean-name=\"...\" lean-signature=\"...\"`.",
        source=source_name,
        line=line,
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
                    # Pure `<var lean-type="...">` is only a type hint, not an opt-in attribute.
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


def _collect_single_div_item(
    div_el: Element,
    non_theorem_ignored: frozenset[str],
    *,
    source_name: str,
) -> Element:
    """Return the sole non-ignored `<p>` or `<li>` item inside a prose `<div class=theorem>` block."""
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
    return items[0]


def _extract_theorem_prose(block_el: Element, non_theorem_ignored: frozenset[str]) -> str:
    """Extract normalized, Lean-doc-comment-safe prose from an enclosing theorem block element."""
    parts: list[str] = []

    def has_semantic_child(node: Element) -> bool:
        for sub_el in node.children:
            if isinstance(sub_el, Element):
                if sub_el.tag in ("a", "dfn", "var"):
                    return True
                if has_semantic_child(sub_el):
                    return True
        return False

    def walk(node: Element) -> None:
        for child in node.children:
            if isinstance(child, str):
                parts.append(child)
                continue
            if el_has_attr(child, "data-lean-ignore") or is_ignored(child, non_theorem_ignored):
                continue
            if child.tag in ("span", "div", "a") and child.classes and "marker" in child.classes:
                continue
            if child.tag == "a" and child.classes and "self-link" in child.classes:
                continue
            if child.tag == "br":
                parts.append(" ")
                continue
            if child.tag == "code" and not has_semantic_child(child):
                raw_text = el_text(child, non_theorem_ignored)
                code_text = clean_whitespace(raw_text)
                if not code_text and raw_text:
                    code_text = " "
                if code_text:
                    if "`" in code_text:
                        max_run = max(len(match.group(0)) for match in re.finditer(r"`+", code_text))
                        fence = "`" * (max_run + 1)
                        parts.append(f"{fence} {code_text} {fence}")
                    else:
                        parts.append(f"`{code_text}`")
                continue
            if child.tag == "sup":
                suppressed_text = clean_whitespace(el_text(child, non_theorem_ignored))
                if suppressed_text:
                    parts.append(f"^({suppressed_text})" if " " in suppressed_text else f"^{suppressed_text}")
                continue
            is_block = child.tag in ("p", "li", "div", "ul", "ol", "dl", "dt", "dd", "tr")
            if is_block:
                parts.append(" ")
            walk(child)
            if is_block:
                parts.append(" ")

    walk(block_el)
    text = clean_whitespace("".join(parts))
    text = re.sub(r"\s+([,.;:)])", r"\1", text)
    text = re.sub(r"\(\s+", "(", text)
    while "/-" in text or "-/" in text:
        text = text.replace("/-", "/ -").replace("-/", "- /")
    text = re.sub(r" {2,}", " ", text)
    return text.strip()


def compile_theorems(
    root: Element,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    *,
    theorem_class: str = "theorem",
    source_name: str = "<string>",
    namespace: str | None = None,
) -> list[CompiledTheorem]:
    """Compile all explicitly opted-in `.theorem` blocks in `root` into Lean challenge declarations (1 theorem per block)."""
    theorem_classes = frozenset({"theorem", theorem_class.lower()})
    non_theorem_ignored = ignored_classes - theorem_classes
    theorem_els = collect_opted_in_theorems(root, ignored_classes, theorem_class=theorem_class)
    all_theorems: list[CompiledTheorem] = []
    witnesses: list[_WitnessRecord] = []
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
            target_el = (
                _collect_single_div_item(theorem_el, non_theorem_ignored, source_name=source_name)
                if theorem_el.tag == "div"
                else theorem_el
            )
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
            theorem = _compile_prose_sentence(
                sentences[0],
                registry,
                source_name=source_name,
                line=line,
                namespace=namespace,
                explicit_name=explicit_name,
                witnesses=witnesses,
                anchor_id=container_id,
                prose=block_prose,
            )

        if theorem.name in seen_names:
            raise CompileError(
                f"Duplicate compiled theorem name '{theorem.name}' (previously defined at line {seen_names[theorem.name]}).",
                source=source_name,
                line=theorem.line,
            )
        seen_names[theorem.name] = theorem.line
        all_theorems.append(theorem)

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
