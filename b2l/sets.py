"""Spec-agnostic compilers for constants, sets, set families, enums, lookup tables, structs, units, and aliases."""

from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Any

from bikeshed import lean as bs_lean
from bikeshed.h.tree import Element

from .dom import (
    CompileError,
    Tok,
    clean_whitespace,
    dfn_names,
    direct_children,
    el_attr,
    el_has_attr,
    el_has_lean_attr,
    el_line,
    el_text,
    find_all,
    is_ignored,
    lean_char,
    lean_str,
    sanitize_ident,
    tokens_to_str,
    tokenize_inline,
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
    format_params_signature,
    is_value_identity_base_type,
    parse_lean_params,
    uint_bound,
)


def _split_after_copula(tokens: list[Tok], line: int, source: str) -> list[Tok]:
    """Return tokens after the defining copula (`consisting of`, `consists of`, `is defined as`, or `is`/`are`)."""
    dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn"), -1)
    search_start = dfn_idx + 1 if dfn_idx >= 0 else 0
    for pat in (r"\b(?:consisting\s+of|consists\s+of|is\s+defined\s+as)\b", r"\b(?:are|is)\b"):
        for idx in range(search_start, len(tokens)):
            token = tokens[idx]
            if token.kind != "text":
                continue
            match = re.search(pat, token.val, flags=re.I)
            if match:
                remaining = token.val[match.end() :].strip()
                rhs = ([Tok("text", remaining)] if remaining else []) + tokens[idx + 1 :]
                return _trim_first_sentence(rhs)
    raise CompileError(
        f"Missing defining copula ('is'/'are'/'consisting of') in {tokens_to_str(tokens)}",
        source=source,
        line=line,
    )


def _trim_first_sentence(tokens: list[Tok]) -> list[Tok]:
    """Keep tokens up to the first sentence-ending period."""
    out: list[Tok] = []
    for token in tokens:
        if token.kind == "text":
            match = re.search(r"\.(?:\s|$)", token.val)
            if match:
                pre = token.val[: match.start()].strip()
                if pre:
                    out.append(Tok("text", pre))
                break
        out.append(token)
    return out


def compile_const(
    p_el: Element,
    dfn_el: Element,
    symbol: Symbol,
    ignored_classes: frozenset[str],
    source: str,
) -> tuple[list[str], str]:
    """Compile a `lean-kind=const` definition (`The <dfn>X</dfn> is \"<code>...</code>\".`)."""
    line = el_line(dfn_el) or el_line(p_el)
    tokens = tokenize_inline(p_el, ignored_classes)
    rhs = _split_after_copula(tokens, line, source)
    explicit_type = el_attr(dfn_el, "data-lean-type") or el_attr(p_el, "data-lean-type")

    codes = [token for token in rhs if token.kind == "code"]
    code_points = [token for token in rhs if token.kind == "cp"]
    byte_tokens = [token for token in rhs if token.kind == "byte"]

    if len(codes) == 1 and not code_points and not byte_tokens:
        lean_type = explicit_type or "String"
        val_expr = lean_str(codes[0].val)
    elif len(code_points) == 1 and not codes and not byte_tokens:
        lean_type = explicit_type or "Char"
        val_expr = lean_char(int(code_points[0].meta["int"]))
    elif len(byte_tokens) == 1 and not codes and not code_points:
        lean_type = explicit_type or "UInt8"
        val_expr = f"0x{int(byte_tokens[0].meta['int']):02X}"
    else:
        plain = " ".join(token.val for token in rhs if token.kind == "text").strip(" .")
        int_match = re.match(r"^(-?(?:0x[0-9a-fA-F]+|\d+))$", plain)
        if int_match:
            lean_type = explicit_type or ("Int" if plain.startswith("-") else "Nat")
            val_expr = int_match.group(1)
        elif plain.lower() in ("true", "false"):
            lean_type = explicit_type or "Bool"
            val_expr = plain.lower()
        else:
            raise CompileError(
                f"Unrecognized constant definition for '{symbol.local_name}': {tokens_to_str(rhs)}",
                source=source,
                line=line,
            )

    symbol.type = lean_type
    symbol.return_type = lean_type
    lines = [
        f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
        f"def {symbol.local_name} : {lean_type} :=",
        f"  {val_expr}",
    ]
    return lines, lean_type


def _resolve_set_pred_ref(
    token: Tok,
    registry: SymbolRegistry,
    is_byte: bool,
    line: int,
    source: str,
    *,
    is_char_like: bool = False,
) -> str | None:
    symbol = registry.resolve_token(token, line, required=True)
    assert symbol is not None
    if symbol.kind == "type":
        # Domain type reference such as `a <a>code point</a> in the range ...`
        return None
    if symbol.kind in ("set", "set-family", "predicate"):
        fn = registry.ref_for_lean(symbol)
        # If this predicate expects `Char` / `CharLike` and we're compiling a `UInt8` set, convert via `Char.ofNat b.toNat`.
        exp = explicit_params(symbol.params)
        arg_type = exp[0].type if exp else "Char"
        _, symbol_char_like = extract_text_typeclasses(symbol.params)
        symbol_is_char = arg_type == "Char" or arg_type in symbol_char_like
        if is_byte and symbol_is_char:
            return f"{fn} (Char.ofNat {{v}}.toNat)"
        if not is_byte and arg_type == "UInt8":
            nat_expr = "CharLike.toNat {v}" if is_char_like else "{v}.toNat"
            return f"({nat_expr} ≤ 0xFF && {fn} (UInt8.ofNat ({nat_expr})))"
        return f"{fn} {{v}}"
    raise CompileError(
        f"Reference [{token.val}] resolved to non-predicate symbol '{symbol.lean_name}' (kind={symbol.kind})",
        source=source,
        line=line,
    )


def _format_disjunction(
    disjuncts: list[str],
    *,
    indent: str = "  ",
    cont_indent: str = "    ",
    max_line: int = 100,
) -> str:
    """Format a boolean `||` chain, wrapping onto indented `|| ...` lines when exceeding `max_line`."""
    single = " || ".join(disjuncts)
    if len(disjuncts) <= 1 or len(indent) + len(single) <= max_line:
        return single
    lines: list[str] = []
    cur = disjuncts[0]
    cur_prefix = indent
    for item in disjuncts[1:]:
        candidate = f"{cur} || {item}"
        if len(cur_prefix) + len(candidate) <= max_line:
            cur = candidate
        else:
            lines.append(cur)
            cur = f"|| {item}"
            cur_prefix = cont_indent
    lines.append(cur)
    return f"\n{cont_indent}".join(lines)


def compile_set_expr(
    tokens: list[Tok],
    var_name: str,
    is_byte: bool,
    registry: SymbolRegistry,
    line: int,
    source: str,
    *,
    is_char_like: bool = False,
    wrap: bool = False,
) -> str:
    """Compile a prose set expression (`U+XXXX`, `0xHH`, ranges, `not`, `excluding`, set refs) into Lean `Bool`."""
    to_nat = f"CharLike.toNat {var_name}" if is_char_like else f"{var_name}.toNat"
    clauses: list[list[Tok]] = []
    cur: list[Tok] = []
    for token in tokens:
        if token.kind == "text":
            pieces = re.split(r"\s*(?:,|;|\band\b|\bor\b)\s*", token.val.strip())
            for split_idx, piece in enumerate(pieces):
                if split_idx > 0 and cur:
                    clauses.append(cur)
                    cur = []
                part = piece.strip().rstrip(".")
                if part:
                    cur.append(Tok("text", part))
        else:
            cur.append(token)
    if cur:
        clauses.append(cur)

    disjuncts: list[str] = []
    in_excluding = False

    def atom_val(inner_token: Tok) -> int:
        return int(inner_token.meta["int"])

    for clause in clauses:
        lits = [inner_token for inner_token in clause if inner_token.kind in ("cp", "byte")]
        refs = [inner_token for inner_token in clause if inner_token.kind == "ref"]
        text = " ".join(inner_token.val.lower() for inner_token in clause if inner_token.kind == "text").strip(" .")

        if text in ("", "inclusive") and not lits and not refs:
            continue

        # Handle `excluding <ref | lit | range>` (or continuation after `excluding X and Y`)
        if ("excluding" in text or in_excluding) and (refs or lits):
            excl_idx = next(
                (i for i, inner_token in enumerate(clause) if inner_token.kind == "text" and "excluding" in inner_token.val.lower()),
                -1,
            )
            # Only treat the whole clause as an exclusion if `excluding` is at the start or we are continuing `in_excluding`
            pre_excl_items = [inner_token for inner_token in clause[:excl_idx] if inner_token.kind in ("cp", "byte", "ref")] if excl_idx >= 0 else []
            if not pre_excl_items:
                in_excluding = True
                excls: list[str] = []
                for ref_token in refs:
                    template = _resolve_set_pred_ref(ref_token, registry, is_byte, line, source, is_char_like=is_char_like)
                    if template is None:
                        raise CompileError(
                            f"Cannot exclude non-predicate reference [{ref_token.val}] in {tokens_to_str(clause)}",
                            source=source,
                            line=line,
                        )
                    excls.append(f"!({template.format(v=var_name)})")
                if len(lits) == 2 and ("to" in text or "range" in text):
                    low, high = atom_val(lits[0]), atom_val(lits[1])
                    if is_byte:
                        excls.append(f"!(0x{low:02X} ≤ {var_name} && {var_name} ≤ 0x{high:02X})")
                    else:
                        excls.append(f"!(0x{low:04X} ≤ {to_nat} && {to_nat} ≤ 0x{high:04X})")
                else:
                    for lt in lits:
                        v = atom_val(lt)
                        if is_byte:
                            excls.append(f"{var_name} != 0x{v:02X}")
                        elif is_char_like:
                            excls.append(f"{to_nat} != 0x{v:04X}")
                        elif v in (0x00, 0x7F) or v > 0x7E:
                            excls.append(f"{var_name} != '\\x00'" if v == 0 else f"{var_name}.toNat != 0x{v:04X}")
                        else:
                            excls.append(f"{var_name} != {lean_char(v)}")
                if not disjuncts:
                    raise CompileError(f"Excluding clause with no base clause: {tokens_to_str(clause)}", source=source, line=line)
                last = disjuncts[-1]
                if last.startswith("(") and last.endswith(")"):
                    disjuncts[-1] = last[:-1] + " && " + " && ".join(excls) + ")"
                else:
                    disjuncts[-1] = "(" + last + " && " + " && ".join(excls) + ")"
                continue

        in_excluding = False

        # Handle `excluding` inline with a range on the same clause (e.g. `range ... excluding <ref>`)
        inline_excls: list[str] = []
        active_refs = list(refs)
        if "excluding" in text and lits and refs:
            excl_idx = next(
                (i for i, inner_token in enumerate(clause) if inner_token.kind == "text" and "excluding" in inner_token.val.lower()),
                len(clause),
            )
            active_refs = [inner_token for inner_token in clause[:excl_idx] if inner_token.kind == "ref"]
            for ref_token in clause[excl_idx:]:
                if ref_token.kind == "ref":
                    template = _resolve_set_pred_ref(ref_token, registry, is_byte, line, source, is_char_like=is_char_like)
                    if template is not None:
                        inline_excls.append(f"!({template.format(v=var_name)})")

        # Filter out pure domain-type refs (e.g. `a <a>code point</a> in the range ...`)
        pred_refs: list[str] = []
        for ref_token in active_refs:
            template = _resolve_set_pred_ref(ref_token, registry, is_byte, line, source, is_char_like=is_char_like)
            if template is not None:
                pred_refs.append(template.format(v=var_name))

        if "greater than" in text and len(lits) == 1:
            v = atom_val(lits[0])
            base = f"{var_name} > 0x{v:02X}" if is_byte else f"{to_nat} > 0x{v:04X}"
            if inline_excls:
                base = "(" + base + " && " + " && ".join(inline_excls) + ")"
            disjuncts.append(base)
        elif "less than" in text and len(lits) == 1:
            v = atom_val(lits[0])
            base = f"{var_name} < 0x{v:02X}" if is_byte else f"{to_nat} < 0x{v:04X}"
            if inline_excls:
                base = "(" + base + " && " + " && ".join(inline_excls) + ")"
            disjuncts.append(base)
        elif len(lits) == 2 and ("to" in text or "range" in text):
            low, high = atom_val(lits[0]), atom_val(lits[1])
            if is_byte:
                base = f"(0x{low:02X} ≤ {var_name} && {var_name} ≤ 0x{high:02X})"
            else:
                base = f"(0x{low:04X} ≤ {to_nat} && {to_nat} ≤ 0x{high:04X})"
            if inline_excls:
                base = base[:-1] + " && " + " && ".join(inline_excls) + ")"
            disjuncts.append(base)
        elif len(lits) == 1 and not pred_refs:
            v = atom_val(lits[0])
            if is_byte:
                disjuncts.append(f"{var_name} == 0x{v:02X}")
            elif is_char_like:
                # Compare via numeric value so out-of-range literals never clamp via `Char.ofNat`.
                disjuncts.append(f"{to_nat} == 0x{v:04X}")
            elif v in (0x00, 0x7F) or v > 0x7E:
                disjuncts.append(f"{var_name} == '\\x00'" if v == 0 else f"{var_name}.toNat == 0x{v:04X}")
            else:
                disjuncts.append(f"{var_name} == {lean_char(v)}")
        elif len(pred_refs) == 1 and not lits:
            negated = bool(re.search(r"\bnot\b", text))
            expr = f"!({pred_refs[0]})" if negated else pred_refs[0]
            if inline_excls:
                expr = "(" + expr + " && " + " && ".join(inline_excls) + ")"
            disjuncts.append(expr)
        else:
            raise CompileError(f"Unrecognized set clause: {tokens_to_str(clause)}", source=source, line=line)

    if not disjuncts:
        raise CompileError(f"Empty set expression from {tokens_to_str(tokens)}", source=source, line=line)
    return _format_disjunction(disjuncts) if wrap else " || ".join(disjuncts)


def compile_set(
    p_el: Element,
    dfn_el: Element,
    symbol: Symbol,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
    *,
    scope_elem_type: str | None = None,
    scope_params: str | None = None,
) -> list[str]:
    """Compile a `lean-kind=set` predicate definition."""
    line = el_line(dfn_el) or el_line(p_el)
    tokens = tokenize_inline(p_el, ignored_classes)
    rhs = _split_after_copula(tokens, line, source)

    params_str = el_attr(dfn_el, "data-lean-params") or el_attr(p_el, "data-lean-params") or scope_params
    elem_type = el_attr(dfn_el, "data-lean-type") or el_attr(p_el, "data-lean-type") or scope_elem_type

    params: list[ParamSpec]
    is_char_like = False
    if params_str:
        params = parse_lean_params(params_str)
        _, char_like_set = extract_text_typeclasses(params)
        exp = explicit_params(params)
        if not exp:
            raise CompileError(
                f"Set '{symbol.local_name}' `lean-params` must include an explicit element parameter: {params_str!r}",
                source=source,
                line=line,
            )
        var_name = exp[0].name
        elem_type = exp[0].type or "Char"
        is_char_like = elem_type in char_like_set
        is_byte = elem_type == "UInt8"
    elif elem_type in ("CharLike", "Bikeshed2Lean.CharLike"):
        params = [
            ParamSpec(name="CharType", type="Type", implicit=True, raw_binder="{CharType : Type}"),
            ParamSpec(name="", type="CharLike CharType", instance=True, raw_binder="[CharLike CharType]"),
            ParamSpec(name="char", type="CharType"),
        ]
        var_name = "char"
        is_char_like = True
        is_byte = False
    else:
        if not elem_type:
            # Infer `UInt8` iff the RHS contains byte literals (`0xHH`) or links to a `UInt8` type.
            has_bytes = any(token.kind == "byte" for token in rhs)
            has_byte_type = False
            for token in rhs:
                if token.kind == "ref":
                    ref_symbol = registry.resolve_token(token, line, required=False)
                    if ref_symbol and ref_symbol.kind == "type" and ref_symbol.lean_name == "UInt8":
                        has_byte_type = True
                        break
            elem_type = "UInt8" if (has_bytes or has_byte_type) else "Char"
        is_byte = elem_type == "UInt8"
        var_name = "byte" if is_byte else "char"
        params = [ParamSpec(name=var_name, type=elem_type)]

    expr = compile_set_expr(rhs, var_name, is_byte, registry, line, source, is_char_like=is_char_like, wrap=True)
    # Record contiguous single-range bounds if this set is a single `[lo, hi]` range (used for range-to-range char maps).
    rhs_lits = [int(token.meta["int"]) for token in rhs if token.kind in ("cp", "byte")]
    rhs_refs = [
        token
        for token in rhs
        if token.kind == "ref" and ((resolved_symbol := registry.resolve_token(token, line, required=False)) is None or resolved_symbol.kind != "type")
    ]
    if len(rhs_lits) == 2 and not rhs_refs and "to" in " ".join(token.val.lower() for token in rhs if token.kind == "text"):
        symbol.unit_meta = {"range": [rhs_lits[0], rhs_lits[1]]}
    symbol.params = params
    symbol.return_type = "Bool"
    symbol.type = format_function_type(params, "Bool")
    binders = format_params_signature(params)
    return [
        f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
        f"def {symbol.local_name} {binders} : Bool :=",
        f"  {expr}",
    ]


def emit_refinement_struct(
    symbol: Symbol,
    source: str,
    line: int,
    *,
    registry: SymbolRegistry | None = None,
) -> list[str]:
    """Emit a proof-carrying refinement structure and standard instances for a `lean-refined-type` predicate/set."""
    assert symbol.refined_type is not None
    rname = symbol.refined_type
    base_type = symbol.refined_base
    if not base_type:
        sl_map, _ = extract_text_typeclasses(symbol.params)
        exp = explicit_params(symbol.params)
        if exp and exp[-1].type in sl_map:
            base_type = "String"
        elif exp and exp[-1].type:
            base_type = exp[-1].type
        else:
            base_type = "String"
        symbol.refined_base = base_type
    pred = symbol.local_name
    out = [
        "",
        f"/-- Refinement type compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
        f"structure {rname} where",
        f"  val : {base_type}",
        f"  valid : {pred} val = true := by decide",
        "",
        f"@[ext] theorem {rname}.ext {{left right : {rname}}} (eqVal : left.val = right.val) : left = right := by",
        "  cases left; cases right; cases eqVal; rfl",
        "",
        f"instance : DecidableEq {rname} := fun left right =>",
        "  match decEq left.val right.val with",
        "  | isTrue eqVal => isTrue (by cases left; cases right; cases eqVal; rfl)",
        f"  | isFalse neqVal => isFalse (fun eqProof => neqVal (congrArg {rname}.val eqProof))",
    ]
    if is_value_identity_base_type(base_type, registry):
        out.extend(
            [
                "",
                f"instance : Bikeshed2Lean.ValueIdentity {rname} where",
            ]
        )
    out.extend(
        [
            "",
            f"instance : Repr {rname} where",
            "  reprPrec value prec := reprPrec value.val prec",
            "",
            f"instance : Coe {rname} {base_type} := ⟨{rname}.val⟩",
            "",
            f"def {rname}.of? (value : {base_type}) : Option {rname} :=",
            f"  if valid : {pred} value = true then some ⟨value, valid⟩ else none",
        ]
    )
    base_ref_sym = registry.find_refined_type(base_type) if registry is not None else None
    if base_type == "String" or (base_ref_sym is not None and base_ref_sym.refined_base == "String"):
        out.extend(
            [
                "",
                f"@[simp] def {rname}.toList (str : {rname}) : List Char :=",
                "  str.val.toList",
            ]
        )
    return out


def compile_set_family(
    family_name: str,
    members: list[tuple[Symbol, str]],  # (set_sym, ctor_name)
    elem_type: str,
    deriving: str,
    source: str,
) -> list[str]:
    """Emit `inductive <Family>` + `<Family>.contains : <Family> → <ElemType> → Bool`."""
    lines = [
        f"/-- Set family enum generated from `{source}` `{family_name}` set-family definitions. -/",
        f"inductive {family_name} where",
    ]
    for _, ctor in members:
        lines.append(f"  | {ctor}")
    lines.append(f"  deriving {deriving}")
    if "DecidableEq" in deriving or "BEq" in deriving:
        lines.append("")
        lines.append(f"instance : Bikeshed2Lean.ValueIdentity {family_name} where")
    lines.append("")
    lines.append(f"def {family_name}.contains : {family_name} → {elem_type} → Bool")
    for symbol, ctor in members:
        lines.append(f"  | .{ctor} => {symbol.local_name}")
    return lines


def compile_enum(
    container_el: Element,
    enum_name: str,
    ctors: list[CtorSpec],
    spec_name_fn: str | None,
    deriving: str,
    source: str,
) -> list[str]:
    """Emit `inductive <Enum>` (and optional `<Enum>.<specNameFn>`) from discovered `<dfn>` entries."""
    line = el_line(container_el)
    if not ctors:
        raise CompileError(f"Empty enum '{enum_name}' has no `<dfn>` entries.", source=source, line=line)
    lines = [
        f"/-- Compiled from `{source}`:L{line}. -/",
        f"inductive {enum_name} where",
    ]
    for ctor in ctors:
        lines.append(f"  | {ctor.ctor}")
    lines.append(f"  deriving {deriving}")
    if "DecidableEq" in deriving or "BEq" in deriving:
        lines.append("")
        lines.append(f"instance : Bikeshed2Lean.ValueIdentity {enum_name} where")
    if spec_name_fn:
        lines.append("")
        lines.append(f"def {enum_name}.{spec_name_fn} : {enum_name} → String")
        for ctor in ctors:
            lines.append(f"  | .{ctor.ctor} => {lean_str(ctor.text)}")
    return lines


def _format_table_val(raw_text: str, val_type: str, line: int, source: str) -> str:
    text = clean_whitespace(raw_text).strip()
    is_opt = val_type.startswith("Option ")
    inner_type = val_type[len("Option ") :].strip() if is_opt else val_type
    if text.lower() == "null":
        if not is_opt:
            raise CompileError(
                f"Table cell 'null' incompatible with non-Option type '{val_type}'",
                source=source,
                line=line,
            )
        return "none"
    if inner_type == "String":
        val = lean_str(text.strip('"'))
    elif inner_type in ("Nat", "Int") or uint_bound(inner_type) is not None:
        if not re.match(r"^-?(?:0x[0-9a-fA-F]+|\d+)$", text):
            raise CompileError(
                f"Expected numeric table value for type '{inner_type}', got {text!r}",
                source=source,
                line=line,
            )
        val = text
    elif inner_type == "Bool":
        low = text.lower()
        if low not in ("true", "false"):
            raise CompileError(f"Expected Bool table value, got {text!r}", source=source, line=line)
        val = low
    else:
        val = text
    return f"some {val}" if is_opt else val


@dataclass
class LookupTableMeta:
    """Inferred structural and type metadata for a `lean-kind=lookup-table` `<table>`."""

    key_col: int
    val_col: int
    key_symbol: Symbol | None
    val_symbol: Symbol | None
    key_type: str
    val_type: str
    default_val: str | None


def _split_token_sentences(tokens: list[Tok]) -> list[list[Tok]]:
    """Split an inline token stream into sentences at `.` boundaries."""
    sentences: list[list[Tok]] = []
    cur: list[Tok] = []
    for token in tokens:
        if token.kind == "text" and re.search(r"\.(?:\s|$)", token.val):
            parts = re.split(r"\.(?:\s+|$)", token.val)
            for idx, part in enumerate(parts):
                if part.strip():
                    cur.append(Tok("text", part.strip()))
                if idx < len(parts) - 1:
                    if cur:
                        sentences.append(cur)
                        cur = []
        else:
            cur.append(token)
    if cur:
        sentences.append(cur)
    return sentences


def _infer_type_from_tokens(
    tokens: list[Tok],
    skip_ids: set[str],
    registry: SymbolRegistry,
    line: int,
) -> tuple[str | None, bool]:
    """Infer `(base_lean_type, mentions_null)` from a defining prose clause."""
    text = " ".join(token.val.lower() for token in tokens if token.kind == "text")
    mentions_null = bool(re.search(r"\bnull\b", text))
    for token in tokens:
        if token.kind == "ref":
            ref_symbol = registry.resolve_token(token, line, required=False)
            if ref_symbol is None or ref_symbol.id in skip_ids:
                continue
            if ref_symbol.value_type:
                return ref_symbol.value_type, mentions_null
            if ref_symbol.refined_type:
                return registry.ref_for_lean_refined(ref_symbol), mentions_null
            if ref_symbol.kind in ("type", "struct", "enum", "sum", "set-family"):
                return registry.ref_for_lean(ref_symbol), mentions_null
    if re.search(r"\b16-bit\s+unsigned\s+integer\b", text):
        return "UInt16", mentions_null
    if re.search(r"\b32-bit\s+unsigned\s+integer\b", text):
        return "UInt32", mentions_null
    if re.search(r"\b8-bit\s+unsigned\s+integer\b|\bbyte\b", text):
        return "UInt8", mentions_null
    if re.search(r"\bnon-?negative\s+integer\b", text):
        return "Nat", mentions_null
    if re.search(r"\bboolean\b", text):
        return "Bool", mentions_null
    if re.search(r"\bstring\b", text):
        return "String", mentions_null
    return None, mentions_null


def _infer_cell_type(cells: list[tuple[str, bool]]) -> tuple[str, bool]:
    """Infer `(inner_type, has_null)` from raw `(text, is_quoted)` table cells."""
    has_null = any(text.strip().lower() == "null" for text, _ in cells)
    non_null = [(text.strip(), quoted) for text, quoted in cells if text.strip().lower() != "null"]
    if not non_null:
        return "Nat", True
    if any(quoted for _, quoted in non_null):
        return "String", has_null
    if all(re.match(r"^-?(?:0x[0-9a-fA-F]+|\d+)$", text) for text, _ in non_null):
        return ("Int" if any(text.startswith("-") for text, _ in non_null) else "Nat"), has_null
    if all(text.lower() in ("true", "false") for text, _ in non_null):
        return "Bool", has_null
    return "String", has_null


def _slice_dfn_clause(p_el: Element, dfn_id: str, ignored_classes: frozenset[str]) -> list[Tok]:
    """Return tokens after `<dfn id=dfn_id>` up to the next `<dfn>` or sentence boundary."""
    tokens = tokenize_inline(p_el, ignored_classes)
    for sentence in _split_token_sentences(tokens):
        idx = next((i for i, token in enumerate(sentence) if token.kind == "dfn" and token.meta.get("id") == dfn_id), -1)
        if idx >= 0:
            out: list[Tok] = []
            for token in sentence[idx + 1 :]:
                if token.kind == "dfn":
                    break
                out.append(token)
            return out
    return []


def _extract_prose_fallback(
    p_els: list[Element],
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    line: int,
) -> tuple[bool, str | None, str | None]:
    """Inspect prose paragraphs for a lookup-table fallback (`for any other ... is <val>`).

    Returns `(is_null_fallback, raw_literal, lean_expr)`.
    """
    seen_ids: set[int] = set()
    for p_el in p_els:
        if id(p_el) in seen_ids:
            continue
        seen_ids.add(id(p_el))
        tokens = tokenize_inline(p_el, ignored_classes)
        for sentence in _split_token_sentences(tokens):
            sent_text = " ".join(token.val.lower() for token in sentence if token.kind == "text")
            if not re.search(r"\b(?:for\s+any\s+other|otherwise)\b", sent_text):
                continue
            # Scan tokens after `for any other` / `otherwise`, then after `is`
            found_keyword = False
            after_keyword: list[Tok] = []
            for token in sentence:
                if not found_keyword and token.kind == "text":
                    match = re.search(r"\b(?:for\s+any\s+other|otherwise)\b", token.val, flags=re.I)
                    if match:
                        remaining = token.val[match.end() :].strip()
                        if remaining:
                            after_keyword.append(Tok("text", remaining))
                        found_keyword = True
                        continue
                elif found_keyword:
                    after_keyword.append(token)
            found_is = False
            after_is: list[Tok] = []
            for token in after_keyword:
                if not found_is and token.kind == "text":
                    is_match = re.search(r"\bis\b", token.val, flags=re.I)
                    if is_match:
                        remaining = token.val[is_match.end() :].strip()
                        if remaining:
                            after_is.append(Tok("text", remaining))
                        found_is = True
                        continue
                elif found_is:
                    after_is.append(token)
            if not after_is:
                continue
            tail_text = " ".join(token.val.lower() for token in after_is if token.kind == "text").strip(" .")
            if re.search(r"\bnull\b", tail_text):
                return True, None, None
            for token in after_is:
                if token.kind == "code":
                    return False, token.val, None
                if token.kind == "ref":
                    resolved_symbol = registry.resolve_token(token, line, required=False)
                    if resolved_symbol is not None and resolved_symbol.kind in ("const", "enum"):
                        return False, None, registry.ref_for_lean(resolved_symbol)
            literal_match = re.search(r"\b(true|false|-?0x[0-9a-fA-F]+|-?\d+)\b", tail_text)
            if literal_match:
                return False, literal_match.group(1), None
    return False, None, None


def infer_lookup_table_meta(
    table_el: Element,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
    dfn_p_map: dict[str, Element],
    prev_p: Element | None,
) -> LookupTableMeta:
    """Infer lookup-table columns, key/value symbols, types, and fallback from `<th><a>`, prose, and cells."""
    line = el_line(table_el)
    header_symbols: list[tuple[int, Symbol]] = []
    for tr in find_all(table_el, "tr", ignored_classes):
        th_els = direct_children(tr, "th", ignored_classes)
        if not th_els:
            continue
        for c_idx, th in enumerate(th_els):
            for a_el in find_all(th, "a", ignored_classes):
                resolved_symbol = registry.resolve_href(a_el.get("href") or "")
                if resolved_symbol is not None and resolved_symbol.spec == registry.current_spec:
                    header_symbols.append((c_idx, resolved_symbol))
                    break
        break

    key_col = 0
    val_col = 1
    key_symbol: Symbol | None = None
    val_symbol: Symbol | None = None
    if len(header_symbols) >= 2:
        key_col, key_symbol = header_symbols[0]
        val_col, val_symbol = header_symbols[1]
    elif len(header_symbols) == 1:
        cell0, first_sent = header_symbols[0]
        if cell0 == 0:
            key_col, key_symbol = 0, first_sent
            val_col, val_symbol = 1, None
        else:
            key_col, key_symbol = 0, None
            val_col, val_symbol = cell0, first_sent

    # Collect raw cells `(text, is_quoted)` for cell-level type fallback
    key_cells: list[tuple[str, bool]] = []
    val_cells: list[tuple[str, bool]] = []
    for tr in find_all(table_el, "tr", ignored_classes):
        td_els = direct_children(tr, "td", ignored_classes)
        if not td_els or max(key_col, val_col) >= len(td_els):
            continue
        k_raw = clean_whitespace(el_text(td_els[key_col], ignored_classes))
        v_raw = clean_whitespace(el_text(td_els[val_col], ignored_classes))
        k_quoted = ('"' in k_raw) or bool(find_all(td_els[key_col], "code", ignored_classes))
        v_quoted = ('"' in v_raw) or bool(find_all(td_els[val_col], "code", ignored_classes))
        key_cells.append((k_raw.strip('"'), k_quoted))
        val_cells.append((v_raw.strip('"'), v_quoted))

    skip_ids: set[str] = set()
    if key_symbol is not None:
        skip_ids.add(key_symbol.id)
    if val_symbol is not None:
        skip_ids.add(val_symbol.id)

    # Infer key type from key_sym's defining clause, falling back to key cells
    key_type: str | None = None
    if key_symbol is not None and key_symbol.id in dfn_p_map:
        k_clause = _slice_dfn_clause(dfn_p_map[key_symbol.id], key_symbol.id, ignored_classes)
        key_type, _ = _infer_type_from_tokens(k_clause, skip_ids, registry, line)
    if key_type is None:
        key_type, _ = _infer_cell_type(key_cells)

    # Infer value type from val_sym's defining clause, cells, and prose fallback
    val_base: str | None = None
    val_mentions_null = False
    if val_symbol is not None and val_symbol.id in dfn_p_map:
        v_clause = _slice_dfn_clause(dfn_p_map[val_symbol.id], val_symbol.id, ignored_classes)
        val_base, val_mentions_null = _infer_type_from_tokens(v_clause, skip_ids, registry, line)

    cell_val_base, cell_val_null = _infer_cell_type(val_cells)
    if val_base is None:
        val_base = cell_val_base

    prose_paragraphs: list[Element] = []
    if val_symbol is not None and val_symbol.id in dfn_p_map:
        prose_paragraphs.append(dfn_p_map[val_symbol.id])
    if prev_p is not None:
        prose_paragraphs.append(prev_p)
    prose_null, fallback_raw, fallback_lean = _extract_prose_fallback(prose_paragraphs, registry, ignored_classes, line)

    is_opt = val_mentions_null or cell_val_null or prose_null
    val_type = f"Option {val_base}" if (is_opt and not val_base.startswith("Option ")) else val_base

    default_val: str | None = None
    if not val_type.startswith("Option "):
        if fallback_lean is not None:
            default_val = fallback_lean
        elif fallback_raw is not None:
            default_val = _format_table_val(fallback_raw, val_type, line, source)

    return LookupTableMeta(
        key_col=key_col,
        val_col=val_col,
        key_symbol=key_symbol,
        val_symbol=val_symbol,
        key_type=key_type,
        val_type=val_type,
        default_val=default_val,
    )


def compile_lookup_table(
    table_el: Element,
    meta: LookupTableMeta,
    ignored_classes: frozenset[str],
    source: str,
    registry: SymbolRegistry | None = None,
) -> list[str]:
    """Compile a `lean-kind=lookup-table` `<table>` into key membership predicate and/or lookup function."""
    line = el_line(table_el)
    key_col = meta.key_col
    val_col = meta.val_col
    key_symbol = meta.key_symbol
    val_symbol = meta.val_symbol
    key_type = meta.key_type
    val_type = meta.val_type
    key_ref = registry.find_refined_type(key_type) if registry is not None else None
    key_match_expr = "key.val" if key_ref is not None else "key"
    key_fmt_type = (key_ref.refined_base or "String") if key_ref is not None else key_type

    rows: list[tuple[str, str, int]] = []
    for tr in find_all(table_el, "tr", ignored_classes):
        td_els = direct_children(tr, "td", ignored_classes)
        if not td_els or max(key_col, val_col) >= len(td_els):
            continue
        k_text = clean_whitespace(el_text(td_els[key_col], ignored_classes)).strip('"')
        v_text = clean_whitespace(el_text(td_els[val_col], ignored_classes))
        rows.append((k_text, v_text, el_line(tr) or line))

    if not rows:
        raise CompileError("Lookup table contains no data rows.", source=source, line=line)

    out: list[str] = []
    if val_symbol is not None:
        val_symbol.params = [ParamSpec(name="key", type=key_type)]
        val_symbol.return_type = val_type
        val_symbol.type = f"{key_type} → {val_type}"
        out.append(f"/-- Compiled from `{source}`:L{line} (`#{val_symbol.id}`). -/")
        out.append(f"def {val_symbol.local_name} (key : {key_type}) : {val_type} :=")
        out.append(f"  match {key_match_expr} with")
        for k_text, v_text, rline in rows:
            k_lit = _format_table_val(k_text, key_fmt_type, rline, source)
            v_lit = _format_table_val(v_text, val_type, rline, source)
            out.append(f"  | {k_lit} => {v_lit}")
        if val_type.startswith("Option "):
            out.append("  | _ => none")
        else:
            if meta.default_val is None:
                raise CompileError(
                    f"Non-Option lookup table '{val_symbol.local_name}' requires a prose fallback sentence "
                    "(e.g. 'for any other ... is <value>') or an Option value type.",
                    source=source,
                    line=line,
                )
            out.append(f"  | _ => {meta.default_val}")
        out.append("")

    if key_symbol is not None:
        key_symbol.params = [ParamSpec(name="key", type=key_type)]
        key_symbol.return_type = "Bool"
        key_symbol.type = f"{key_type} → Bool"
        out.append(f"/-- Compiled from `{source}`:L{line} (`#{key_symbol.id}`). -/")
        out.append(f"def {key_symbol.local_name} (key : {key_type}) : Bool :=")
        checks = [
            f"{key_match_expr} == {_format_table_val(k_text, key_fmt_type, rline, source)}"
            for k_text, _, rline in rows
        ]
        out.append("  " + _format_disjunction(checks))
        out.append("")

    return out


def infer_field_spec(
    p_el: Element,
    dfn_el: Element,
    struct_name: str,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> FieldSpec:
    """Parse a struct field `<p>` (`A <Struct>'s <dfn for=...> is [either null or] a <Type>. It is initially ...`)."""
    line = el_line(dfn_el) or el_line(p_el)
    raw_field = el_attr(dfn_el, "data-lean-field")
    if not raw_field:
        names = dfn_names(dfn_el, ignored_classes)
        raw_field = sanitize_ident(bs_lean.deriveLeanName(names[0], "const") if names else "field")
    else:
        raw_field = sanitize_ident(raw_field)

    # P14 Part 1a: When `p_el` is a `<dd>`, inspect only its first `<p>` child so inline
    # `.invariant` blocks or note tables inside `<dd>` never hijack field types or defaults.
    tok_el = p_el
    if p_el.tag == "dd":
        dd_ps = direct_children(p_el, "p", ignored_classes)
        if dd_ps:
            tok_el = dd_ps[0]
    tokens = tokenize_inline(tok_el, ignored_classes)
    explicit_type = el_attr(dfn_el, "data-lean-type") or el_attr(p_el, "data-lean-type")

    # Split into defining sentence and optional `It is initially ...` sentence
    dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn"), None)
    after = tokens[dfn_idx + 1 :] if dfn_idx is not None else tokens
    sent1: list[Tok] = []
    sent2: list[Tok] = []
    in_sent2 = False
    for token in after:
        if not in_sent2 and token.kind == "text":
            match = re.search(r"\.\s*", token.val)
            if match:
                pre = token.val[: match.start()].strip()
                post = token.val[match.end() :].strip()
                if pre:
                    sent1.append(Tok("text", pre))
                if post:
                    sent2.append(Tok("text", post))
                in_sent2 = True
                continue
        if in_sent2:
            sent2.append(token)
        else:
            sent1.append(token)

    if explicit_type:
        field_type = explicit_type
    else:
        sent1_text = " ".join(token.val.lower() for token in sent1 if token.kind == "text")
        is_opt = bool(re.search(r"\bnull\s+or\b|\bor\s+null\b", sent1_text))
        is_list = False
        base_type: str | None = None
        for token in sent1:
            if token.kind == "ref":
                ref_symbol = registry.resolve_token(token, line, required=False)
                if ref_symbol is None:
                    continue
                if ref_symbol.value_type:
                    base_type = ref_symbol.value_type
                    break
                if ref_symbol.refined_type:
                    base_type = registry.ref_for_lean_refined(ref_symbol)
                    break
                if ref_symbol.kind in ("type", "struct", "enum", "sum", "set-family"):
                    if ref_symbol.lean_name == "List":
                        is_list = True
                        continue
                    base_type = registry.ref_for_lean(ref_symbol)
                    break
        if base_type is None:
            if re.search(r"\b(?:a\s+)?non-?negative\s+integer\b", sent1_text):
                base_type = "Nat"
            elif re.search(r"\b(?:a\s+)?byte\b", sent1_text):
                base_type = "UInt8"
            elif re.search(r"\b(?:a\s+)?boolean\b", sent1_text):
                base_type = "Bool"
            elif re.search(r"\b(?:a\s+)?(?:code\s+point|scalar\s+value)\b", sent1_text):
                base_type = "Char"
            elif re.search(r"\b(?:a\s+)?string\b", sent1_text):
                base_type = "String"
        if base_type is None:
            raise CompileError(
                f"Cannot infer Lean type for struct field '{struct_name}.{raw_field}'; add `lean-type=\"...\"`.",
                source=source,
                line=line,
            )
        if is_list:
            base_type = f"List {base_type}"
        field_type = f"Option {base_type}" if is_opt else base_type

    refined_symbol = registry.find_refined_type(field_type)
    sum_symbol = registry.find_sum_type(field_type)
    default_expr: str | None = None
    # Search second sentence (`It is initially ...`) or `, initially ...` in the defining sentence
    init_tokens = sent2 if any(token.kind == "text" and "initially" in token.val.lower() for token in sent2) else sent1
    sent2_text = " ".join(token.val.lower() for token in init_tokens if token.kind == "text").strip(" .")
    s2_codes = [token for token in init_tokens if token.kind == "code"]
    s2_bytes = [token for token in init_tokens if token.kind == "byte"]
    if "initially" in sent2_text:
        after_init = sent2_text.split("initially", 1)[1].strip(" ,.")
        if "empty string" in after_init:
            if refined_symbol is not None and (refined_symbol.refined_base or "String") == "String":
                default_expr = f"{field_type}.empty" if refined_symbol.spec != registry.current_spec else '⟨"", rfl⟩'
            else:
                default_expr = '""'
        elif "null" in after_init:
            default_expr = "none"
        elif "false" in after_init:
            default_expr = "false"
        elif "true" in after_init:
            default_expr = "true"
        elif "« »" in after_init or "empty list" in after_init or after_init == "empty":
            if sum_symbol is not None and sum_symbol.ctors:
                list_ctor = next((ctor for ctor in sum_symbol.ctors if ctor.is_list), None)
                default_expr = f".{list_ctor.ctor} []" if list_ctor is not None else "[]"
            else:
                default_expr = '""' if field_type == "String" else "[]"
        elif s2_codes:
            lit = lean_str(s2_codes[0].val)
            default_expr = f"⟨{lit}, rfl⟩" if (refined_symbol is not None and (refined_symbol.refined_base or "String") == "String") else lit
        elif s2_bytes and not after_init:
            default_expr = s2_bytes[0].val
        else:
            num_match = re.search(r"^(0x[0-9a-f]+|-?\d+)\b", after_init, flags=re.I)
            if num_match:
                default_expr = num_match.group(1)
            elif s2_bytes:
                default_expr = s2_bytes[0].val

    return FieldSpec(
        spec_id=(dfn_el.get("id") or "").strip(),
        name=raw_field,
        lean_name=f"{struct_name}.{raw_field}",
        type=field_type,
        default=default_expr,
    )


def compile_struct(
    struct_el: Element,
    struct_name: str,
    fields: list[FieldSpec],
    deriving: str,
    source: str,
) -> list[str]:
    line = el_line(struct_el)
    if not fields:
        raise CompileError(f"Struct '{struct_name}' has no fields.", source=source, line=line)
    lines = [
        f"/-- Compiled from `{source}`:L{line}. -/",
        f"structure {struct_name} where",
    ]
    for field in fields:
        if field.default is not None:
            lines.append(f"  {field.name} : {field.type} := {field.default}")
        else:
            lines.append(f"  {field.name} : {field.type}")
    lines.append(f"  deriving {deriving}")
    return lines


def _resolve_sum_payload_type(
    tokens: list[Tok],
    registry: SymbolRegistry,
    line: int,
) -> tuple[str | None, bool]:
    """Resolve payload type `(type_str_or_None, is_list)` from a sum-type `<li>` bullet token slice."""
    text_lower = " ".join(token.val.lower() for token in tokens if token.kind in ("text", "ref"))
    is_list = False
    base_type: str | None = None
    for token in tokens:
        if token.kind != "ref":
            continue
        ref_symbol = registry.resolve_token(token, line, required=False)
        if ref_symbol is None:
            if (token.lt or token.val).lower().strip() == "list":
                is_list = True
            continue
        if ref_symbol.lean_name == "List" or (token.lt or token.val).lower().strip() == "list":
            is_list = True
            continue
        if ref_symbol.refined_type:
            base_type = registry.ref_for_lean_refined(ref_symbol)
            break
        if ref_symbol.value_type:
            base_type = ref_symbol.value_type
            break
        if ref_symbol.kind in ("type", "struct", "enum", "sum", "set-family"):
            base_type = registry.ref_for_lean(ref_symbol)
            break
    if not is_list and re.search(r"\blist\s+of\b", text_lower):
        is_list = True
    if base_type is None:
        if re.search(r"\bstrings?\b", text_lower):
            base_type = "String"
        elif re.search(r"\bbytes?\b", text_lower):
            base_type = "UInt8"
        elif re.search(r"\bnon-?negative\s+integers?\b", text_lower):
            base_type = "Nat"
    if base_type is None:
        return None, is_list
    return (f"List {base_type}" if is_list else base_type), is_list


def parse_sum_ctors(
    p_el: Element,
    dfn_el: Element,
    ul_el: Element | None,
    symbol: Symbol,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[CtorSpec]:
    """Parse `<ul>` sum-type bullets (`A <dfn lean-kind=sum>S</dfn> is one of the following: <ul>...</ul>`) into `CtorSpec`s."""
    line = el_line(dfn_el) or el_line(p_el)
    if ul_el is None:
        raise CompileError(
            f"Sum type '{symbol.local_name}' must be followed by a `<ul>` listing its variants (P14 Part 1c).",
            source=source,
            line=line,
        )
    li_els = direct_children(ul_el, "li", ignored_classes)
    if len(li_els) < 2:
        raise CompileError(
            f"Sum type '{symbol.local_name}' `<ul>` must define at least two variants.",
            source=source,
            line=line,
        )
    sum_primary = symbol.link_texts[0] if symbol.link_texts else symbol.local_name
    ctors: list[CtorSpec] = []
    seen_ctors: set[str] = set()
    for li_el in li_els:
        li_line = el_line(li_el) or line
        li_ps = direct_children(li_el, "p", ignored_classes)
        alt = tokenize_inline(li_ps[0] if li_ps else li_el, ignored_classes)
        alt_dfn = next((token for token in alt if token.kind == "dfn"), None)
        if alt_dfn is not None:
            variant_id = alt_dfn.meta.get("id", "").strip()
            v_symbol = registry.local_symbols.get(variant_id) if variant_id else None
            ctor_name = (
                alt_dfn.meta.get("data-lean-ctor")
                or (v_symbol.ctor if v_symbol is not None and v_symbol.ctor else None)
                or bs_lean.deriveSumCtorName(alt_dfn.val, sum_primary)
            )
            after_dfn_idx = alt.index(alt_dfn) + 1
            payload_type, is_list = _resolve_sum_payload_type(alt[after_dfn_idx:], registry, li_line)
            cspec = CtorSpec(
                spec_id=variant_id,
                text=alt_dfn.val,
                ctor=ctor_name,
                payload_type=payload_type,
                is_list=is_list,
            )
            ctors.append(cspec)
            seen_ctors.add(ctor_name)
            if v_symbol is None and variant_id:
                v_symbol = Symbol(
                    spec=symbol.spec,
                    id=variant_id,
                    link_texts=[alt_dfn.val],
                    dfn_for=list(symbol.link_texts),
                    kind="sum",
                    lean_name=f"{symbol.lean_name}.{ctor_name}",
                    local_name=ctor_name,
                    module=symbol.module,
                    member_of=symbol.local_name,
                    ctor=ctor_name,
                    type=symbol.local_name,
                    return_type=symbol.local_name,
                    unit_meta={"payload_type": payload_type, "is_list": is_list},
                    data_lean_attrs={k: v for k, v in alt_dfn.meta.items() if k.startswith("data-lean-")},
                )
                registry.register(v_symbol, is_local=True)
            if v_symbol is not None:
                v_symbol.kind = "sum"
                v_symbol.member_of = symbol.local_name
                v_symbol.ctor = ctor_name
                v_symbol.type = symbol.local_name
                v_symbol.return_type = symbol.local_name
                v_symbol.unit_meta = {"payload_type": payload_type, "is_list": is_list}
                if v_symbol.id:
                    registry.sum_variant_by_ref_id[v_symbol.id] = (symbol, cspec)
        else:
            head_ref = next((token for token in alt if token.kind == "ref"), None)
            head_sym = registry.resolve_token(head_ref, li_line, required=False) if head_ref is not None else None
            if head_sym is not None and head_sym.kind == "const":
                # Nullary `lean-kind="const"` variant bullet (e.g. `empty widget`): rebind to sum member.
                ctor_name = (
                    head_sym.ctor
                    or (head_sym.manual.split(".")[-1] if head_sym.manual else None)
                    or bs_lean.deriveSumCtorName(head_sym.link_texts[0] if head_sym.link_texts else (head_ref.val if head_ref else "empty"), sum_primary)
                )
                if ctor_name in seen_ctors:
                    ctor_name = f"{ctor_name}{len(ctors) + 1}"
                cspec = CtorSpec(
                    spec_id=head_sym.id,
                    text=head_sym.link_texts[0] if head_sym.link_texts else ctor_name,
                    ctor=ctor_name,
                    payload_type=None,
                    is_list=False,
                )
                ctors.append(cspec)
                seen_ctors.add(ctor_name)
                head_sym.kind = "sum"
                head_sym.member_of = symbol.local_name
                head_sym.ctor = ctor_name
                head_sym.type = symbol.local_name
                head_sym.return_type = symbol.local_name
                head_sym.unit_meta = {"payload_type": None, "is_list": False}
                if head_sym.id:
                    registry.sum_variant_by_ref_id[head_sym.id] = (symbol, cspec)
                continue

            payload_type, is_list = _resolve_sum_payload_type(alt, registry, li_line)
            if payload_type is None:
                raise CompileError(
                    f"Cannot resolve payload type for sum-type variant in '{symbol.local_name}': {tokens_to_str(alt)}",
                    source=source,
                    line=li_line,
                )
            if is_list:
                ctor_name = "list"
                alt_text = "list"
            elif head_ref is not None:
                ctor_name = (
                    (head_sym.ctor if head_sym is not None and head_sym.ctor else None)
                    or bs_lean.deriveSumCtorName(head_ref.val, sum_primary)
                )
                alt_text = head_ref.val
            else:
                ctor_name = bs_lean.deriveLeanName(payload_type.split(".")[-1], "const")
                alt_text = payload_type
            if ctor_name in seen_ctors:
                ctor_name = f"{ctor_name}{len(ctors) + 1}"
            seen_ctors.add(ctor_name)
            cspec = CtorSpec(
                spec_id=head_sym.id if head_sym is not None else "",
                text=alt_text,
                ctor=ctor_name,
                payload_type=payload_type,
                is_list=is_list,
            )
            ctors.append(cspec)
            if head_sym is not None and head_sym.id and not is_list:
                registry.sum_variant_by_ref_id[head_sym.id] = (symbol, cspec)
    symbol.ctors = ctors
    symbol.type = "Type"
    return ctors


def compile_sum(
    p_el: Element,
    dfn_el: Element,
    ul_el: Element | None,
    symbol: Symbol,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Emit `inductive <SumName>`, `ValueIdentity`, `Inhabited`, unique-payload `Coe`, and `is<Ctor>` discriminators."""
    line = el_line(dfn_el) or el_line(p_el)
    ctors = symbol.ctors or parse_sum_ctors(p_el, dfn_el, ul_el, symbol, registry, ignored_classes, source)
    explicit_deriving = el_attr(dfn_el, "data-lean-deriving") or el_attr(p_el, "data-lean-deriving")
    deriving_list = explicit_deriving or "DecidableEq, Repr"
    has_deriving_inhabited = "Inhabited" in deriving_list

    lines = [
        f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
        f"inductive {symbol.local_name} where",
    ]
    for ctor in ctors:
        if ctor.payload_type:
            lines.append(f"  | {ctor.ctor} (val : {ctor.payload_type})")
        else:
            lines.append(f"  | {ctor.ctor}")
    lines.append(f"  deriving {deriving_list}")

    if "DecidableEq" in deriving_list or "BEq" in deriving_list:
        lines.append("")
        lines.append(f"instance : Bikeshed2Lean.ValueIdentity {symbol.local_name} where")

    if not has_deriving_inhabited:
        list_ctor = next((ctor for ctor in ctors if ctor.is_list), None)
        unit_ctor = next((ctor for ctor in ctors if ctor.payload_type is None), None)
        if list_ctor is not None:
            def_val = f".{list_ctor.ctor} []"
        elif unit_ctor is not None:
            def_val = f".{unit_ctor.ctor}"
        else:
            def_val = f".{ctors[0].ctor} default"
        lines.append("")
        lines.append(f"instance : Inhabited {symbol.local_name} := ⟨{def_val}⟩")

    # Unique-payload `Coe` instances (P24)
    payload_counts: dict[str, int] = {}
    for ctor in ctors:
        if ctor.payload_type:
            payload_counts[ctor.payload_type] = payload_counts.get(ctor.payload_type, 0) + 1
    for ctor in ctors:
        if ctor.payload_type and not ctor.payload_type.startswith("List ") and payload_counts.get(ctor.payload_type) == 1:
            lines.append("")
            lines.append(f"instance : Coe {ctor.payload_type} {symbol.local_name} := ⟨{symbol.local_name}.{ctor.ctor}⟩")

    for ctor in ctors:
        capture_expr = ctor.ctor[0].upper() + ctor.ctor[1:]
        lines.append("")
        lines.append(f"def {symbol.local_name}.is{capture_expr} : {symbol.local_name} → Bool")
        pat = f".{ctor.ctor} _" if ctor.payload_type else f".{ctor.ctor}"
        lines.append(f"  | {pat} => true")
        lines.append("  | _ => false")
        for cell2 in ctors:
            want = "true" if cell2.ctor == ctor.ctor else "false"
            if cell2.payload_type:
                lines.append(
                    f"@[simp] theorem {symbol.local_name}.is{capture_expr}_{cell2.ctor} (value : {cell2.payload_type}) : "
                    f"{symbol.local_name}.is{capture_expr} (.{cell2.ctor} value) = {want} := rfl"
                )
            else:
                lines.append(
                    f"@[simp] theorem {symbol.local_name}.is{capture_expr}_{cell2.ctor} : "
                    f"{symbol.local_name}.is{capture_expr} .{cell2.ctor} = {want} := rfl"
                )

    if len(ctors) == 2:
        cell0, cell1 = ctors[0], ctors[1]
        capture0 = cell0.ctor[0].upper() + cell0.ctor[1:]
        capture1 = cell1.ctor[0].upper() + cell1.ctor[1:]
        lines.append("")
        lines.append(
            f"@[simp] theorem {symbol.local_name}.is{capture1}_eq_not_is{capture0} (value : {symbol.local_name}) :"
        )
        lines.append(f"    {symbol.local_name}.is{capture1} value = !({symbol.local_name}.is{capture0} value) := by")
        lines.append("  cases value <;> rfl")
    return lines


def _strip_invariant_gloss_and_split_sentences(raw_tokens: list[Tok]) -> list[list[Tok]]:
    """Split an `.invariant` token stream into sentences and strip `, i.e., ...` explanatory glosses."""
    sentences: list[list[Tok]] = []
    cur: list[Tok] = []
    for token in raw_tokens:
        if token.kind != "text":
            cur.append(token)
            continue
        # Split on sentence-ending periods (ignoring `i.e.` / `e.g.`)
        text = token.val
        pos = 0
        for match in re.finditer(r"(?<!i\.e)(?<!e\.g)\.(?:\s+|$)", text, flags=re.I):
            segment = text[pos : match.start()].strip()
            if segment:
                cur.append(Tok("text", segment))
            if cur:
                sentences.append(cur)
                cur = []
            pos = match.end()
        tail = text[pos:]
        if tail.strip():
            cur.append(Tok("text", tail))
    if cur:
        sentences.append(cur)

    cleaned: list[list[Tok]] = []
    for sentence in sentences:
        out: list[Tok] = []
        for token in sentence:
            if token.kind == "text":
                ie_match = re.search(r"[,;]\s*i\.e\.,?.*$", token.val, flags=re.I)
                if ie_match:
                    pre = token.val[: ie_match.start()].strip()
                    if pre:
                        out.append(Tok("text", pre))
                    break
            out.append(token)
        if out and out[-1].kind == "text":
            tail_list = re.sub(r"\.\s*$", "", out[-1].val).strip()
            out = out[:-1] + ([Tok("text", tail_list)] if tail_list else [])
        if out:
            cleaned.append(out)
    return cleaned


def _invariant_str_val_expr(expr: str, lean_type: str, registry: SymbolRegistry) -> str | None:
    """Return a `String`-typed projection for `expr : ty` (unwrapping wrapper and refined types)."""
    if registry.find_wrapper_type(lean_type) is not None:
        return f"{expr}.val.val"
    if registry.find_refined_type(lean_type) is not None:
        return f"{expr}.val"
    if lean_type == "String":
        return expr
    return None


def _invariant_chars_expr(expr: str, lean_type: str, registry: SymbolRegistry) -> str | None:
    """Return a `List Char`-typed projection for `expr : ty`."""
    if lean_type == "List Char":
        return expr
    subject_var = _invariant_str_val_expr(expr, lean_type, registry)
    if subject_var is not None:
        return f"{subject_var}.toList"
    return None


def invariant_type_ref_name(symbol: Symbol, registry: SymbolRegistry) -> str:
    """Render a local type symbol name inside the current namespace."""
    if symbol.manual is None:
        return symbol.local_name
    if registry.namespace and symbol.manual == f"{registry.namespace}.{symbol.local_name}":
        return symbol.local_name
    return registry.ref_for_lean(symbol)


_invariant_type_ref_name = invariant_type_ref_name


def _is_unary_endomorphism(symbol: Symbol) -> bool:
    """Return True if `sym` is a unary transformation `S -> S` (e.g. a string normalizer)."""
    if symbol.kind != "algorithm":
        return False
    explicit_param_list = explicit_params(symbol.params)
    if len(explicit_param_list) != 1:
        return False
    if symbol.elem_fn:
        return True
    p_type = explicit_param_list[0].type
    return bool(p_type and symbol.return_type == p_type)


@dataclass
class InvariantGroupItem:
    """One resolved `<li>` member of a `<dfn lean-invariant>` `<ul>` group."""

    kind: str  # "inline_invariant", "invariant_ref", or "group_ref"
    line: int
    invariant_el: Element | None = None
    group_symbol: Symbol | None = None
    anchor_id: str = ""


def validate_required_invariant_id(invariant_el: Element, *, source: str) -> str:
    """Ensure a normative `.invariant` element carries a non-empty, whitespace-free `id`."""
    raw_id = invariant_el.get("id")
    if raw_id is None or not raw_id.strip():
        raise CompileError(
            "Normative `.invariant` element must have a non-empty `id` attribute.",
            source=source,
            line=el_line(invariant_el),
        )
    if any(ch.isspace() for ch in raw_id):
        raise CompileError(
            f"Normative `.invariant` element `id` must not contain whitespace, got {raw_id!r}.",
            source=source,
            line=el_line(invariant_el),
        )
    return raw_id


def _check_no_invariant_descendant_opt_in(
    invariant_el: Element,
    ignored_classes: frozenset[str],
    source: str,
) -> None:
    """Reject Lean opt-in attributes on strict descendants of a `.invariant` block (except pure `<var lean-type=...>`)."""

    def walk(node: Element) -> None:
        for child in node.children:
            if not isinstance(child, Element):
                continue
            if el_has_attr(child, "data-lean-ignore") or is_ignored(child, ignored_classes):
                continue
            if el_has_lean_attr(child):
                lean_keys: set[str] = set()
                if child.rareBs:
                    lean_keys.update(
                        attr_name for attr_name in child.rareBs if attr_name == "bs-lean" or attr_name.startswith("bs-lean-")
                    )
                if child.attrs:
                    lean_keys.update(
                        attr_name
                        for attr_name in child.attrs
                        if attr_name in ("data-lean", "lean") or attr_name.startswith(("data-lean-", "lean-"))
                    )
                if not (child.tag == "var" and lean_keys <= {"bs-lean-type", "data-lean-type", "lean-type"}):
                    raise CompileError(
                        f"Lean opt-in attributes are not allowed on `<{child.tag}>` inside a `.invariant` block; "
                        "split multiple invariants into separate `.invariant` blocks.",
                        source=source,
                        line=el_line(child) or el_line(invariant_el),
                    )
            walk(child)

    walk(invariant_el)


def _collect_single_invariant_block_item(
    block_el: Element,
    ignored_classes: frozenset[str],
    source: str,
) -> Element:
    """Return the single non-ignored `<p>` or `<li>` inside a `<div class=invariant>` (or block `<li class=invariant>`)."""
    items: list[Element] = []

    def walk_list(list_el: Element) -> None:
        for child in list_el.children:
            if not isinstance(child, Element):
                continue
            if el_has_attr(child, "data-lean-ignore") or is_ignored(child, ignored_classes):
                continue
            if child.tag == "li":
                items.append(child)
            elif child.tag in ("ul", "ol"):
                walk_list(child)

    for child in block_el.children:
        if not isinstance(child, Element):
            continue
        if el_has_attr(child, "data-lean-ignore") or is_ignored(child, ignored_classes):
            continue
        if child.tag in ("ul", "ol"):
            walk_list(child)
        elif child.tag == "p":
            items.append(child)

    if not items:
        raise CompileError(
            f"Normative `<{block_el.tag} class=invariant>` contains no non-ignored `<p>` or `<li>` item.",
            source=source,
            line=el_line(block_el),
        )
    if len(items) > 1:
        raise CompileError(
            f"Normative `<{block_el.tag} class=invariant>` must contain a single `<p>` or `<li>` item (found {len(items)}); "
            "split multiple invariants into separate `.invariant` blocks.",
            source=source,
            line=el_line(block_el),
        )
    return items[0]


def _extract_single_invariant_sentence(
    invariant_el: Element,
    ignored_classes: frozenset[str],
    source: str,
) -> tuple[str, list[Tok]]:
    """Validate a `.invariant` element (1 invariant per block) and return `(anchor_id, sentence_tokens)`."""
    invariant_id = validate_required_invariant_id(invariant_el, source=source)
    _check_no_invariant_descendant_opt_in(invariant_el, ignored_classes, source=source)
    line = el_line(invariant_el)

    if invariant_el.tag == "div":
        target_el = _collect_single_invariant_block_item(invariant_el, ignored_classes, source)
    elif invariant_el.tag == "li" and any(
        isinstance(child, Element)
        and child.tag in ("p", "ul", "ol")
        and not el_has_attr(child, "data-lean-ignore")
        and not is_ignored(child, ignored_classes)
        for child in invariant_el.children
    ):
        target_el = _collect_single_invariant_block_item(invariant_el, ignored_classes, source)
    else:
        target_el = invariant_el

    raw_tokens = tokenize_inline(target_el, ignored_classes)
    sentences = _strip_invariant_gloss_and_split_sentences(raw_tokens)
    if not sentences:
        raise CompileError(
            "Normative `.invariant` block contains no compilable prose.",
            source=source,
            line=line,
        )
    if len(sentences) != 1:
        raise CompileError(
            f"Normative `.invariant` block must contain a single sentence (found {len(sentences)}); "
            "split multiple invariants into separate `.invariant` blocks.",
            source=source,
            line=line,
        )
    return invariant_id, sentences[0]


def _record_invariant_deps(
    invariant_name: str,
    clauses_with_text: list[str],
    registry: SymbolRegistry,
) -> None:
    """Record full and per-clause local predicate dependencies for `inv_name`."""
    trackable = [
        local_symbol.local_name
        for local_symbol in registry.local_symbols.values()
        if local_symbol.kind in ("set", "predicate", "alias", "lookup-table", "invariant")
        and local_symbol.local_name != invariant_name
    ]
    all_deps: list[str] = []
    clause_entries: list[tuple[str, list[str]]] = []
    for clause in clauses_with_text:
        clause_deps: list[str] = []
        for local_name_val in trackable:
            if re.search(rf"\b{re.escape(local_name_val)}\b", clause):
                if local_name_val not in clause_deps:
                    clause_deps.append(local_name_val)
                if local_name_val not in all_deps:
                    all_deps.append(local_name_val)
        clause_entries.append((clause, clause_deps))
    if all_deps:
        registry.record_pred_deps(invariant_name, all_deps)
    if clause_entries:
        registry.inv_clause_deps[invariant_name] = clause_entries


def invariant_subject_tokens(invariant_el: Element, ignored_classes: frozenset[str]) -> list[Tok]:
    """Collect inline tokens from `invariant_el` (descending into `<p>`/`<li>` for `<div class=invariant>` or block `<li>`)."""
    if invariant_el.tag in ("div", "li"):
        block_children = [
            child
            for child in invariant_el.children
            if isinstance(child, Element)
            and child.tag in ("p", "ul", "ol")
            and not el_has_attr(child, "data-lean-ignore")
            and not is_ignored(child, ignored_classes)
        ]
        if block_children:
            tokens: list[Tok] = []
            for child in block_children:
                if child.tag == "p":
                    tokens.extend(tokenize_inline(child, ignored_classes))
                else:
                    for li in find_all(child, "li", ignored_classes):
                        tokens.extend(tokenize_inline(li, ignored_classes))
            return tokens
    return tokenize_inline(invariant_el, ignored_classes)


def find_invariant_subject(
    invariant_el: Element,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
) -> Symbol | None:
    """Identify the local `struct` or `sum` (including manual sum) `Symbol` referenced as the subject of a `.invariant` block."""
    tokens = invariant_subject_tokens(invariant_el, ignored_classes)
    line = el_line(invariant_el)
    for token in tokens:
        if token.kind != "ref":
            continue
        ref_symbol = registry.resolve_token(token, line, required=False)
        if ref_symbol is None:
            continue
        if ref_symbol.spec == registry.current_spec and ref_symbol.kind == "struct" and ref_symbol.field_name is None:
            return ref_symbol
        if ref_symbol.spec == registry.current_spec and ref_symbol.kind in ("sum", "type") and ref_symbol.ctors:
            return ref_symbol
        parent_symbol = registry.find_sum_parent_for_variant(ref_symbol)
        if parent_symbol is not None and parent_symbol[0].spec == registry.current_spec:
            return parent_symbol[0]
    return None


find_invariant_subject_struct = find_invariant_subject


def _compile_invariant_rhs_pred_or_transform(
    lhs_expr: str,
    lhs_type: str,
    rhs_tokens: list[Tok],
    negated: bool,
    registry: SymbolRegistry,
    line: int,
) -> str | None:
    """Compile `[a(n)] [<transform-ref>] <grammar-or-pred-ref>` (or standalone `<transform-ref>` / `<grammar-ref>` / `<pred-ref>`)."""
    rhs_refs = [token for token in rhs_tokens if token.kind == "ref"]
    if not rhs_refs or any(token.kind in ("var", "code", "cp", "byte") for token in rhs_tokens):
        return None
    # Verify non-ref text contains only articles/connectors (no unparsed qualifiers)
    for token in rhs_tokens:
        if token.kind == "text":
            if not re.match(r"^(?:a|an|the|string|that|is|and|\s)*$", token.val.strip(), flags=re.I):
                return None

    transforms: list[Symbol] = []
    grammars: list[Symbol] = []
    preds: list[Symbol] = []
    for ref_token in rhs_refs:
        resolved_symbol = registry.resolve_token(ref_token, line, required=False)
        if resolved_symbol is None:
            return None
        if resolved_symbol.kind == "grammar":
            grammars.append(resolved_symbol)
        elif resolved_symbol.kind in ("predicate", "alias", "set"):
            preds.append(resolved_symbol)
        elif _is_unary_endomorphism(resolved_symbol):
            transforms.append(resolved_symbol)
        else:
            return None

    parts: list[str] = []
    subject_var = _invariant_str_val_expr(lhs_expr, lhs_type, registry)
    for grammar_symbol in grammars:
        grammar_fn = registry.ref_for_lean(grammar_symbol)
        arg = subject_var if subject_var is not None else lhs_expr
        parts.append(f"¬ {grammar_fn} {arg}" if negated else f"{grammar_fn} {arg}")
    for pred_symbol in preds:
        pred_fn = registry.ref_for_lean(pred_symbol)
        explicit_param_list = explicit_params(pred_symbol.params)
        p_type = explicit_param_list[-1].type if explicit_param_list else ""
        if p_type == "String" and subject_var is not None:
            arg = subject_var
        else:
            arg = lhs_expr
        parts.append(f"{pred_fn} {arg} = {'false' if negated else 'true'}")
    for transform_symbol in transforms:
        transform_fn = registry.ref_for_lean(transform_symbol)
        arg = subject_var if subject_var is not None else lhs_expr
        op = "≠" if (negated and not grammars and not preds) else "="
        # Emit `f x = x` (not `x = f x`) so `simp_all` never loops rewriting `x ↦ f x ↦ f (f x) ...`!
        parts.append(f"{transform_fn} {arg} {op} {arg}")
    if not parts:
        return None
    return " ∧ ".join(parts)


def _split_sum_variant_clauses(tokens: list[Tok]) -> list[list[Tok]]:
    """Split conjoined predicate clauses on a sum-type variant (`... and does not ...` / `..., and has ...`)."""
    starter_re = re.compile(r"^(?:does\s+not|do\s+not|never|contains?|only\s+contains|consists?|has|is|'s)\b", flags=re.I)
    clauses: list[list[Tok]] = []
    cur: list[Tok] = []
    for idx, token in enumerate(tokens):
        if token.kind == "text":
            match = re.search(r"(?:,\s*and\s+|,\s+|\s+and\s+)", token.val, flags=re.I)
            if match:
                pre = token.val[: match.start()].strip()
                post = token.val[match.end() :].strip()
                next_text = post or (
                    tokens[idx + 1].val.strip() if idx + 1 < len(tokens) and tokens[idx + 1].kind == "text" else ""
                )
                if starter_re.match(next_text):
                    if pre:
                        cur.append(Tok("text", pre))
                    if cur:
                        clauses.append(cur)
                        cur = []
                    if post:
                        cur.append(Tok("text", post))
                    continue
        cur.append(token)
    if cur:
        clauses.append(cur)
    return clauses


def _compile_sum_invariant_sentence(
    sentence: list[Tok],
    sum_symbol: Symbol,
    registry: SymbolRegistry,
    line: int,
    source: str,
) -> tuple[str, list[str]]:
    """Compile one single-sentence sum-variant invariant into `(ctor_name, [clause_props])`."""
    var_idx: int | None = None
    matched_ctor: CtorSpec | None = None
    for idx, token in enumerate(sentence):
        if token.kind != "ref":
            continue
        resolved_symbol = registry.resolve_token(token, line, required=False)
        if resolved_symbol is None:
            continue
        parent_symbol = registry.find_sum_parent_for_variant(resolved_symbol)
        if parent_symbol is not None and parent_symbol[0].id == sum_symbol.id:
            var_idx = idx
            matched_ctor = parent_symbol[1]
            break
    if var_idx is None or matched_ctor is None:
        raise CompileError(
            f"Sum invariant block does not reference a variant of '{sum_symbol.local_name}': {tokens_to_str(sentence)}",
            source=source,
            line=line,
        )

    payload_type = matched_ctor.payload_type or ""
    var_name = "payload"
    after_var = sentence[var_idx + 1 :]
    compiled_clauses = [
        _compile_sum_variant_clause(clause_tokens, var_name, payload_type, registry, line, source, sum_symbol.local_name)
        for clause_tokens in _split_sum_variant_clauses(after_var)
    ]
    return matched_ctor.ctor, compiled_clauses


def _emit_sum_match_arms(
    ctors: list[CtorSpec],
    ctor_clauses: dict[str, list[str]],
    *,
    indent: str = "  ",
) -> list[str]:
    """Render exhaustive pattern-matching arms for a sum-type invariant."""
    arms: list[str] = []
    if ctors:
        for ctor in ctors:
            clauses = ctor_clauses.get(ctor.ctor)
            if clauses:
                pattern = f".{ctor.ctor} payload" if ctor.payload_type else f".{ctor.ctor}"
                arms.append(f"{indent}| {pattern} => {' ∧ '.join(clauses)}")
            else:
                pattern = f".{ctor.ctor} _" if ctor.payload_type else f".{ctor.ctor}"
                arms.append(f"{indent}| {pattern} => True")
    else:
        for ctor_name, clauses in ctor_clauses.items():
            arms.append(f"{indent}| .{ctor_name} payload => {' ∧ '.join(clauses)}")
        arms.append(f"{indent}| _ => True")
    return arms


def compile_sum_invariant(
    invariant_els: list[Element],
    sum_symbol: Symbol,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Compile one or more normative `.invariant` blocks for a sum type into `def <Sum>.Invariant : <Sum> → Prop`."""
    first_line = el_line(invariant_els[0])
    ctors = sum_symbol.ctors or []
    ctor_clauses: dict[str, list[str]] = {}
    all_clause_strs: list[str] = []
    anchor_ids: list[str] = []

    for invariant_el in invariant_els:
        line = el_line(invariant_el)
        invariant_id, sentence = _extract_single_invariant_sentence(invariant_el, ignored_classes, source)
        anchor_ids.append(invariant_id)
        ctor_name, clause_props = _compile_sum_invariant_sentence(sentence, sum_symbol, registry, line, source)
        ctor_clauses.setdefault(ctor_name, []).extend(clause_props)
        all_clause_strs.extend(clause_props)

    invariant_name = f"{sum_symbol.local_name}.Invariant"
    sum_symbol.invariant_fn = invariant_name
    sum_type = _invariant_type_ref_name(sum_symbol, registry)
    _record_invariant_deps(invariant_name, all_clause_strs, registry)
    anchors_str = ", ".join(f"`#{anchor_id}`" for anchor_id in anchor_ids)

    out = [
        f"/-- Well-formedness invariant for `{sum_symbol.local_name}`, compiled from `{source}`:L{first_line} ({anchors_str}). -/",
        f"def {invariant_name} : {sum_type} → Prop",
        *_emit_sum_match_arms(ctors, ctor_clauses),
    ]
    return out


def _compile_sum_variant_clause(
    clause_tokens: list[Tok],
    var_name: str,
    payload_type: str,
    registry: SymbolRegistry,
    line: int,
    source: str,
    sum_name: str,
) -> str:
    """Compile one invariant clause about a sum variant payload `payload : payload_ty`."""
    clause_text = " ".join(token.val.lower() for token in clause_tokens if token.kind == "text").strip()
    clause_refs = [token for token in clause_tokens if token.kind == "ref"]

    # 1. Negative element membership: `does not contain [any|a|an] <pred-ref>` / `never contains ...` / `contains no <pred-ref>`
    if re.search(r"\b(?:does\s+not\s+contain|do\s+not\s+contain|never\s+contains?|contains?\s+no)\b", clause_text):
        pred_symbols = [
            resolved_symbol
            for ref_token in clause_refs
            if (resolved_symbol := registry.resolve_token(ref_token, line, required=False)) is not None and resolved_symbol.kind in ("set", "predicate", "alias")
        ]
        if len(pred_symbols) == 1:
            pred_fn = registry.ref_for_lean(pred_symbols[0])
            chars_expr = _invariant_chars_expr(var_name, payload_type, registry)
            if chars_expr is not None:
                return f"∀ char ∈ {chars_expr}, {pred_fn} char = false"
            if payload_type.startswith("List "):
                return f"∀ item ∈ {var_name}, {pred_fn} item = false"

    # 2. Positive universal element membership: `contains only <pred-ref>` / `only contains <pred-ref>` / `consists [only] of <pred-ref>`
    if re.search(r"\b(?:contains?\s+only|only\s+contains?|consists?\s+(?:only\s+)?of)\b", clause_text):
        pred_symbols = [
            resolved_symbol
            for ref_token in clause_refs
            if (resolved_symbol := registry.resolve_token(ref_token, line, required=False)) is not None and resolved_symbol.kind in ("set", "predicate", "alias")
        ]
        if len(pred_symbols) == 1:
            pred_fn = registry.ref_for_lean(pred_symbols[0])
            chars_expr = _invariant_chars_expr(var_name, payload_type, registry)
            if chars_expr is not None:
                return f"∀ char ∈ {chars_expr}, {pred_fn} char = true"
            if payload_type.startswith("List "):
                return f"∀ item ∈ {var_name}, {pred_fn} item = true"

    # 3. Exact length / element count: `has <N> <noun/ref>` / `'s size is <N>` / `has length <N>`
    len_match = re.search(r"\b(?:has\s+(?:a\s+)?(?:(?:size|length)\s+(?:of\s+)?)?|'s\s+(?:size|length)\s+is\s+)(\d+)\b", clause_text)
    if len_match:
        n_val = int(len_match.group(1))
        if payload_type.startswith("List "):
            return f"{var_name}.length = {n_val}"
        chars_expr = _invariant_chars_expr(var_name, payload_type, registry)
        if chars_expr is not None:
            return f"{chars_expr}.length = {n_val}"

    # 4. Non-empty / empty check
    if re.match(r"^is\s+(?:non-empty|not\s+(?:the\s+)?empty(?:\s+string)?)$", clause_text) and not clause_refs:
        if payload_type.startswith("List "):
            return f"{var_name} ≠ []"
        subject_var = _invariant_str_val_expr(var_name, payload_type, registry)
        if subject_var is not None:
            return f'{subject_var} ≠ ""'

    # 5. Copula predicate / grammar / transform check (`is [not] [a(n)] [<transform>] <grammar/pred>`)
    for i, token in enumerate(clause_tokens):
        if token.kind == "text":
            variant_match = re.search(r"\b(?:is\s+not|is\s+never|is\s+always|is)\b", token.val, flags=re.I)
            if variant_match:
                v_str = variant_match.group(0).lower()
                negated = ("not" in v_str) or ("never" in v_str)
                tail_text = token.val[variant_match.end() :].strip()
                rhs_tokens = ([Tok("text", tail_text)] if tail_text else []) + clause_tokens[i + 1 :]
                pred_prop = _compile_invariant_rhs_pred_or_transform(var_name, payload_type, rhs_tokens, negated, registry, line)
                if pred_prop is not None:
                    return pred_prop
                break

    raise CompileError(
        f"Unrecognized sum-variant invariant clause for '{sum_name}': {tokens_to_str(clause_tokens)}",
        source=source,
        line=line,
    )


_INVARIANT_CLAUSE_STARTER_RE = re.compile(
    r"^(?:its|it|is|are|does|do|has|have|never|always|satisfies|satisfy)\b",
    flags=re.I,
)


def _starts_invariant_clause(tokens: list[Tok], struct_symbol: Symbol, registry: SymbolRegistry, line: int) -> bool:
    """Return True if `toks` begins a standalone/conjoined invariant clause (not an Oxford-comma list item)."""
    if not tokens:
        return False
    first = tokens[0]
    if first.kind == "text":
        token = first.val.lstrip()
        if _INVARIANT_CLAUSE_STARTER_RE.match(token):
            return True
        if re.match(r"^(?:a|an|the)$", token.strip(), flags=re.I) and len(tokens) >= 2 and tokens[1].kind == "ref":
            resolved_symbol = registry.resolve_token(tokens[1], line, required=False)
            if resolved_symbol is not None and resolved_symbol.id == struct_symbol.id:
                return True
    elif first.kind == "ref":
        resolved_symbol = registry.resolve_token(first, line, required=False)
        if resolved_symbol is not None and resolved_symbol.kind in ("predicate", "alias"):
            return True
    return False


def _split_invariant_conjuncts(tokens: list[Tok], struct_symbol: Symbol, registry: SymbolRegistry, line: int) -> list[list[Tok]]:
    """Split a compound invariant predicate list into individual clauses while preserving Oxford lists and compound subjects."""
    # Pass 1: split on commas (with optional trailing `and`) only when the right side starts a new clause.
    comma_parts: list[list[Tok]] = []
    cur: list[Tok] = []
    for idx, token in enumerate(tokens):
        if token.kind != "text" or "," not in token.val:
            cur.append(token)
            continue
        # Iterate through commas inside this text token
        remaining = token.val
        while "," in remaining:
            ctor_pos = remaining.find(",")
            before = remaining[:ctor_pos].strip()
            after = remaining[ctor_pos + 1 :].lstrip()
            after_no_and = re.sub(r"^and\s+", "", after, flags=re.I)
            probe: list[Tok] = ([Tok("text", after_no_and)] if after_no_and else []) + tokens[idx + 1 :]
            if _starts_invariant_clause(probe, struct_symbol, registry, line):
                if before:
                    cur.append(Tok("text", before))
                if cur:
                    comma_parts.append(cur)
                    cur = []
                remaining = after_no_and
            else:
                # Keep this comma inside the current clause (e.g. Oxford list `a X, a Y, or a Z`)
                cur.append(Tok("text", remaining[: ctor_pos + 1]))
                remaining = remaining[ctor_pos + 1 :]
        if remaining.strip():
            cur.append(Tok("text", remaining))
    if cur:
        comma_parts.append(cur)

    # Pass 2: split any remaining un-comma'd ` and ` that introduces a new clause starter
    out: list[list[Tok]] = []
    for part in comma_parts:
        sub_current: list[Tok] = []
        for idx, token in enumerate(part):
            if token.kind != "text":
                sub_current.append(token)
                continue
            remaining = token.val
            while True:
                and_match = re.search(r"\band\b", remaining, flags=re.I)
                if not and_match:
                    break
                before = remaining[: and_match.start()].strip()
                after = remaining[and_match.end() :].lstrip()
                probe = ([Tok("text", after)] if after else []) + part[idx + 1 :]
                if _starts_invariant_clause(probe, struct_symbol, registry, line):
                    if before:
                        sub_current.append(Tok("text", before))
                    if sub_current:
                        out.append(sub_current)
                        sub_current = []
                    remaining = after
                else:
                    sub_current.append(Tok("text", remaining[: and_match.end()]))
                    remaining = remaining[and_match.end() :]
            if remaining.strip():
                sub_current.append(Tok("text", remaining))
        if sub_current:
            out.append(sub_current)
    return out


def _negate_invariant_prop(prop: str) -> str:
    """Negate a compiled invariant `Prop` cleanly (`= true` <-> `= false`, `=` <-> `≠`, or `¬ (...)`)."""
    stripped_prop = prop.strip()
    if stripped_prop.endswith(" = true"):
        return stripped_prop[: -len(" = true")] + " = false"
    if stripped_prop.endswith(" = false"):
        return stripped_prop[: -len(" = false")] + " = true"
    return f"¬ ({stripped_prop})"


def _match_sum_variants(
    tokens: list[Tok],
    sum_symbol: Symbol,
    registry: SymbolRegistry,
    line: int,
) -> list[CtorSpec] | None:
    """Match one or more `or`-separated variant refs (or `list`) for `sum_sym`; return None if `toks` contains other content."""
    ctors = sum_symbol.ctors or []
    if not ctors:
        return None
    if any(token.kind in ("var", "code", "cp", "byte") for token in tokens):
        return None
    for token in tokens:
        if token.kind == "text":
            if not re.match(r"^(?:a|an|the|or|either|list|,|\s)*$", token.val.strip(), flags=re.I):
                return None

    matched: list[CtorSpec] = []
    for token in tokens:
        if token.kind == "ref":
            resolved_symbol = registry.resolve_token(token, line, required=False)
            ctor_hit: CtorSpec | None = None
            if resolved_symbol is not None:
                parent_symbol = registry.find_sum_parent_for_variant(resolved_symbol)
                if parent_symbol is not None and parent_symbol[0].id == sum_symbol.id:
                    ctor_hit = parent_symbol[1]
                elif resolved_symbol.member_of == sum_symbol.local_name and resolved_symbol.ctor:
                    ctor_hit = next((ctor for ctor in ctors if ctor.ctor == resolved_symbol.ctor), None)
            if ctor_hit is None and ((token.lt or token.val).lower().strip() == "list" or (resolved_symbol is not None and resolved_symbol.lean_name == "List")):
                ctor_hit = next((ctor for ctor in ctors if ctor.is_list), None)
            if ctor_hit is None:
                return None
            if ctor_hit not in matched:
                matched.append(ctor_hit)
        elif token.kind == "text" and re.search(r"\blist\b", token.val, flags=re.I):
            list_ctor = next((ctor for ctor in ctors if ctor.is_list), None)
            if list_ctor is not None and list_ctor not in matched:
                matched.append(list_ctor)
    return matched if matched else None


def _emit_sum_variant_prop(
    lhs_expr: str,
    is_opt: bool,
    sum_symbol: Symbol,
    matched: list[CtorSpec],
    negated: bool,
) -> str:
    """Emit a Lean `Prop` testing whether `lhs_e` (of type `sum_sym` or `Option sum_sym`) is / is not in `matched`."""
    parts: list[str] = []
    is_manual = sum_symbol.manual is not None
    for char in matched:
        if not is_manual:
            capture_expr = char.ctor[0].upper() + char.ctor[1:]
            want = "false" if negated else "true"
            if is_opt:
                parts.append(f"(∀ value, {lhs_expr} = some value → {sum_symbol.local_name}.is{capture_expr} value = {want})")
            else:
                parts.append(f"{sum_symbol.local_name}.is{capture_expr} {lhs_expr} = {want}")
        else:
            if negated:
                if char.payload_type is None:
                    parts.append(f"{lhs_expr} ≠ some .{char.ctor}" if is_opt else f"{lhs_expr} ≠ .{char.ctor}")
                else:
                    parts.append(
                        f"(∀ value, {lhs_expr} ≠ some (.{char.ctor} value))" if is_opt else f"(∀ value, {lhs_expr} ≠ .{char.ctor} value)"
                    )
            else:
                if char.payload_type is None:
                    parts.append(f"{lhs_expr} = some .{char.ctor}" if is_opt else f"{lhs_expr} = .{char.ctor}")
                else:
                    parts.append(
                        f"(∃ value, {lhs_expr} = some (.{char.ctor} value))" if is_opt else f"(∃ value, {lhs_expr} = .{char.ctor} value)"
                    )
    joiner = " ∧ " if negated else " ∨ "
    return joiner.join(parts)


def _extract_leading_fields(
    tokens: list[Tok],
    struct_symbol: Symbol,
    field_by_name: dict[str, FieldSpec],
    registry: SymbolRegistry,
    line: int,
) -> tuple[list[tuple[str, str]], list[Tok]] | None:
    """Extract leading `its <f1> [and <f2>...]` or `(?:a|an|the) <Struct>'s <f1> [and <f2>...]` subjects."""
    if not tokens:
        return None
    idx = 0
    # Form A: `its <field-ref> ...`
    if tokens[0].kind == "text" and re.match(r"^its$", tokens[0].val.strip(), flags=re.I):
        idx = 1
    # Form B: `[a|an|the] <Struct>'s <field-ref> ...`
    else:
        s_pos = 0
        if tokens[0].kind == "text" and re.match(r"^(?:a|an|the)$", tokens[0].val.strip(), flags=re.I):
            s_pos = 1
        if (
            s_pos + 1 < len(tokens)
            and tokens[s_pos].kind == "ref"
            and tokens[s_pos + 1].kind == "text"
            and tokens[s_pos + 1].val.lstrip().startswith("'s")
        ):
            resolved_symbol = registry.resolve_token(tokens[s_pos], line, required=False)
            if resolved_symbol is not None and resolved_symbol.id == struct_symbol.id:
                remaining_str = tokens[s_pos + 1].val.lstrip()[2:].strip()
                if remaining_str:
                    return None
                idx = s_pos + 2
            else:
                return None
        else:
            return None

    subjects: list[tuple[str, str]] = []
    while idx < len(tokens):
        if tokens[idx].kind != "ref":
            break
        field_symbol = registry.resolve_token(tokens[idx], line, required=False)
        if field_symbol is None or not field_symbol.field_name or field_symbol.member_of != struct_symbol.local_name:
            break
        fspec = field_by_name.get(field_symbol.field_name)
        field_type = fspec.type if fspec is not None else (field_symbol.type or "")
        subjects.append((f"record.{field_symbol.field_name}", field_type))
        idx += 1
        # Check for compound subject connector (`and`, `, and`, `,`, `and its`) followed by another field ref
        if (
            idx + 1 < len(tokens)
            and tokens[idx].kind == "text"
            and re.match(r"^(?:,?\s*and(?:\s+its)?|,)$", tokens[idx].val.strip(), flags=re.I)
            and tokens[idx + 1].kind == "ref"
        ):
            next_symbol = registry.resolve_token(tokens[idx + 1], line, required=False)
            if next_symbol is not None and next_symbol.field_name and next_symbol.member_of == struct_symbol.local_name:
                idx += 1
                continue
        break
    if not subjects:
        return None
    return subjects, tokens[idx:]


def _compile_struct_invariant_clause(
    clause_tokens: list[Tok],
    default_subjects: list[tuple[str, str]],
    struct_symbol: Symbol,
    field_by_name: dict[str, FieldSpec],
    registry: SymbolRegistry,
    expr_compiler: Any,
    env: dict[str, str],
    line: int,
    source: str,
) -> tuple[list[str], list[tuple[str, str]]]:
    """Compile one atomic struct invariant clause, returning `(props, resolved_subjects)`."""
    tokens = list(clause_tokens)
    if not tokens:
        return [], default_subjects

    # Check explicit `is not the case that <subclause>` / `it is not the case that <subclause>`
    if tokens[0].kind == "text":
        neg_clause_match = re.match(r"^(?:it\s+)?is\s+not\s+the\s+case\s+that\b", tokens[0].val.strip(), flags=re.I)
        if neg_clause_match:
            remaining_non_clause = tokens[0].val.strip()[neg_clause_match.end() :].strip()
            sub_tokens = ([Tok("text", remaining_non_clause)] if remaining_non_clause else []) + tokens[1:]
            sub_props, sub_subjects = _compile_struct_invariant_clause(
                sub_tokens, [("record", struct_symbol.local_name)], struct_symbol, field_by_name, registry, expr_compiler, env, line, source
            )
            return [_negate_invariant_prop(" ∧ ".join(sub_props))], sub_subjects

    # 1. Check explicit leading subject override (`its <field>`, `the <Struct>'s <field>`, `the <Struct>`, `it`)
    subjects = list(default_subjects)
    saw_it = False
    field_extract = _extract_leading_fields(tokens, struct_symbol, field_by_name, registry, line)
    if field_extract is not None:
        subjects, rest = field_extract
    else:
        s_pos = 0
        if tokens[0].kind == "text" and re.match(r"^(?:a|an|the)$", tokens[0].val.strip(), flags=re.I):
            s_pos = 1
        if s_pos < len(tokens) and tokens[s_pos].kind == "ref":
            first_resolved_symbol = registry.resolve_token(tokens[s_pos], line, required=False)
            if first_resolved_symbol is not None and first_resolved_symbol.id == struct_symbol.id:
                subjects = [("record", struct_symbol.local_name)]
                rest = tokens[s_pos + 1 :]
            else:
                rest = tokens
        elif tokens[0].kind == "text" and re.match(r"^it\b", tokens[0].val.strip(), flags=re.I):
            saw_it = True
            remaining_item = re.sub(r"^it\b", "", tokens[0].val.strip(), count=1, flags=re.I).strip()
            rest = ([Tok("text", remaining_item)] if remaining_item else []) + tokens[1:]
        else:
            rest = tokens

    if not rest:
        raise CompileError(
            f"Empty predicate in invariant clause for '{struct_symbol.local_name}': {tokens_to_str(clause_tokens)}",
            source=source,
            line=line,
        )

    rest_text = " ".join(token.val.lower() for token in rest if token.kind == "text").strip()
    rest_refs = [token for token in rest if token.kind == "ref"]

    # 2. Form V1: `satisfies [the] <invariant-group-ref>` OR `satisfies [the] <Type-ref>['s] invariant(s)`
    if re.search(r"\bsatisfies\b", rest_text) and len(rest_refs) == 1:
        target_symbol = registry.resolve_token(rest_refs[0], line, required=False)
        invariant_fn: str | None = None
        invariant_subject_local: str | None = None
        if target_symbol is not None and target_symbol.kind == "invariant" and re.fullmatch(r"satisfies(?:\s+the)?", rest_text):
            invariant_fn = registry.ref_for_lean(target_symbol)
            subject_meta = (target_symbol.unit_meta or {}).get("inv_subject_type")
            if isinstance(subject_meta, str) and subject_meta:
                invariant_subject_local = subject_meta.split(".")[-1]
            elif target_symbol.params:
                explicit_param_list = explicit_params(target_symbol.params)
                if explicit_param_list and explicit_param_list[0].type:
                    invariant_subject_local = explicit_param_list[0].type.split(".")[-1]
        elif (
            target_symbol is not None
            and target_symbol.invariant_fn
            and re.search(r"\binvariants?\b", rest_text)
        ):
            invariant_fn = target_symbol.invariant_fn
            invariant_subject_local = target_symbol.local_name
        if invariant_fn is not None:
            # Resolve `it` to the subject whose type (or Option inner type) matches `invariant_subject_local`
            effective_subjects = subjects
            if saw_it and invariant_subject_local:
                matching = [
                    (expr, lean_type)
                    for expr, lean_type in subjects
                    if (lean_type[7:].strip() if lean_type.startswith("Option ") else lean_type).split(".")[-1] == invariant_subject_local
                ]
                if matching:
                    effective_subjects = matching
            out_props: list[str] = []
            for lhs_expr, lhs_type in effective_subjects:
                if lhs_type.startswith("Option "):
                    out_props.append(f"Option.elim {lhs_expr} True {invariant_fn}")
                else:
                    out_props.append(f"{invariant_fn} {lhs_expr}")
            return out_props, effective_subjects

    # 3. Form V2: `[does not | never] (satisfy|satisfies|have|has) [a|an] <pred-ref>` OR bare verb-phrase `<pred-ref>`
    if len(rest_refs) == 1 and not any(token.kind in ("var", "code", "cp", "byte") for token in rest):
        if re.match(
            r"^(?:(?:does\s+not\s+|do\s+not\s+|never\s+|always\s+)?(?:satisfy|satisfies|have|has)(?:\s+an?)?|\s*)$",
            rest_text,
        ):
            pred_symbol = registry.resolve_token(rest_refs[0], line, required=False)
            if pred_symbol is not None and pred_symbol.kind in ("predicate", "alias", "set"):
                negated = bool(re.search(r"\b(?:not|never)\b", rest_text))
                pred_fn = registry.ref_for_lean(pred_symbol)
                explicit_param_list = explicit_params(pred_symbol.params)
                p_type = explicit_param_list[-1].type if explicit_param_list else ""
                if p_type.split(".")[-1] == struct_symbol.local_name:
                    return [f"{pred_fn} record = {'false' if negated else 'true'}"], [("record", struct_symbol.local_name)]
                out_props = []
                for lhs_expr, lhs_type in subjects:
                    subject_var = _invariant_str_val_expr(lhs_expr, lhs_type, registry)
                    arg = subject_var if (p_type == "String" and subject_var is not None) else lhs_expr
                    out_props.append(f"{pred_fn} {arg} = {'false' if negated else 'true'}")
                return out_props, subjects

    # 4. Copula `is` / `are` forms
    negated = False
    rhs_tokens: list[Tok] = []
    found_verb = False
    for i, token in enumerate(rest):
        if token.kind == "text":
            variant_match = re.search(
                r"\b(?:(?:is|are)\s+always\s+not|(?:is|are)\s+never|(?:is|are)\s+always|never\s+has|always\s+has|(?:is|are)\s+not|is|are)\b",
                token.val,
                flags=re.I,
            )
            if variant_match:
                v_str = variant_match.group(0).lower()
                negated = ("not" in v_str) or ("never" in v_str)
                tail_text = token.val[variant_match.end() :].strip()
                rhs_tokens = ([Tok("text", tail_text)] if tail_text else []) + rest[i + 1 :]
                found_verb = True
                break
    if not found_verb:
        raise CompileError(
            f"Unrecognized invariant predicate phrasing for '{struct_symbol.local_name}': {tokens_to_str(clause_tokens)}",
            source=source,
            line=line,
        )

    out_props = []
    for lhs_expr, lhs_type in subjects:
        concl = _compile_struct_invariant_copula_rhs(
            lhs_expr, lhs_type, rhs_tokens, negated, struct_symbol, field_by_name, registry, expr_compiler, env, line, source
        )
        out_props.append(concl)
    return out_props, subjects


def _compile_struct_invariant_copula_rhs(
    lhs_expr: str,
    lhs_type: str,
    rhs_tokens: list[Tok],
    negated: bool,
    struct_symbol: Symbol,
    field_by_name: dict[str, FieldSpec],
    registry: SymbolRegistry,
    expr_compiler: Any,
    env: dict[str, str],
    line: int,
    source: str,
) -> str:
    """Compile the RHS of `<lhs> is/are [not] <rhs_toks>` for a single struct/field subject."""
    rhs_refs = [token for token in rhs_tokens if token.kind == "ref"]
    rhs_text = " ".join(token.val.lower() for token in rhs_tokens if token.kind == "text").strip()

    # 4a. `only when <cond>` / `only if <cond>` (e.g. `is an empty value only when the record's kind is "local"`)
    ow_split: tuple[list[Tok], list[Tok]] | None = None
    for idx, token in enumerate(rhs_tokens):
        if token.kind == "text":
            otherwise_match = re.search(r"\bonly\s+(?:when|if)\b", token.val, flags=re.I)
            if otherwise_match:
                pre = token.val[: otherwise_match.start()].strip()
                post = token.val[otherwise_match.end() :].strip()
                lhs_part = rhs_tokens[:idx] + ([Tok("text", pre)] if pre else [])
                cond_part = ([Tok("text", post)] if post else []) + rhs_tokens[idx + 1 :]
                ow_split = (lhs_part, cond_part)
                break
    if ow_split is not None and not negated:
        var_part, cond_part = ow_split
        is_opt = lhs_type.startswith("Option ")
        inner_type = lhs_type[7:].strip() if is_opt else lhs_type
        sum_symbol = registry.find_sum_type(inner_type)
        if sum_symbol is not None:
            matched_v = _match_sum_variants(var_part, sum_symbol, registry, line)
            if matched_v is not None and len(matched_v) == 1:
                char = matched_v[0]
                cond_props, _ = _compile_struct_invariant_clause(
                    cond_part, [("record", struct_symbol.local_name)], struct_symbol, field_by_name, registry, expr_compiler, env, line, source
                )
                cond_s = " ∧ ".join(cond_props)
                if sum_symbol.manual is None:
                    capture_expr = char.ctor[0].upper() + char.ctor[1:]
                    if is_opt:
                        return f"(∀ value, {lhs_expr} = some value → {sum_symbol.local_name}.is{capture_expr} value = true → {cond_s})"
                    return f"({sum_symbol.local_name}.is{capture_expr} {lhs_expr} = true → {cond_s})"
                if char.payload_type is None:
                    antecedent = f"{lhs_expr} = some .{char.ctor}" if is_opt else f"{lhs_expr} = .{char.ctor}"
                    return f"({antecedent} → {cond_s})"
                antecedent = f"{lhs_expr} = some (.{char.ctor} value)" if is_opt else f"{lhs_expr} = .{char.ctor} value"
                return f"(∀ value, {antecedent} → {cond_s})"

    # 4b. `null` / `non-null`
    if not rhs_refs and not any(token.kind in ("var", "code", "cp", "byte") for token in rhs_tokens):
        if rhs_text == "null":
            return f"{lhs_expr}.isSome = true" if negated else f"{lhs_expr} = none"
        if rhs_text == "non-null":
            return f"{lhs_expr} = none" if negated else f"{lhs_expr}.isSome = true"
        if rhs_text in ("the empty string", "empty string"):
            val_expr = _invariant_str_val_expr(lhs_expr, lhs_type, registry) or lhs_expr
            return f'{val_expr} ≠ ""' if negated else f'{val_expr} = ""'

    # 4c. String literal: `"<code>lit</code>"`
    codes = [token for token in rhs_tokens if token.kind == "code"]
    if len(codes) == 1 and not rhs_refs and re.match(r'^[""\u201c\u201d\s]*$', rhs_text):
        val_expr = _invariant_str_val_expr(lhs_expr, lhs_type, registry) or lhs_expr
        lit = lean_str(codes[0].val)
        return f"{val_expr} ≠ {lit}" if negated else f"{val_expr} = {lit}"

    # 4d. Function/table equality: `[the] <fn-ref> (?:for|of) <arg-toks>`
    for idx, token in enumerate(rhs_tokens):
        if token.kind == "text":
            for_each_match = re.search(r"\b(?:for|of)\b", token.val, flags=re.I)
            if for_each_match:
                pre_tokens = token.val[: for_each_match.start()].strip()
                post_tokens = token.val[for_each_match.end() :].strip()
                fn_part = rhs_tokens[:idx] + ([Tok("text", pre_tokens)] if pre_tokens else [])
                arg_part = ([Tok("text", post_tokens)] if post_tokens else []) + rhs_tokens[idx + 1 :]
                fn_refs = [r for r in fn_part if r.kind == "ref"]
                fn_text = " ".join(x.val.lower() for x in fn_part if x.kind == "text").strip()
                if len(fn_refs) == 1 and re.match(r"^(?:the|a|an)?$", fn_text):
                    field_symbol = registry.resolve_token(fn_refs[0], line, required=False)
                    if field_symbol is not None and field_symbol.kind in ("lookup-table", "algorithm", "predicate", "alias"):
                        arg_ext = _extract_leading_fields(arg_part, struct_symbol, field_by_name, registry, line)
                        arg_expr: str | None = None
                        arg_type = ""
                        if arg_ext is not None and len(arg_ext[0]) == 1 and not arg_ext[1]:
                            arg_expr, arg_type = arg_ext[0][0]
                        elif len(arg_part) == 1 and arg_part[0].kind == "text" and arg_part[0].val.strip().lower() == "it":
                            arg_expr, arg_type = "record", struct_symbol.local_name
                        if arg_expr is not None:
                            explicit_param_list = explicit_params(field_symbol.params)
                            want_arg_type = explicit_param_list[-1].type if explicit_param_list else ""
                            if want_arg_type == "String":
                                arg_expr = _invariant_str_val_expr(arg_expr, arg_type, registry) or arg_expr
                            call_expr = f"{registry.ref_for_lean(field_symbol)} {arg_expr}"
                            return_type = field_symbol.return_type or ""
                            lhs_cmp = lhs_expr
                            rhs_cmp = call_expr
                            if lhs_type.startswith("Option ") and return_type and not return_type.startswith("Option "):
                                rhs_cmp = f"some ({call_expr})"
                            elif return_type == "String" and _invariant_str_val_expr(lhs_expr, lhs_type, registry) is not None:
                                lhs_cmp = _invariant_str_val_expr(lhs_expr, lhs_type, registry) or lhs_expr
                            return f"{lhs_cmp} ≠ {rhs_cmp}" if negated else f"{lhs_cmp} = {rhs_cmp}"
                break

    # 4e. Sum-variant membership (`Option <Sum>` or `<Sum>`), optionally with `non-empty` on a single list variant
    is_opt = lhs_type.startswith("Option ")
    inner_type = lhs_type[7:].strip() if is_opt else lhs_type
    sum_symbol = registry.find_sum_type(inner_type)
    if sum_symbol is not None:
        matched_variants = _match_sum_variants(rhs_tokens, sum_symbol, registry, line)
        if matched_variants is not None:
            return _emit_sum_variant_prop(lhs_expr, is_opt, sum_symbol, matched_variants, negated)
        non_empty_ctor = _match_non_empty_list_sum_variant(rhs_tokens, sum_symbol, registry, line)
        if non_empty_ctor is not None:
            if negated:
                if is_opt:
                    return f"(∀ items, {lhs_expr} = some (.{non_empty_ctor.ctor} items) → items = [])"
                return f"(∀ items, {lhs_expr} = .{non_empty_ctor.ctor} items → items = [])"
            if is_opt:
                return f"(∃ items, {lhs_expr} = some (.{non_empty_ctor.ctor} items) ∧ items ≠ [])"
            return f"(∃ items, {lhs_expr} = .{non_empty_ctor.ctor} items ∧ items ≠ [])"

    # 4f. `[a(n)] [<transform-ref>] <grammar-or-pred-ref>`
    pred_prop = _compile_invariant_rhs_pred_or_transform(lhs_expr, lhs_type, rhs_tokens, negated, registry, line)
    if pred_prop is not None:
        return pred_prop

    # 4g. General fallback: synthesize `<record/record.field> is [not] <rhs_toks>` and compile as Bool condition
    synth: list[Tok] = [Tok("var", "record")]
    if lhs_expr.startswith("record."):
        field_name = lhs_expr[len("record.") :]
        fspec = field_by_name.get(field_name)
        if fspec is not None and fspec.spec_id:
            synth = [Tok("var", "record"), Tok("text", "'s"), Tok("ref", field_name, {"href": f"#{fspec.spec_id}"})]
    synth.append(Tok("text", "is not" if negated else "is"))
    synth.extend(rhs_tokens)
    bcond = expr_compiler.compile_condition_tokens(synth, env, line)
    return f"{bcond} = true"


def _match_non_empty_list_sum_variant(
    rhs_tokens: list[Tok],
    sum_symbol: Symbol,
    registry: SymbolRegistry,
    line: int,
) -> CtorSpec | None:
    """Match `[a|an|the] non-empty <list-bearing sum variant>` and return its `CtorSpec`."""
    saw_non_empty = False
    stripped_tokens: list[Tok] = []
    for token in rhs_tokens:
        if token.kind == "text" and re.search(r"\bnon-?empty\b", token.val, flags=re.I):
            saw_non_empty = True
            cleaned = re.sub(r"\bnon-?empty\b", " ", token.val, flags=re.I)
            if cleaned.strip():
                stripped_tokens.append(Tok("text", cleaned))
        else:
            stripped_tokens.append(token)
    if not saw_non_empty:
        return None
    matched = _match_sum_variants(stripped_tokens, sum_symbol, registry, line)
    if matched is None or len(matched) != 1:
        return None
    ctor = matched[0]
    if ctor.is_list or (ctor.payload_type or "").startswith("List "):
        return ctor
    return None


def _compile_struct_invariant_sentence(
    tokens: list[Tok],
    struct_symbol: Symbol,
    field_by_name: dict[str, FieldSpec],
    registry: SymbolRegistry,
    expr_compiler: Any,
    env: dict[str, str],
    line: int,
    source: str,
) -> str:
    """Compile one single-sentence struct invariant into a Lean `Prop` string."""
    # Form 1: Conditional `If <antecedent>, [then] <consequent>`
    if tokens[0].kind == "text" and re.match(r"^if\b", tokens[0].val.strip(), flags=re.I):
        first_remaining = re.sub(r"^if\b", "", tokens[0].val.strip(), count=1, flags=re.I).strip()
        body_tokens = ([Tok("text", first_remaining)] if first_remaining else []) + tokens[1:]
        # Split at the first comma separating antecedent and consequent
        comma_split: tuple[list[Tok], list[Tok]] | None = None
        for idx, token in enumerate(body_tokens):
            if token.kind == "text" and "," in token.val:
                ctor_pos = token.val.find(",")
                pre = token.val[:ctor_pos].strip()
                post = re.sub(r"^then\b", "", token.val[ctor_pos + 1 :].strip(), count=1, flags=re.I).strip()
                antecedent_part = body_tokens[:idx] + ([Tok("text", pre)] if pre else [])
                cons_part = ([Tok("text", post)] if post else []) + body_tokens[idx + 1 :]
                comma_split = (antecedent_part, cons_part)
                break
        if comma_split is None:
            raise CompileError(
                f"Conditional invariant missing comma between antecedent and consequent: {tokens_to_str(tokens)}",
                source=source,
                line=line,
            )
        antecedent_part, cons_part = comma_split
        antecedent_props, antecedent_subjects = _compile_struct_invariant_clause(
            antecedent_part, [("record", struct_symbol.local_name)], struct_symbol, field_by_name, registry, expr_compiler, env, line, source
        )
        cons_parts = _split_invariant_conjuncts(cons_part, struct_symbol, registry, line)
        # Idiomatic collapse: `If a S's f is non-null, it satisfies the T invariants` -> `Option.elim u.f True T.Invariant`
        if (
            len(antecedent_props) == 1
            and antecedent_props[0].endswith(".isSome = true")
            and len(antecedent_subjects) == 1
            and antecedent_subjects[0][1].startswith("Option ")
            and len(cons_parts) == 1
        ):
            clause_props, _ = _compile_struct_invariant_clause(
                cons_parts[0], antecedent_subjects, struct_symbol, field_by_name, registry, expr_compiler, env, line, source
            )
            if len(clause_props) == 1 and clause_props[0].startswith(f"Option.elim {antecedent_subjects[0][0]} True "):
                return clause_props[0]
        consequent_props: list[str] = []
        current_subjects = antecedent_subjects
        for consequent_part in cons_parts:
            component_props, current_subjects = _compile_struct_invariant_clause(
                consequent_part, current_subjects, struct_symbol, field_by_name, registry, expr_compiler, env, line, source
            )
            consequent_props.extend(component_props)
        hypothesis_prop = " ∧ ".join(antecedent_props)
        conclusion_prop = " ∧ ".join(consequent_props)
        return f"({hypothesis_prop} → {conclusion_prop})"

    # Form 2: Declarative `[A|An|The] [<mod-pred>...] <Struct>['s <field>...] <predicate-list>`
    subject_idx = next(
        (
            i
            for i, token in enumerate(tokens)
            if token.kind == "ref"
            and (resolved_symbol := registry.resolve_token(token, line, required=False)) is not None
            and resolved_symbol.id == struct_symbol.id
        ),
        None,
    )
    if subject_idx is None:
        raise CompileError(
            f"Invariant block does not reference subject struct '{struct_symbol.local_name}': {tokens_to_str(tokens)}",
            source=source,
            line=line,
        )

    hyp_conds: list[str] = []
    for index_part, token in enumerate(tokens[:subject_idx]):
        if token.kind == "ref":
            pred_symbol = registry.resolve_token(token, line, required=False)
            if pred_symbol is not None and pred_symbol.kind in ("predicate", "alias", "set"):
                pred_fn = registry.ref_for_lean(pred_symbol)
                negated_modifier = (
                    index_part > 0
                    and tokens[index_part - 1].kind == "text"
                    and bool(re.search(r"(?:\bnot\s*$|\bnon-\s*$)", tokens[index_part - 1].val, flags=re.I))
                )
                hyp_conds.append(f"{pred_fn} record = {'false' if negated_modifier else 'true'}")

    # Extract optional possessive field(s) right after `<Struct>`
    field_extract = _extract_leading_fields(tokens[subject_idx:], struct_symbol, field_by_name, registry, line)
    if field_extract is not None:
        init_subjects, pred_tokens = field_extract
    else:
        init_subjects = [("record", struct_symbol.local_name)]
        pred_tokens = tokens[subject_idx + 1 :]

    pred_parts = _split_invariant_conjuncts(pred_tokens, struct_symbol, registry, line)
    conclusion_props: list[str] = []
    current_subjects = init_subjects
    for pred_part in pred_parts:
        pred_part_props, current_subjects = _compile_struct_invariant_clause(
            pred_part, current_subjects, struct_symbol, field_by_name, registry, expr_compiler, env, line, source
        )
        conclusion_props.extend(pred_part_props)

    conclusion_prop = " ∧ ".join(conclusion_props)
    if hyp_conds:
        return f"({' ∧ '.join(hyp_conds)} → {conclusion_prop})"
    return conclusion_prop


def compile_struct_invariant(
    invariant_els: list[Element],
    struct_symbol: Symbol,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Compile one or more normative `.invariant` blocks for `struct_sym` into `def <Struct>.Invariant (record : <Struct>) : Prop`."""
    from .expr import ExprCompiler

    expr_compiler = ExprCompiler(registry, source)
    clauses: list[str] = []
    anchor_ids: list[str] = []
    first_line = el_line(invariant_els[0])
    field_by_name = {field.name: field for field in (struct_symbol.fields or [])}
    env = {"record": "record", "_ty_record": struct_symbol.local_name}

    for invariant_el in invariant_els:
        line = el_line(invariant_el)
        invariant_id, sentence = _extract_single_invariant_sentence(invariant_el, ignored_classes, source)
        anchor_ids.append(invariant_id)
        clauses.append(
            _compile_struct_invariant_sentence(
                sentence, struct_symbol, field_by_name, registry, expr_compiler, env, line, source
            )
        )

    invariant_name = f"{struct_symbol.local_name}.Invariant"
    struct_symbol.invariant_fn = invariant_name
    body = " ∧ ".join(clauses)
    _record_invariant_deps(invariant_name, clauses, registry)
    anchors_str = ", ".join(f"`#{anchor_id}`" for anchor_id in anchor_ids)
    return [
        f"/-- Well-formedness invariant for `{struct_symbol.local_name}`, compiled from `{source}`:L{first_line} ({anchors_str}). -/",
        f"def {invariant_name} (record : {struct_symbol.local_name}) : Prop :=",
        f"  {body}",
    ]


def compile_invariant_group(
    items: list[InvariantGroupItem],
    group_symbol: Symbol,
    subject_symbol: Symbol,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
    *,
    group_line: int,
) -> list[str]:
    """Compile a `<dfn lean-invariant>` + `<ul>` group for a `struct` or `sum` type into a Lean `Prop` definition."""
    invariant_name = group_symbol.local_name
    subject_type = _invariant_type_ref_name(subject_symbol, registry)
    if not items:
        raise CompileError(
            f"Invariant group `{invariant_name}` has no invariant items.",
            source=source,
            line=group_line,
        )

    if subject_symbol.kind == "struct":
        from .expr import ExprCompiler

        expr_compiler = ExprCompiler(registry, source)
        field_by_name = {field.name: field for field in (subject_symbol.fields or [])}
        env = {"record": "record", "_ty_record": subject_symbol.local_name}
        clauses: list[str] = []
        source_anchors: list[str] = []

        for item in items:
            if item.kind == "group_ref":
                assert item.group_symbol is not None
                ref_fn = registry.ref_for_lean(item.group_symbol)
                clauses.append(f"{ref_fn} record")
                source_anchors.append(f"#{item.anchor_id}")
            else:
                assert item.invariant_el is not None
                invariant_id, sentence = _extract_single_invariant_sentence(item.invariant_el, ignored_classes, source)
                clause_prop = _compile_struct_invariant_sentence(
                    sentence,
                    subject_symbol,
                    field_by_name,
                    registry,
                    expr_compiler,
                    env,
                    el_line(item.invariant_el),
                    source,
                )
                clauses.append(clause_prop)
                source_anchors.append(f"#{invariant_id}")

        body = " ∧ ".join(clauses)
        _record_invariant_deps(invariant_name, clauses, registry)
        anchors_str = ", ".join(f"`{anchor}`" for anchor in source_anchors)
        return [
            f"/-- Invariant `{invariant_name}` for `{subject_symbol.local_name}`, compiled from `{source}`:L{group_line} (`#{group_symbol.id}`; clauses: {anchors_str}). -/",
            f"def {invariant_name} (record : {subject_type}) : Prop :=",
            f"  {body}",
        ]

    # Sum-type invariant group
    ctors = subject_symbol.ctors or []
    ctor_clauses: dict[str, list[str]] = {}
    group_ref_calls: list[str] = []
    all_clause_strs: list[str] = []
    source_anchors = []

    for item in items:
        if item.kind == "group_ref":
            assert item.group_symbol is not None
            ref_fn = registry.ref_for_lean(item.group_symbol)
            call_expr = f"{ref_fn} value"
            group_ref_calls.append(call_expr)
            all_clause_strs.append(call_expr)
            source_anchors.append(f"#{item.anchor_id}")
        else:
            assert item.invariant_el is not None
            invariant_id, sentence = _extract_single_invariant_sentence(item.invariant_el, ignored_classes, source)
            ctor_name, clause_props = _compile_sum_invariant_sentence(
                sentence, subject_symbol, registry, el_line(item.invariant_el), source
            )
            ctor_clauses.setdefault(ctor_name, []).extend(clause_props)
            all_clause_strs.extend(clause_props)
            source_anchors.append(f"#{invariant_id}")

    _record_invariant_deps(invariant_name, all_clause_strs, registry)
    anchors_str = ", ".join(f"`{anchor}`" for anchor in source_anchors)
    doc_line = (
        f"/-- Invariant `{invariant_name}` for `{subject_symbol.local_name}`, "
        f"compiled from `{source}`:L{group_line} (`#{group_symbol.id}`; clauses: {anchors_str}). -/"
    )

    if not group_ref_calls:
        return [
            doc_line,
            f"def {invariant_name} : {subject_type} → Prop",
            *_emit_sum_match_arms(ctors, ctor_clauses),
        ]
    if not ctor_clauses:
        return [
            doc_line,
            f"def {invariant_name} (value : {subject_type}) : Prop :=",
            f"  {' ∧ '.join(group_ref_calls)}",
        ]
    return [
        doc_line,
        f"def {invariant_name} (value : {subject_type}) : Prop :=",
        f"  {' ∧ '.join(group_ref_calls)} ∧",
        "  (match value with",
        *_emit_sum_match_arms(ctors, ctor_clauses, indent="  "),
        "  )",
    ]


def compile_type_invariant(
    invariant_els: list[Element],
    type_symbol: Symbol,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Dispatch `.invariant` compilation for either a `struct` or a `sum` (compiled or manual) type."""
    if type_symbol.kind == "struct":
        return compile_struct_invariant(invariant_els, type_symbol, registry, ignored_classes, source)
    return compile_sum_invariant(invariant_els, type_symbol, registry, ignored_classes, source)


def compile_unit(
    p_el: Element,
    dfn_el: Element,
    symbol: Symbol,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Compile a `lean-kind=unit` escaped/composite token definition."""
    line = el_line(dfn_el) or el_line(p_el)
    tokens = tokenize_inline(p_el, ignored_classes)
    rhs = _split_after_copula(tokens, line, source)
    code_points = [int(token.meta["int"]) for token in rhs if token.kind == "cp"]
    refs = [token for token in rhs if token.kind == "ref"]
    text = " ".join(token.val.lower() for token in rhs if token.kind == "text")

    # Form 1: Escaped atom (`consisting of U+XXXX followed by two <pred>`)
    if len(code_points) == 1 and refs and "followed by" in text:
        pred_symbols = [registry.resolve_token(ref_token, line, required=True) for ref_token in refs]
        pred_symbol = next((s for s in pred_symbols if s is not None and s.kind in ("set", "predicate")), None)
        if pred_symbol is None:
            raise CompileError(
                f"Expected character-class predicate reference in unit '{symbol.local_name}': {tokens_to_str(rhs)}",
                source=source,
                line=line,
            )
        esc_ch = lean_char(code_points[0])
        pred_ref = registry.ref_for_lean(pred_symbol)
        symbol.unit_meta = {
            "form": "escaped",
            "esc_cp": code_points[0],
            "esc_pred": pred_symbol.lean_name,
            "esc_pred_local": pred_ref,
        }
        helper_name = f"{symbol.local_name}List"
        symbol.list_helper = bs_lean.qualifyLeanName(helper_name, registry.namespace)
        symbol.params = [ParamSpec(name="str", type="String")]
        symbol.return_type = "Bool"
        symbol.type = "String → Bool"
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
            f"def {helper_name} (chars : List Char) : Bool :=",
            f"  Bikeshed2Lean.hasPairMatching {esc_ch} {pred_ref} chars",
            "",
            f"def {symbol.local_name} (str : String) : Bool :=",
            f"  {helper_name} str.toList",
        ]

    # Form 2: Union of single-char set and escaped unit (`<set-ref> and <escaped-unit-ref>`)
    if not code_points and len(refs) >= 2:
        resolved = [registry.resolve_token(ref_token, line, required=True) for ref_token in refs]
        set_symbol = next((s for s in resolved if s is not None and s.kind == "set"), None)
        esc_symbol = next(
            (s for s in resolved if s is not None and s.kind == "unit" and s.unit_meta and s.unit_meta.get("form") == "escaped"),
            None,
        )
        if set_symbol is None or esc_symbol is None or esc_symbol.unit_meta is None:
            raise CompileError(
                f"Composite unit '{symbol.local_name}' must reference a `set` and an escaped `unit`: {tokens_to_str(rhs)}",
                source=source,
                line=line,
            )
        escaped_code_point = int(esc_symbol.unit_meta["esc_cp"])
        esc_pred_symbol = registry.by_lean_name.get(str(esc_symbol.unit_meta["esc_pred"]))
        esc_pred_ref = registry.ref_for_lean(esc_pred_symbol) if esc_pred_symbol else str(esc_symbol.unit_meta["esc_pred"])
        single_ref = registry.ref_for_lean(set_symbol)
        symbol.unit_meta = {
            "form": "sequence",
            "single_pred": set_symbol.lean_name,
            "esc_cp": escaped_code_point,
            "esc_pred": str(esc_symbol.unit_meta["esc_pred"]),
        }
        symbol.params = [ParamSpec(name="excluded", type="Char → Bool"), ParamSpec(name="chars", type="List Char")]
        symbol.return_type = "Bool"
        symbol.type = "(Char → Bool) → List Char → Bool"
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
            f"def {symbol.local_name} (excluded : Char → Bool) (chars : List Char) : Bool :=",
            f"  Bikeshed2Lean.matchesEscapedUnits {single_ref} {lean_char(escaped_code_point)} {esc_pred_ref} excluded chars",
        ]

    raise CompileError(f"Unrecognized unit definition '{symbol.local_name}': {tokens_to_str(rhs)}", source=source, line=line)


def _unique_vars(tokens: list[Tok]) -> list[str]:
    out: list[str] = []
    for token in tokens:
        if token.kind == "var":
            v = sanitize_ident(token.val)
            if v not in out:
                out.append(v)
    return out


def compile_alias(
    p_el: Element,
    dfn_el: Element,
    symbol: Symbol,
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Compile a `lean-kind=alias` synonym, converse, or boolean negation wrapper from prose."""
    line = el_line(dfn_el) or el_line(p_el)
    tokens = tokenize_inline(p_el, ignored_classes)
    sentences = _split_token_sentences(tokens)
    sent_tokens: list[Tok] = tokens
    dfn_idx_in_sent = -1
    for s in sentences:
        idx_s = next((i for i, token in enumerate(s) if token.kind == "dfn" and token.meta.get("id") == symbol.id), -1)
        if idx_s >= 0:
            sent_tokens = s
            dfn_idx_in_sent = idx_s
            break
    dfn_idx_full = next((i for i, token in enumerate(tokens) if token.kind == "dfn" and token.meta.get("id") == symbol.id), -1)

    # Locate immediately preceding `<dfn>` in the same `<p>` (for converse or negated sibling aliases)
    prev_dfn_symbol: Symbol | None = None
    if dfn_idx_full > 0:
        for j in range(dfn_idx_full - 1, -1, -1):
            if tokens[j].kind == "dfn":
                ref_id = tokens[j].meta.get("id") or ""
                prev_dfn_symbol = registry.local_symbols.get(ref_id)
                if prev_dfn_symbol is not None:
                    break

    # Detect parenthetical `(and conversely, <var>B</var> is a <dfn>...</dfn> of <var>A</var>)`
    is_converse = False
    paren_tokens: list[Tok] = []
    before_paren_tokens: list[Tok] = []
    if dfn_idx_in_sent >= 0:
        open_idx: int | None = None
        for j in range(dfn_idx_in_sent - 1, -1, -1):
            if sent_tokens[j].kind == "text":
                if ")" in sent_tokens[j].val and "(" not in sent_tokens[j].val:
                    break
                if "(" in sent_tokens[j].val:
                    open_idx = j
                    break
        close_idx: int | None = None
        if open_idx is not None:
            for j in range(dfn_idx_in_sent + 1, len(sent_tokens)):
                if sent_tokens[j].kind == "text" and ")" in sent_tokens[j].val:
                    close_idx = j
                    break
        if open_idx is not None and close_idx is not None:
            paren_tokens = sent_tokens[open_idx : close_idx + 1]
            paren_text = " ".join(token.val.lower() for token in paren_tokens if token.kind == "text")
            if "conversely" in paren_text:
                is_converse = True
                before_paren_tokens = sent_tokens[:open_idx]

    sent_text = " ".join(token.val.lower() for token in sent_tokens if token.kind == "text")
    after_dfn_tokens = sent_tokens[dfn_idx_in_sent:] if dfn_idx_in_sent >= 0 else sent_tokens
    p_text = " ".join(token.val.lower() for token in after_dfn_tokens if token.kind == "text")
    dfn_text = clean_whitespace(el_text(dfn_el, ignored_classes)).lower()
    raw_negated = (
        bool(re.search(r"\b(?:is\s+not|does\s+not|not\s+a)\b", dfn_text))
        or bool(re.search(r"\b(?:is\s+not|does\s+not|not\s+a)\b", p_text))
    )

    target_symbol: Symbol | None = None
    # Tier 1: Parenthetical `conversely` targets immediately preceding `<dfn>` in same `<p>`
    if is_converse and prev_dfn_symbol is not None:
        target_symbol = prev_dfn_symbol
    # Tier 2: Negated sibling sentence right after a Bool-returning `<dfn>` in same `<p>` (without `synonym`)
    elif prev_dfn_symbol is not None and raw_negated and prev_dfn_symbol.return_type == "Bool" and "synonym" not in sent_text:
        target_symbol = prev_dfn_symbol
    # Tier 3: First non-type, non-field link in the defining sentence after `<dfn>`
    if target_symbol is None:
        scan_start = dfn_idx_in_sent + 1 if dfn_idx_in_sent >= 0 else 0
        for token in sent_tokens[scan_start:]:
            if token.kind == "ref":
                candidate = registry.resolve_token(token, line, required=False)
                if (
                    candidate is not None
                    and candidate.id != symbol.id
                    and candidate.kind not in ("type", "struct", "field")
                    and candidate.field_name is None
                ):
                    target_symbol = candidate
                    break
    if target_symbol is None:
        raise CompileError(
            f"Could not infer target symbol for alias '{symbol.local_name}' from prose.",
            source=source,
            line=line,
        )

    is_negated = raw_negated and (target_symbol.return_type == "Bool")
    explicit_params_str = el_attr(dfn_el, "data-lean-params") or el_attr(p_el, "data-lean-params")

    # Infer parameter permutation from `<var>` order in `conversely` or `synonym for` clauses
    alias_vars: list[str] = []
    ref_vars: list[str] = []
    if is_converse:
        alias_vars = _unique_vars(paren_tokens)
        ref_vars = _unique_vars(before_paren_tokens)
    elif "synonym" in sent_text:
        syn_pat = re.compile(r"\b(?:can\s+be\s+used\s+as\s+a\s+)?synonym\s+for\b", re.I)
        lhs_syn: list[Tok] = []
        rhs_syn: list[Tok] = []
        seen_syn = False
        for token in sent_tokens:
            if not seen_syn and token.kind == "text":
                str_match = syn_pat.search(token.val)
                if str_match:
                    pre = token.val[: str_match.start()].strip()
                    post = token.val[str_match.end() :].strip()
                    if pre:
                        lhs_syn.append(Tok("text", pre))
                    if post:
                        rhs_syn.append(Tok("text", post))
                    seen_syn = True
                    continue
            if seen_syn:
                rhs_syn.append(token)
            else:
                lhs_syn.append(token)
        if seen_syn:
            alias_vars = _unique_vars(lhs_syn)
            ref_vars = _unique_vars(rhs_syn)

    target_exps = [param for param in target_symbol.params if not (param.implicit or param.instance)]
    impls = [param for param in target_symbol.params if param.implicit or param.instance]
    call_arg_override: list[str] | None = None

    if explicit_params_str:
        params = parse_lean_params(explicit_params_str)
    elif alias_vars and len(alias_vars) == len(target_exps):
        by_name = {param.name: param for param in target_exps}
        if all(v in by_name for v in alias_vars):
            params = list(impls) + [by_name[v] for v in alias_vars]
        elif len(ref_vars) == len(target_exps) and set(alias_vars) == set(ref_vars):
            ref_to_spec = {ref_vars[i]: target_exps[i] for i in range(len(target_exps))}
            params = list(impls) + [
                ParamSpec(
                    name=v,
                    type=ref_to_spec[v].type,
                    default=ref_to_spec[v].default,
                    optional=ref_to_spec[v].optional,
                )
                for v in alias_vars
            ]
            call_arg_override = list(ref_vars)
        else:
            params = list(target_symbol.params)
    else:
        params = list(target_symbol.params)

    symbol.params = params
    symbol.return_type = target_symbol.return_type
    symbol.effect = target_symbol.effect
    symbol.type = target_symbol.type

    binders = " ".join(param.to_lean_binder() for param in params)
    # Forward arguments in target's explicit parameter order
    self_exps = [param for param in params if not (param.implicit or param.instance)]
    self_names = {param.name for param in self_exps}
    call_args: list[str] = []
    if call_arg_override is not None:
        call_args = call_arg_override
    else:
        for idx, target_param in enumerate(target_exps):
            if target_param.name in self_names:
                call_args.append(target_param.name)
            elif idx < len(self_exps):
                call_args.append(self_exps[idx].name)
            elif target_param.default is not None:
                call_args.append(target_param.default)
            else:
                raise CompileError(
                    f"Alias '{symbol.local_name}' cannot forward parameter '{target_param.name}' to '{target_symbol.local_name}'.",
                    source=source,
                    line=line,
                )

    target_call = registry.ref_for_lean(target_symbol)
    if call_args:
        call_expr = f"{target_call} " + " ".join(call_args)
    else:
        call_expr = target_call
    if is_negated:
        call_expr = f"!({call_expr})"

    ret_part = f" : {symbol.return_type}" if symbol.return_type else ""
    signature = f"def {symbol.local_name}" + (f" {binders}" if binders else "") + f"{ret_part} :="
    return [
        f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
        signature,
        f"  {call_expr}",
    ]
