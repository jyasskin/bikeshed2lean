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
    clean_ws,
    dfn_names,
    direct_children,
    el_attr,
    el_line,
    el_text,
    find_all,
    lean_char,
    lean_str,
    sanitize_ident,
    tok_str,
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
    format_fn_type,
    format_params_sig,
    is_value_identity_base_type,
    parse_lean_params,
    uint_bound,
)


def _split_after_copula(toks: list[Tok], line: int, source: str) -> list[Tok]:
    """Return tokens after the defining copula (`consisting of`, `consists of`, `is defined as`, or `is`/`are`)."""
    dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn"), -1)
    search_start = dfn_idx + 1 if dfn_idx >= 0 else 0
    for pat in (r"\b(?:consisting\s+of|consists\s+of|is\s+defined\s+as)\b", r"\b(?:are|is)\b"):
        for idx in range(search_start, len(toks)):
            t = toks[idx]
            if t.kind != "text":
                continue
            m = re.search(pat, t.val, flags=re.I)
            if m:
                rem = t.val[m.end() :].strip()
                rhs = ([Tok("text", rem)] if rem else []) + toks[idx + 1 :]
                return _trim_first_sentence(rhs)
    raise CompileError(
        f"Missing defining copula ('is'/'are'/'consisting of') in {tok_str(toks)}",
        source=source,
        line=line,
    )


def _trim_first_sentence(toks: list[Tok]) -> list[Tok]:
    """Keep tokens up to the first sentence-ending period."""
    out: list[Tok] = []
    for t in toks:
        if t.kind == "text":
            m = re.search(r"\.(?:\s|$)", t.val)
            if m:
                pre = t.val[: m.start()].strip()
                if pre:
                    out.append(Tok("text", pre))
                break
        out.append(t)
    return out


def compile_const(
    p_el: Element,
    dfn_el: Element,
    sym: Symbol,
    ignored_classes: frozenset[str],
    source: str,
) -> tuple[list[str], str]:
    """Compile a `lean-kind=const` definition (`The <dfn>X</dfn> is \"<code>...</code>\".`)."""
    line = el_line(dfn_el) or el_line(p_el)
    toks = tokenize_inline(p_el, ignored_classes)
    rhs = _split_after_copula(toks, line, source)
    explicit_ty = el_attr(dfn_el, "data-lean-type") or el_attr(p_el, "data-lean-type")

    codes = [t for t in rhs if t.kind == "code"]
    cps = [t for t in rhs if t.kind == "cp"]
    bs = [t for t in rhs if t.kind == "byte"]

    if len(codes) == 1 and not cps and not bs:
        ty = explicit_ty or "String"
        val_expr = lean_str(codes[0].val)
    elif len(cps) == 1 and not codes and not bs:
        ty = explicit_ty or "Char"
        val_expr = lean_char(int(cps[0].meta["int"]))
    elif len(bs) == 1 and not codes and not cps:
        ty = explicit_ty or "UInt8"
        val_expr = f"0x{int(bs[0].meta['int']):02X}"
    else:
        plain = " ".join(t.val for t in rhs if t.kind == "text").strip(" .")
        m_int = re.match(r"^(-?(?:0x[0-9a-fA-F]+|\d+))$", plain)
        if m_int:
            ty = explicit_ty or ("Int" if plain.startswith("-") else "Nat")
            val_expr = m_int.group(1)
        elif plain.lower() in ("true", "false"):
            ty = explicit_ty or "Bool"
            val_expr = plain.lower()
        else:
            raise CompileError(
                f"Unrecognized constant definition for '{sym.local_name}': {tok_str(rhs)}",
                source=source,
                line=line,
            )

    sym.type = ty
    sym.return_type = ty
    lines = [
        f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
        f"def {sym.local_name} : {ty} :=",
        f"  {val_expr}",
    ]
    return lines, ty


def _resolve_set_pred_ref(
    tok: Tok,
    reg: SymbolRegistry,
    is_byte: bool,
    line: int,
    source: str,
    *,
    is_char_like: bool = False,
) -> str | None:
    sym = reg.resolve_tok(tok, line, required=True)
    assert sym is not None
    if sym.kind == "type":
        # Domain type reference such as `a <a>code point</a> in the range ...`
        return None
    if sym.kind in ("set", "set-family", "predicate"):
        fn = reg.ref_for_lean(sym)
        # If this predicate expects `Char` / `CharLike` and we're compiling a `UInt8` set, convert via `Char.ofNat b.toNat`.
        exp = explicit_params(sym.params)
        arg_ty = exp[0].type if exp else "Char"
        _, sym_cl = extract_text_typeclasses(sym.params)
        sym_is_char = arg_ty == "Char" or arg_ty in sym_cl
        if is_byte and sym_is_char:
            return f"{fn} (Char.ofNat {{v}}.toNat)"
        if not is_byte and arg_ty == "UInt8":
            nat_e = "CharLike.toNat {v}" if is_char_like else "{v}.toNat"
            return f"({nat_e} ≤ 0xFF && {fn} (UInt8.ofNat ({nat_e})))"
        return f"{fn} {{v}}"
    raise CompileError(
        f"Reference [{tok.val}] resolved to non-predicate symbol '{sym.lean_name}' (kind={sym.kind})",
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
        cand = f"{cur} || {item}"
        if len(cur_prefix) + len(cand) <= max_line:
            cur = cand
        else:
            lines.append(cur)
            cur = f"|| {item}"
            cur_prefix = cont_indent
    lines.append(cur)
    return f"\n{cont_indent}".join(lines)


def compile_set_expr(
    toks: list[Tok],
    var_name: str,
    is_byte: bool,
    reg: SymbolRegistry,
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
    for tok in toks:
        if tok.kind == "text":
            pieces = re.split(r"\s*(?:,|;|\band\b|\bor\b)\s*", tok.val.strip())
            for si, piece in enumerate(pieces):
                if si > 0 and cur:
                    clauses.append(cur)
                    cur = []
                p = piece.strip().rstrip(".")
                if p:
                    cur.append(Tok("text", p))
        else:
            cur.append(tok)
    if cur:
        clauses.append(cur)

    disjuncts: list[str] = []
    in_excluding = False

    def atom_val(t: Tok) -> int:
        return int(t.meta["int"])

    for cl in clauses:
        lits = [t for t in cl if t.kind in ("cp", "byte")]
        refs = [t for t in cl if t.kind == "ref"]
        txt = " ".join(t.val.lower() for t in cl if t.kind == "text").strip(" .")

        if txt in ("", "inclusive") and not lits and not refs:
            continue

        # Handle `excluding <ref | lit | range>` (or continuation after `excluding X and Y`)
        if ("excluding" in txt or in_excluding) and (refs or lits):
            excl_idx = next(
                (i for i, t in enumerate(cl) if t.kind == "text" and "excluding" in t.val.lower()),
                -1,
            )
            # Only treat the whole clause as an exclusion if `excluding` is at the start or we are continuing `in_excluding`
            pre_excl_items = [t for t in cl[:excl_idx] if t.kind in ("cp", "byte", "ref")] if excl_idx >= 0 else []
            if not pre_excl_items:
                in_excluding = True
                excls: list[str] = []
                for r in refs:
                    tpl = _resolve_set_pred_ref(r, reg, is_byte, line, source, is_char_like=is_char_like)
                    if tpl is None:
                        raise CompileError(
                            f"Cannot exclude non-predicate reference [{r.val}] in {tok_str(cl)}",
                            source=source,
                            line=line,
                        )
                    excls.append(f"!({tpl.format(v=var_name)})")
                if len(lits) == 2 and ("to" in txt or "range" in txt):
                    lo, hi = atom_val(lits[0]), atom_val(lits[1])
                    if is_byte:
                        excls.append(f"!(0x{lo:02X} ≤ {var_name} && {var_name} ≤ 0x{hi:02X})")
                    else:
                        excls.append(f"!(0x{lo:04X} ≤ {to_nat} && {to_nat} ≤ 0x{hi:04X})")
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
                    raise CompileError(f"Excluding clause with no base clause: {tok_str(cl)}", source=source, line=line)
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
        if "excluding" in txt and lits and refs:
            excl_idx = next(
                (i for i, t in enumerate(cl) if t.kind == "text" and "excluding" in t.val.lower()),
                len(cl),
            )
            active_refs = [t for t in cl[:excl_idx] if t.kind == "ref"]
            for r in cl[excl_idx:]:
                if r.kind == "ref":
                    tpl = _resolve_set_pred_ref(r, reg, is_byte, line, source, is_char_like=is_char_like)
                    if tpl is not None:
                        inline_excls.append(f"!({tpl.format(v=var_name)})")

        # Filter out pure domain-type refs (e.g. `a <a>code point</a> in the range ...`)
        pred_refs: list[str] = []
        for r in active_refs:
            tpl = _resolve_set_pred_ref(r, reg, is_byte, line, source, is_char_like=is_char_like)
            if tpl is not None:
                pred_refs.append(tpl.format(v=var_name))

        if "greater than" in txt and len(lits) == 1:
            v = atom_val(lits[0])
            base = f"{var_name} > 0x{v:02X}" if is_byte else f"{to_nat} > 0x{v:04X}"
            if inline_excls:
                base = "(" + base + " && " + " && ".join(inline_excls) + ")"
            disjuncts.append(base)
        elif "less than" in txt and len(lits) == 1:
            v = atom_val(lits[0])
            base = f"{var_name} < 0x{v:02X}" if is_byte else f"{to_nat} < 0x{v:04X}"
            if inline_excls:
                base = "(" + base + " && " + " && ".join(inline_excls) + ")"
            disjuncts.append(base)
        elif len(lits) == 2 and ("to" in txt or "range" in txt):
            lo, hi = atom_val(lits[0]), atom_val(lits[1])
            if is_byte:
                base = f"(0x{lo:02X} ≤ {var_name} && {var_name} ≤ 0x{hi:02X})"
            else:
                base = f"(0x{lo:04X} ≤ {to_nat} && {to_nat} ≤ 0x{hi:04X})"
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
            neg = bool(re.search(r"\bnot\b", txt))
            expr = f"!({pred_refs[0]})" if neg else pred_refs[0]
            if inline_excls:
                expr = "(" + expr + " && " + " && ".join(inline_excls) + ")"
            disjuncts.append(expr)
        else:
            raise CompileError(f"Unrecognized set clause: {tok_str(cl)}", source=source, line=line)

    if not disjuncts:
        raise CompileError(f"Empty set expression from {tok_str(toks)}", source=source, line=line)
    return _format_disjunction(disjuncts) if wrap else " || ".join(disjuncts)


def compile_set(
    p_el: Element,
    dfn_el: Element,
    sym: Symbol,
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
    *,
    scope_elem_type: str | None = None,
    scope_params: str | None = None,
) -> list[str]:
    """Compile a `lean-kind=set` predicate definition."""
    line = el_line(dfn_el) or el_line(p_el)
    toks = tokenize_inline(p_el, ignored_classes)
    rhs = _split_after_copula(toks, line, source)

    params_str = el_attr(dfn_el, "data-lean-params") or el_attr(p_el, "data-lean-params") or scope_params
    elem_ty = el_attr(dfn_el, "data-lean-type") or el_attr(p_el, "data-lean-type") or scope_elem_type

    params: list[ParamSpec]
    is_char_like = False
    if params_str:
        params = parse_lean_params(params_str)
        _, cl_set = extract_text_typeclasses(params)
        exp = explicit_params(params)
        if not exp:
            raise CompileError(
                f"Set '{sym.local_name}' `lean-params` must include an explicit element parameter: {params_str!r}",
                source=source,
                line=line,
            )
        var_name = exp[0].name
        elem_ty = exp[0].type or "Char"
        is_char_like = elem_ty in cl_set
        is_byte = elem_ty == "UInt8"
    elif elem_ty in ("CharLike", "Bikeshed2Lean.CharLike"):
        params = [
            ParamSpec(name="CharType", type="Type", implicit=True, raw_binder="{CharType : Type}"),
            ParamSpec(name="", type="CharLike CharType", instance=True, raw_binder="[CharLike CharType]"),
            ParamSpec(name="char", type="CharType"),
        ]
        var_name = "char"
        is_char_like = True
        is_byte = False
    else:
        if not elem_ty:
            # Infer `UInt8` iff the RHS contains byte literals (`0xHH`) or links to a `UInt8` type.
            has_bytes = any(t.kind == "byte" for t in rhs)
            has_byte_type = False
            for t in rhs:
                if t.kind == "ref":
                    rsym = reg.resolve_tok(t, line, required=False)
                    if rsym and rsym.kind == "type" and rsym.lean_name == "UInt8":
                        has_byte_type = True
                        break
            elem_ty = "UInt8" if (has_bytes or has_byte_type) else "Char"
        is_byte = elem_ty == "UInt8"
        var_name = "byte" if is_byte else "char"
        params = [ParamSpec(name=var_name, type=elem_ty)]

    expr = compile_set_expr(rhs, var_name, is_byte, reg, line, source, is_char_like=is_char_like, wrap=True)
    # Record contiguous single-range bounds if this set is a single `[lo, hi]` range (used for range-to-range char maps).
    rhs_lits = [int(t.meta["int"]) for t in rhs if t.kind in ("cp", "byte")]
    rhs_refs = [
        t
        for t in rhs
        if t.kind == "ref" and ((rs := reg.resolve_tok(t, line, required=False)) is None or rs.kind != "type")
    ]
    if len(rhs_lits) == 2 and not rhs_refs and "to" in " ".join(t.val.lower() for t in rhs if t.kind == "text"):
        sym.unit_meta = {"range": [rhs_lits[0], rhs_lits[1]]}
    sym.params = params
    sym.return_type = "Bool"
    sym.type = format_fn_type(params, "Bool")
    binders = format_params_sig(params)
    return [
        f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
        f"def {sym.local_name} {binders} : Bool :=",
        f"  {expr}",
    ]


def emit_refinement_struct(
    sym: Symbol,
    source: str,
    line: int,
    *,
    reg: SymbolRegistry | None = None,
) -> list[str]:
    """Emit a proof-carrying refinement structure and standard instances for a `lean-refined-type` predicate/set."""
    assert sym.refined_type is not None
    rname = sym.refined_type
    base_ty = sym.refined_base
    if not base_ty:
        sl_map, _ = extract_text_typeclasses(sym.params)
        exp = explicit_params(sym.params)
        if exp and exp[-1].type in sl_map:
            base_ty = "String"
        elif exp and exp[-1].type:
            base_ty = exp[-1].type
        else:
            base_ty = "String"
        sym.refined_base = base_ty
    pred = sym.local_name
    out = [
        "",
        f"/-- Refinement type compiled from `{source}`:L{line} (`#{sym.id}`). -/",
        f"structure {rname} where",
        f"  val : {base_ty}",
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
    if is_value_identity_base_type(base_ty, reg):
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
            f"instance : Coe {rname} {base_ty} := ⟨{rname}.val⟩",
            "",
            f"def {rname}.of? (value : {base_ty}) : Option {rname} :=",
            f"  if valid : {pred} value = true then some ⟨value, valid⟩ else none",
        ]
    )
    if base_ty == "String":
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
    for sym, ctor in members:
        lines.append(f"  | .{ctor} => {sym.local_name}")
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
    for c in ctors:
        lines.append(f"  | {c.ctor}")
    lines.append(f"  deriving {deriving}")
    if "DecidableEq" in deriving or "BEq" in deriving:
        lines.append("")
        lines.append(f"instance : Bikeshed2Lean.ValueIdentity {enum_name} where")
    if spec_name_fn:
        lines.append("")
        lines.append(f"def {enum_name}.{spec_name_fn} : {enum_name} → String")
        for c in ctors:
            lines.append(f"  | .{c.ctor} => {lean_str(c.text)}")
    return lines


def _format_table_val(raw_text: str, val_type: str, line: int, source: str) -> str:
    txt = clean_ws(raw_text).strip()
    is_opt = val_type.startswith("Option ")
    inner_ty = val_type[len("Option ") :].strip() if is_opt else val_type
    if txt.lower() == "null":
        if not is_opt:
            raise CompileError(
                f"Table cell 'null' incompatible with non-Option type '{val_type}'",
                source=source,
                line=line,
            )
        return "none"
    if inner_ty == "String":
        val = lean_str(txt.strip('"'))
    elif inner_ty in ("Nat", "Int") or uint_bound(inner_ty) is not None:
        if not re.match(r"^-?(?:0x[0-9a-fA-F]+|\d+)$", txt):
            raise CompileError(
                f"Expected numeric table value for type '{inner_ty}', got {txt!r}",
                source=source,
                line=line,
            )
        val = txt
    elif inner_ty == "Bool":
        low = txt.lower()
        if low not in ("true", "false"):
            raise CompileError(f"Expected Bool table value, got {txt!r}", source=source, line=line)
        val = low
    else:
        val = txt
    return f"some {val}" if is_opt else val


@dataclass
class LookupTableMeta:
    """Inferred structural and type metadata for a `lean-kind=lookup-table` `<table>`."""

    key_col: int
    val_col: int
    key_sym: Symbol | None
    val_sym: Symbol | None
    key_type: str
    val_type: str
    default_val: str | None


def _split_tok_sentences(toks: list[Tok]) -> list[list[Tok]]:
    """Split an inline token stream into sentences at `.` boundaries."""
    sents: list[list[Tok]] = []
    cur: list[Tok] = []
    for t in toks:
        if t.kind == "text" and re.search(r"\.(?:\s|$)", t.val):
            parts = re.split(r"\.(?:\s+|$)", t.val)
            for idx, part in enumerate(parts):
                if part.strip():
                    cur.append(Tok("text", part.strip()))
                if idx < len(parts) - 1:
                    if cur:
                        sents.append(cur)
                        cur = []
        else:
            cur.append(t)
    if cur:
        sents.append(cur)
    return sents


def _infer_type_from_toks(
    toks: list[Tok],
    skip_ids: set[str],
    reg: SymbolRegistry,
    line: int,
) -> tuple[str | None, bool]:
    """Infer `(base_lean_type, mentions_null)` from a defining prose clause."""
    txt = " ".join(t.val.lower() for t in toks if t.kind == "text")
    mentions_null = bool(re.search(r"\bnull\b", txt))
    for t in toks:
        if t.kind == "ref":
            rsym = reg.resolve_tok(t, line, required=False)
            if rsym is None or rsym.id in skip_ids:
                continue
            if rsym.value_type:
                return rsym.value_type, mentions_null
            if rsym.refined_type:
                return reg.ref_for_lean_refined(rsym), mentions_null
            if rsym.kind in ("type", "struct", "enum", "sum", "set-family"):
                return reg.ref_for_lean(rsym), mentions_null
    if re.search(r"\b16-bit\s+unsigned\s+integer\b", txt):
        return "UInt16", mentions_null
    if re.search(r"\b32-bit\s+unsigned\s+integer\b", txt):
        return "UInt32", mentions_null
    if re.search(r"\b8-bit\s+unsigned\s+integer\b|\bbyte\b", txt):
        return "UInt8", mentions_null
    if re.search(r"\b(?:integer|number)\b", txt):
        return "Nat", mentions_null
    if re.search(r"\bboolean\b", txt):
        return "Bool", mentions_null
    if re.search(r"\bstring\b", txt):
        return "String", mentions_null
    return None, mentions_null


def _infer_cell_type(cells: list[tuple[str, bool]]) -> tuple[str, bool]:
    """Infer `(inner_type, has_null)` from raw `(text, is_quoted)` table cells."""
    has_null = any(txt.strip().lower() == "null" for txt, _ in cells)
    non_null = [(txt.strip(), quoted) for txt, quoted in cells if txt.strip().lower() != "null"]
    if not non_null:
        return "Nat", True
    if any(quoted for _, quoted in non_null):
        return "String", has_null
    if all(re.match(r"^-?(?:0x[0-9a-fA-F]+|\d+)$", txt) for txt, _ in non_null):
        return ("Int" if any(txt.startswith("-") for txt, _ in non_null) else "Nat"), has_null
    if all(txt.lower() in ("true", "false") for txt, _ in non_null):
        return "Bool", has_null
    return "String", has_null


def _slice_dfn_clause(p_el: Element, dfn_id: str, ignored_classes: frozenset[str]) -> list[Tok]:
    """Return tokens after `<dfn id=dfn_id>` up to the next `<dfn>` or sentence boundary."""
    toks = tokenize_inline(p_el, ignored_classes)
    for sent in _split_tok_sentences(toks):
        idx = next((i for i, t in enumerate(sent) if t.kind == "dfn" and t.meta.get("id") == dfn_id), -1)
        if idx >= 0:
            out: list[Tok] = []
            for t in sent[idx + 1 :]:
                if t.kind == "dfn":
                    break
                out.append(t)
            return out
    return []


def _extract_prose_fallback(
    p_els: list[Element],
    reg: SymbolRegistry,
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
        toks = tokenize_inline(p_el, ignored_classes)
        for sent in _split_tok_sentences(toks):
            sent_txt = " ".join(t.val.lower() for t in sent if t.kind == "text")
            if not re.search(r"\b(?:for\s+any\s+other|otherwise)\b", sent_txt):
                continue
            # Scan tokens after `for any other` / `otherwise`, then after `is`
            found_kw = False
            after_kw: list[Tok] = []
            for t in sent:
                if not found_kw and t.kind == "text":
                    m = re.search(r"\b(?:for\s+any\s+other|otherwise)\b", t.val, flags=re.I)
                    if m:
                        rem = t.val[m.end() :].strip()
                        if rem:
                            after_kw.append(Tok("text", rem))
                        found_kw = True
                        continue
                elif found_kw:
                    after_kw.append(t)
            found_is = False
            after_is: list[Tok] = []
            for t in after_kw:
                if not found_is and t.kind == "text":
                    m_is = re.search(r"\bis\b", t.val, flags=re.I)
                    if m_is:
                        rem = t.val[m_is.end() :].strip()
                        if rem:
                            after_is.append(Tok("text", rem))
                        found_is = True
                        continue
                elif found_is:
                    after_is.append(t)
            if not after_is:
                continue
            tail_txt = " ".join(t.val.lower() for t in after_is if t.kind == "text").strip(" .")
            if re.search(r"\bnull\b", tail_txt):
                return True, None, None
            for t in after_is:
                if t.kind == "code":
                    return False, t.val, None
                if t.kind == "ref":
                    rs = reg.resolve_tok(t, line, required=False)
                    if rs is not None and rs.kind in ("const", "enum"):
                        return False, None, reg.ref_for_lean(rs)
            m_lit = re.search(r"\b(true|false|-?0x[0-9a-fA-F]+|-?\d+)\b", tail_txt)
            if m_lit:
                return False, m_lit.group(1), None
    return False, None, None


def infer_lookup_table_meta(
    table_el: Element,
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
    dfn_p_map: dict[str, Element],
    prev_p: Element | None,
) -> LookupTableMeta:
    """Infer lookup-table columns, key/value symbols, types, and fallback from `<th><a>`, prose, and cells."""
    line = el_line(table_el)
    header_syms: list[tuple[int, Symbol]] = []
    for tr in find_all(table_el, "tr", ignored_classes):
        ths = direct_children(tr, "th", ignored_classes)
        if not ths:
            continue
        for c_idx, th in enumerate(ths):
            for a_el in find_all(th, "a", ignored_classes):
                rs = reg.resolve_href(a_el.get("href") or "")
                if rs is not None and rs.spec == reg.current_spec:
                    header_syms.append((c_idx, rs))
                    break
        break

    key_col = 0
    val_col = 1
    key_sym: Symbol | None = None
    val_sym: Symbol | None = None
    if len(header_syms) >= 2:
        key_col, key_sym = header_syms[0]
        val_col, val_sym = header_syms[1]
    elif len(header_syms) == 1:
        c0, s0 = header_syms[0]
        if c0 == 0:
            key_col, key_sym = 0, s0
            val_col, val_sym = 1, None
        else:
            key_col, key_sym = 0, None
            val_col, val_sym = c0, s0

    # Collect raw cells `(text, is_quoted)` for cell-level type fallback
    key_cells: list[tuple[str, bool]] = []
    val_cells: list[tuple[str, bool]] = []
    for tr in find_all(table_el, "tr", ignored_classes):
        tds = direct_children(tr, "td", ignored_classes)
        if not tds or max(key_col, val_col) >= len(tds):
            continue
        k_raw = clean_ws(el_text(tds[key_col], ignored_classes))
        v_raw = clean_ws(el_text(tds[val_col], ignored_classes))
        k_quoted = ('"' in k_raw) or bool(find_all(tds[key_col], "code", ignored_classes))
        v_quoted = ('"' in v_raw) or bool(find_all(tds[val_col], "code", ignored_classes))
        key_cells.append((k_raw.strip('"'), k_quoted))
        val_cells.append((v_raw.strip('"'), v_quoted))

    skip_ids: set[str] = set()
    if key_sym is not None:
        skip_ids.add(key_sym.id)
    if val_sym is not None:
        skip_ids.add(val_sym.id)

    # Infer key type from key_sym's defining clause, falling back to key cells
    key_type: str | None = None
    if key_sym is not None and key_sym.id in dfn_p_map:
        k_clause = _slice_dfn_clause(dfn_p_map[key_sym.id], key_sym.id, ignored_classes)
        key_type, _ = _infer_type_from_toks(k_clause, skip_ids, reg, line)
    if key_type is None:
        key_type, _ = _infer_cell_type(key_cells)

    # Infer value type from val_sym's defining clause, cells, and prose fallback
    val_base: str | None = None
    val_mentions_null = False
    if val_sym is not None and val_sym.id in dfn_p_map:
        v_clause = _slice_dfn_clause(dfn_p_map[val_sym.id], val_sym.id, ignored_classes)
        val_base, val_mentions_null = _infer_type_from_toks(v_clause, skip_ids, reg, line)

    cell_val_base, cell_val_null = _infer_cell_type(val_cells)
    if val_base is None:
        val_base = cell_val_base

    prose_ps: list[Element] = []
    if val_sym is not None and val_sym.id in dfn_p_map:
        prose_ps.append(dfn_p_map[val_sym.id])
    if prev_p is not None:
        prose_ps.append(prev_p)
    prose_null, fallback_raw, fallback_lean = _extract_prose_fallback(prose_ps, reg, ignored_classes, line)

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
        key_sym=key_sym,
        val_sym=val_sym,
        key_type=key_type,
        val_type=val_type,
        default_val=default_val,
    )


def compile_lookup_table(
    table_el: Element,
    meta: LookupTableMeta,
    ignored_classes: frozenset[str],
    source: str,
    reg: SymbolRegistry | None = None,
) -> list[str]:
    """Compile a `lean-kind=lookup-table` `<table>` into key membership predicate and/or lookup function."""
    line = el_line(table_el)
    key_col = meta.key_col
    val_col = meta.val_col
    key_sym = meta.key_sym
    val_sym = meta.val_sym
    key_type = meta.key_type
    val_type = meta.val_type
    key_ref = reg.find_refined_type(key_type) if reg is not None else None
    key_match_expr = "key.val" if key_ref is not None else "key"
    key_fmt_type = (key_ref.refined_base or "String") if key_ref is not None else key_type

    rows: list[tuple[str, str, int]] = []
    for tr in find_all(table_el, "tr", ignored_classes):
        tds = direct_children(tr, "td", ignored_classes)
        if not tds or max(key_col, val_col) >= len(tds):
            continue
        k_txt = clean_ws(el_text(tds[key_col], ignored_classes)).strip('"')
        v_txt = clean_ws(el_text(tds[val_col], ignored_classes))
        rows.append((k_txt, v_txt, el_line(tr) or line))

    if not rows:
        raise CompileError("Lookup table contains no data rows.", source=source, line=line)

    out: list[str] = []
    if val_sym is not None:
        val_sym.params = [ParamSpec(name="key", type=key_type)]
        val_sym.return_type = val_type
        val_sym.type = f"{key_type} → {val_type}"
        out.append(f"/-- Compiled from `{source}`:L{line} (`#{val_sym.id}`). -/")
        out.append(f"def {val_sym.local_name} (key : {key_type}) : {val_type} :=")
        out.append(f"  match {key_match_expr} with")
        for k_txt, v_txt, rline in rows:
            k_lit = _format_table_val(k_txt, key_fmt_type, rline, source)
            v_lit = _format_table_val(v_txt, val_type, rline, source)
            out.append(f"  | {k_lit} => {v_lit}")
        if val_type.startswith("Option "):
            out.append("  | _ => none")
        else:
            if meta.default_val is None:
                raise CompileError(
                    f"Non-Option lookup table '{val_sym.local_name}' requires a prose fallback sentence "
                    "(e.g. 'for any other ... is <value>') or an Option value type.",
                    source=source,
                    line=line,
                )
            out.append(f"  | _ => {meta.default_val}")
        out.append("")

    if key_sym is not None:
        key_sym.params = [ParamSpec(name="key", type=key_type)]
        key_sym.return_type = "Bool"
        key_sym.type = f"{key_type} → Bool"
        out.append(f"/-- Compiled from `{source}`:L{line} (`#{key_sym.id}`). -/")
        out.append(f"def {key_sym.local_name} (key : {key_type}) : Bool :=")
        checks = [
            f"{key_match_expr} == {_format_table_val(k_txt, key_fmt_type, rline, source)}"
            for k_txt, _, rline in rows
        ]
        out.append("  " + _format_disjunction(checks))
        out.append("")

    return out


def infer_field_spec(
    p_el: Element,
    dfn_el: Element,
    struct_name: str,
    reg: SymbolRegistry,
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

    toks = tokenize_inline(p_el, ignored_classes)
    explicit_ty = el_attr(dfn_el, "data-lean-type") or el_attr(p_el, "data-lean-type")

    # Split into defining sentence and optional `It is initially ...` sentence
    dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn"), None)
    after = toks[dfn_idx + 1 :] if dfn_idx is not None else toks
    sent1: list[Tok] = []
    sent2: list[Tok] = []
    in_sent2 = False
    for t in after:
        if not in_sent2 and t.kind == "text":
            m = re.search(r"\.\s*", t.val)
            if m:
                pre = t.val[: m.start()].strip()
                post = t.val[m.end() :].strip()
                if pre:
                    sent1.append(Tok("text", pre))
                if post:
                    sent2.append(Tok("text", post))
                in_sent2 = True
                continue
        if in_sent2:
            sent2.append(t)
        else:
            sent1.append(t)

    if explicit_ty:
        field_ty = explicit_ty
    else:
        s1_txt = " ".join(t.val.lower() for t in sent1 if t.kind == "text")
        is_opt = bool(re.search(r"\bnull\s+or\b|\bor\s+null\b", s1_txt))
        is_list = False
        base_ty: str | None = None
        for t in sent1:
            if t.kind == "ref":
                rsym = reg.resolve_tok(t, line, required=False)
                if rsym is None:
                    continue
                if rsym.value_type:
                    base_ty = rsym.value_type
                    break
                if rsym.refined_type:
                    base_ty = reg.ref_for_lean_refined(rsym)
                    break
                if rsym.kind in ("type", "struct", "enum", "sum", "set-family"):
                    if rsym.lean_name == "List":
                        is_list = True
                        continue
                    base_ty = reg.ref_for_lean(rsym)
                    break
        if base_ty is None:
            if re.search(r"\b(?:a\s+)?number\b", s1_txt):
                base_ty = "Nat"
            elif re.search(r"\b(?:a\s+)?byte\b", s1_txt):
                base_ty = "UInt8"
            elif re.search(r"\b(?:a\s+)?boolean\b", s1_txt):
                base_ty = "Bool"
            elif re.search(r"\b(?:a\s+)?(?:code\s+point|scalar\s+value)\b", s1_txt):
                base_ty = "Char"
            elif re.search(r"\b(?:a\s+)?string\b", s1_txt):
                base_ty = "String"
        if base_ty is None:
            raise CompileError(
                f"Cannot infer Lean type for struct field '{struct_name}.{raw_field}'; add `lean-type=\"...\"`.",
                source=source,
                line=line,
            )
        if is_list:
            base_ty = f"List {base_ty}"
        field_ty = f"Option {base_ty}" if is_opt else base_ty

    ref_sym = reg.find_refined_type(field_ty)
    sum_sym = reg.find_sum_type(field_ty)
    default_expr: str | None = None
    # Search second sentence (`It is initially ...`) or `, initially ...` in the defining sentence
    init_toks = sent2 if any(t.kind == "text" and "initially" in t.val.lower() for t in sent2) else sent1
    s2_txt = " ".join(t.val.lower() for t in init_toks if t.kind == "text").strip(" .")
    s2_codes = [t for t in init_toks if t.kind == "code"]
    s2_bytes = [t for t in init_toks if t.kind == "byte"]
    if "initially" in s2_txt:
        after_init = s2_txt.split("initially", 1)[1].strip(" ,.")
        if "empty string" in after_init:
            if ref_sym is not None and (ref_sym.refined_base or "String") == "String":
                default_expr = f"{field_ty}.empty" if ref_sym.spec != reg.current_spec else '⟨"", rfl⟩'
            else:
                default_expr = '""'
        elif "null" in after_init:
            default_expr = "none"
        elif "false" in after_init:
            default_expr = "false"
        elif "true" in after_init:
            default_expr = "true"
        elif "« »" in after_init or "empty list" in after_init or after_init == "empty":
            if sum_sym is not None and sum_sym.ctors:
                list_c = next((c for c in sum_sym.ctors if c.is_list), None)
                default_expr = f".{list_c.ctor} []" if list_c is not None else "[]"
            else:
                default_expr = '""' if field_ty == "String" else "[]"
        elif s2_codes:
            lit = lean_str(s2_codes[0].val)
            default_expr = f"⟨{lit}, rfl⟩" if (ref_sym is not None and (ref_sym.refined_base or "String") == "String") else lit
        elif s2_bytes and not after_init:
            default_expr = s2_bytes[0].val
        else:
            m_num = re.search(r"^(0x[0-9a-f]+|-?\d+)\b", after_init, flags=re.I)
            if m_num:
                default_expr = m_num.group(1)
            elif s2_bytes:
                default_expr = s2_bytes[0].val

    return FieldSpec(
        spec_id=(dfn_el.get("id") or "").strip(),
        name=raw_field,
        lean_name=f"{struct_name}.{raw_field}",
        type=field_ty,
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
    for f in fields:
        if f.default is not None:
            lines.append(f"  {f.name} : {f.type} := {f.default}")
        else:
            lines.append(f"  {f.name} : {f.type}")
    lines.append(f"  deriving {deriving}")
    return lines


def _split_sum_alternatives(toks: list[Tok]) -> list[list[Tok]]:
    """Split prose sum-type alternatives (`either <V1> or <V2>`, `<V1>, <V2>, or <V3>`) outside parentheses."""
    # Stop at the first sentence-ending period outside parentheses.
    sent: list[Tok] = []
    paren_depth = 0
    for t in toks:
        if t.kind == "text":
            cut_idx = -1
            for i, ch in enumerate(t.val):
                if ch == "(":
                    paren_depth += 1
                elif ch == ")":
                    paren_depth = max(0, paren_depth - 1)
                elif ch == "." and paren_depth == 0:
                    cut_idx = i
                    break
            if cut_idx >= 0:
                head = t.val[:cut_idx].strip()
                if head:
                    sent.append(Tok("text", head))
                break
        sent.append(t)

    # Strip leading `is [either]`.
    started: list[Tok] = []
    seen_copula = False
    for t in sent:
        if not seen_copula and t.kind == "text":
            m = re.search(r"\bis(?:\s+either)?\b", t.val, flags=re.I)
            if m:
                seen_copula = True
                after = t.val[m.end() :].strip()
                if after:
                    started.append(Tok("text", after))
                continue
        if seen_copula:
            started.append(t)
    if not started:
        started = sent

    alts: list[list[Tok]] = []
    cur: list[Tok] = []
    depth = 0
    for t in started:
        if t.kind != "text":
            cur.append(t)
            continue
        # Scan text token tracking parentheses and splitting on top-level `, or `, ` or ` (excluding `zero/one or more`), or `, `.
        s = t.val
        buf: list[str] = []
        i = 0
        n = len(s)
        while i < n:
            ch = s[i]
            if ch == "(":
                depth += 1
                buf.append(ch)
                i += 1
                continue
            if ch == ")":
                depth = max(0, depth - 1)
                buf.append(ch)
                i += 1
                continue
            if depth == 0:
                m_sep = re.match(r"^(?:,\s+or\b|\s+or\b|,\s+)", s[i:], flags=re.I)
                if m_sep:
                    sep_txt = m_sep.group(0)
                    # Do NOT split inside `zero or more` / `one or more`
                    prev_chunk = "".join(buf).rstrip().lower()
                    after_sep = s[i + len(sep_txt) :].lstrip().lower()
                    if re.search(r"\bor\b", sep_txt, flags=re.I) and (
                        prev_chunk.endswith("zero") or prev_chunk.endswith("one") or after_sep.startswith("more")
                    ):
                        buf.append(sep_txt)
                        i += len(sep_txt)
                        continue
                    left = "".join(buf).strip()
                    if left:
                        cur.append(Tok("text", left))
                    if cur:
                        alts.append(cur)
                        cur = []
                    buf = []
                    i += len(sep_txt)
                    continue
            buf.append(ch)
            i += 1
        rem = "".join(buf).strip()
        if rem:
            cur.append(Tok("text", rem))
    if cur:
        alts.append(cur)
    return alts


def _resolve_sum_payload_type(
    toks: list[Tok],
    reg: SymbolRegistry,
    line: int,
    source: str,
) -> tuple[str | None, bool]:
    """Resolve payload type `(type_str_or_None, is_list)` from a sum-type alternative token slice."""
    txt_low = " ".join(t.val.lower() for t in toks if t.kind in ("text", "ref"))
    is_list = False
    base_ty: str | None = None
    for t in toks:
        if t.kind != "ref":
            continue
        rsym = reg.resolve_tok(t, line, required=False)
        if rsym is None:
            if (t.lt or t.val).lower().strip() == "list":
                is_list = True
            continue
        if rsym.lean_name == "List" or (t.lt or t.val).lower().strip() == "list":
            is_list = True
            continue
        if rsym.refined_type:
            base_ty = reg.ref_for_lean_refined(rsym)
            break
        if rsym.value_type:
            base_ty = rsym.value_type
            break
        if rsym.kind in ("type", "struct", "enum", "sum", "set-family"):
            base_ty = reg.ref_for_lean(rsym)
            break
    if not is_list and re.search(r"\blist\s+of\b", txt_low):
        is_list = True
    if base_ty is None:
        if re.search(r"\bstrings?\b", txt_low):
            base_ty = "String"
        elif re.search(r"\bbytes?\b", txt_low):
            base_ty = "UInt8"
        elif re.search(r"\b(?:integers?|numbers?)\b", txt_low):
            base_ty = "Nat"
    if base_ty is None:
        return None, is_list
    return (f"List {base_ty}" if is_list else base_ty), is_list


def parse_sum_ctors(
    p_el: Element,
    dfn_el: Element,
    sym: Symbol,
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[CtorSpec]:
    """Parse prose sum-type alternatives (`A <dfn lean-kind=sum>S</dfn> is either ...`) into `CtorSpec`s."""
    line = el_line(dfn_el) or el_line(p_el)
    toks = tokenize_inline(p_el, ignored_classes)
    dfn_id = (dfn_el.get("id") or "").strip()
    dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn" and t.meta.get("id", "") == dfn_id), 0)
    sum_primary = sym.link_texts[0] if sym.link_texts else sym.local_name
    alts = _split_sum_alternatives(toks[dfn_idx + 1 :])
    if len(alts) < 2:
        raise CompileError(
            f"Sum type '{sym.local_name}' must define at least two alternatives: {tok_str(toks)}",
            source=source,
            line=line,
        )
    ctors: list[CtorSpec] = []
    seen_ctors: set[str] = set()
    for alt in alts:
        alt_dfn = next((t for t in alt if t.kind == "dfn"), None)
        if alt_dfn is not None:
            v_id = alt_dfn.meta.get("id", "").strip()
            v_sym = reg.local_symbols.get(v_id) if v_id else None
            ctor_nm = (
                alt_dfn.meta.get("data-lean-ctor")
                or (v_sym.ctor if v_sym is not None and v_sym.ctor else None)
                or bs_lean.deriveSumCtorName(alt_dfn.val, sum_primary)
            )
            after_dfn_idx = alt.index(alt_dfn) + 1
            pay_ty, is_list = _resolve_sum_payload_type(alt[after_dfn_idx:], reg, line, source)
            ctors.append(
                CtorSpec(
                    spec_id=v_id,
                    text=alt_dfn.val,
                    ctor=ctor_nm,
                    payload_type=pay_ty,
                    is_list=is_list,
                )
            )
            seen_ctors.add(ctor_nm)
            if v_sym is not None:
                v_sym.kind = "sum"
                v_sym.member_of = sym.local_name
                v_sym.ctor = ctor_nm
                v_sym.type = sym.local_name
                v_sym.return_type = sym.local_name
                v_sym.unit_meta = {"payload_type": pay_ty, "is_list": is_list}
        else:
            pay_ty, is_list = _resolve_sum_payload_type(alt, reg, line, source)
            if pay_ty is None:
                raise CompileError(
                    f"Cannot resolve payload type for sum-type alternative in '{sym.local_name}': {tok_str(alt)}",
                    source=source,
                    line=line,
                )
            if is_list:
                ctor_nm = "list"
                alt_txt = "list"
            else:
                ctor_nm = bs_lean.deriveLeanName(pay_ty.split(".")[-1], "const")
                alt_txt = pay_ty
            if ctor_nm in seen_ctors:
                ctor_nm = f"{ctor_nm}{len(ctors) + 1}"
            seen_ctors.add(ctor_nm)
            ctors.append(
                CtorSpec(
                    spec_id="",
                    text=alt_txt,
                    ctor=ctor_nm,
                    payload_type=pay_ty,
                    is_list=is_list,
                )
            )
    sym.ctors = ctors
    sym.type = "Type"
    return ctors


def compile_sum(
    p_el: Element,
    dfn_el: Element,
    sym: Symbol,
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Emit `inductive <SumName>`, `Inhabited`, per-variant `is<Ctor>` discriminators, and 2-variant complement simp lemma."""
    line = el_line(dfn_el) or el_line(p_el)
    ctors = sym.ctors or parse_sum_ctors(p_el, dfn_el, sym, reg, ignored_classes, source)
    explicit_der = el_attr(dfn_el, "data-lean-deriving") or el_attr(p_el, "data-lean-deriving")
    der = explicit_der or "DecidableEq, Repr"
    has_der_inh = "Inhabited" in der

    lines = [
        f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
        f"inductive {sym.local_name} where",
    ]
    for c in ctors:
        if c.payload_type:
            lines.append(f"  | {c.ctor} (val : {c.payload_type})")
        else:
            lines.append(f"  | {c.ctor}")
    lines.append(f"  deriving {der}")

    if not has_der_inh:
        list_c = next((c for c in ctors if c.is_list), None)
        unit_c = next((c for c in ctors if c.payload_type is None), None)
        if list_c is not None:
            def_val = f".{list_c.ctor} []"
        elif unit_c is not None:
            def_val = f".{unit_c.ctor}"
        else:
            def_val = f".{ctors[0].ctor} default"
        lines.append("")
        lines.append(f"instance : Inhabited {sym.local_name} := ⟨{def_val}⟩")

    for c in ctors:
        cap = c.ctor[0].upper() + c.ctor[1:]
        lines.append("")
        lines.append(f"def {sym.local_name}.is{cap} : {sym.local_name} → Bool")
        pat = f".{c.ctor} _" if c.payload_type else f".{c.ctor}"
        lines.append(f"  | {pat} => true")
        lines.append("  | _ => false")
        for c2 in ctors:
            want = "true" if c2.ctor == c.ctor else "false"
            if c2.payload_type:
                lines.append(
                    f"@[simp] theorem {sym.local_name}.is{cap}_{c2.ctor} (value : {c2.payload_type}) : "
                    f"{sym.local_name}.is{cap} (.{c2.ctor} value) = {want} := rfl"
                )
            else:
                lines.append(
                    f"@[simp] theorem {sym.local_name}.is{cap}_{c2.ctor} : "
                    f"{sym.local_name}.is{cap} .{c2.ctor} = {want} := rfl"
                )

    if len(ctors) == 2:
        c0, c1 = ctors[0], ctors[1]
        cap0 = c0.ctor[0].upper() + c0.ctor[1:]
        cap1 = c1.ctor[0].upper() + c1.ctor[1:]
        lines.append("")
        lines.append(
            f"@[simp] theorem {sym.local_name}.is{cap1}_eq_not_is{cap0} (value : {sym.local_name}) :"
        )
        lines.append(f"    {sym.local_name}.is{cap1} value = !({sym.local_name}.is{cap0} value) := by")
        lines.append("  cases value <;> rfl")
    return lines


def _strip_inv_gloss_and_split_sentences(raw_toks: list[Tok]) -> list[list[Tok]]:
    """Split an `.invariant` token stream into sentences and strip `, i.e., ...` explanatory glosses."""
    sentences: list[list[Tok]] = []
    cur: list[Tok] = []
    for t in raw_toks:
        if t.kind != "text":
            cur.append(t)
            continue
        # Split on sentence-ending periods (ignoring `i.e.` / `e.g.`)
        txt = t.val
        pos = 0
        for m in re.finditer(r"(?<!i\.e)(?<!e\.g)\.(?:\s+|$)", txt, flags=re.I):
            seg = txt[pos : m.start()].strip()
            if seg:
                cur.append(Tok("text", seg))
            if cur:
                sentences.append(cur)
                cur = []
            pos = m.end()
        tail = txt[pos:]
        if tail.strip():
            cur.append(Tok("text", tail))
    if cur:
        sentences.append(cur)

    cleaned: list[list[Tok]] = []
    for sent in sentences:
        out: list[Tok] = []
        for t in sent:
            if t.kind == "text":
                m_ie = re.search(r"[,;]\s*i\.e\.,?.*$", t.val, flags=re.I)
                if m_ie:
                    pre = t.val[: m_ie.start()].strip()
                    if pre:
                        out.append(Tok("text", pre))
                    break
            out.append(t)
        if out and out[-1].kind == "text":
            tl = re.sub(r"\.\s*$", "", out[-1].val).strip()
            out = out[:-1] + ([Tok("text", tl)] if tl else [])
        if out:
            cleaned.append(out)
    return cleaned


def _inv_str_val_expr(expr: str, ty: str, reg: SymbolRegistry) -> str | None:
    """Return a `String`-typed projection for `expr : ty` (unwrapping wrapper and refined types)."""
    if reg.find_wrapper_type(ty) is not None:
        return f"{expr}.val.val"
    if reg.find_refined_type(ty) is not None:
        return f"{expr}.val"
    if ty == "String":
        return expr
    return None


def _inv_chars_expr(expr: str, ty: str, reg: SymbolRegistry) -> str | None:
    """Return a `List Char`-typed projection for `expr : ty`."""
    if ty == "List Char":
        return expr
    sv = _inv_str_val_expr(expr, ty, reg)
    if sv is not None:
        return f"{sv}.toList"
    return None


def _inv_type_ref_name(sym: Symbol, reg: SymbolRegistry) -> str:
    """Render a local type symbol name inside the current namespace."""
    if sym.manual is None:
        return sym.local_name
    if reg.namespace and sym.manual == f"{reg.namespace}.{sym.local_name}":
        return sym.local_name
    return reg.ref_for_lean(sym)


def _is_unary_endomorphism(sym: Symbol) -> bool:
    """Return True if `sym` is a unary transformation `S -> S` (e.g. a string normalizer)."""
    if sym.kind != "algorithm":
        return False
    exp_ps = explicit_params(sym.params)
    if len(exp_ps) != 1:
        return False
    if sym.elem_fn:
        return True
    p_ty = exp_ps[0].type
    return bool(p_ty and sym.return_type == p_ty)


def _record_invariant_deps(
    inv_name: str,
    clauses_with_text: list[str],
    reg: SymbolRegistry,
) -> None:
    """Record full and per-clause local predicate dependencies for `inv_name`."""
    trackable = [
        lsym.local_name
        for lsym in reg.local_symbols.values()
        if lsym.kind in ("set", "predicate", "alias", "lookup-table") and lsym.local_name != inv_name
    ]
    all_deps: list[str] = []
    clause_entries: list[tuple[str, list[str]]] = []
    for cl in clauses_with_text:
        c_deps: list[str] = []
        for lnm in trackable:
            if re.search(rf"\b{re.escape(lnm)}\b", cl):
                if lnm not in c_deps:
                    c_deps.append(lnm)
                if lnm not in all_deps:
                    all_deps.append(lnm)
        clause_entries.append((cl, c_deps))
    if all_deps:
        reg.record_pred_deps(inv_name, all_deps)
    if clause_entries:
        reg.inv_clause_deps[inv_name] = clause_entries


def find_invariant_subject(
    inv_el: Element,
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
) -> Symbol | None:
    """Identify the local `struct` or `sum` (including manual sum) `Symbol` referenced as the subject of a `.invariant` block."""
    toks = tokenize_inline(inv_el, ignored_classes)
    line = el_line(inv_el)
    for t in toks:
        if t.kind != "ref":
            continue
        rsym = reg.resolve_tok(t, line, required=False)
        if rsym is None:
            continue
        if rsym.spec == reg.current_spec and rsym.kind == "struct" and rsym.field_name is None:
            return rsym
        if rsym.spec == reg.current_spec and rsym.kind in ("sum", "type") and rsym.ctors:
            return rsym
        par = reg.find_sum_parent_for_variant(rsym)
        if par is not None and par[0].spec == reg.current_spec:
            return par[0]
    return None


find_invariant_subject_struct = find_invariant_subject


def _compile_inv_rhs_pred_or_transform(
    lhs_e: str,
    lhs_ty: str,
    rhs_toks: list[Tok],
    neg: bool,
    reg: SymbolRegistry,
    line: int,
) -> str | None:
    """Compile `[a(n)] [<transform-ref>] <grammar-or-pred-ref>` (or standalone `<transform-ref>` / `<grammar-ref>` / `<pred-ref>`)."""
    rhs_refs = [t for t in rhs_toks if t.kind == "ref"]
    if not rhs_refs or any(t.kind in ("var", "code", "cp", "byte") for t in rhs_toks):
        return None
    # Verify non-ref text contains only articles/connectors (no unparsed qualifiers)
    for t in rhs_toks:
        if t.kind == "text":
            if not re.match(r"^(?:a|an|the|string|that|is|and|\s)*$", t.val.strip(), flags=re.I):
                return None

    transforms: list[Symbol] = []
    grammars: list[Symbol] = []
    preds: list[Symbol] = []
    for r in rhs_refs:
        rs = reg.resolve_tok(r, line, required=False)
        if rs is None:
            return None
        if rs.kind == "grammar":
            grammars.append(rs)
        elif rs.kind in ("predicate", "alias", "set"):
            preds.append(rs)
        elif _is_unary_endomorphism(rs):
            transforms.append(rs)
        else:
            return None

    parts: list[str] = []
    sv = _inv_str_val_expr(lhs_e, lhs_ty, reg)
    for gs in grammars:
        gfn = reg.ref_for_lean(gs)
        arg = sv if sv is not None else lhs_e
        parts.append(f"¬ {gfn} {arg}" if neg else f"{gfn} {arg}")
    for ps in preds:
        pfn = reg.ref_for_lean(ps)
        exp_ps = explicit_params(ps.params)
        p_ty = exp_ps[-1].type if exp_ps else ""
        if p_ty == "String" and sv is not None:
            arg = sv
        else:
            arg = lhs_e
        parts.append(f"{pfn} {arg} = {'false' if neg else 'true'}")
    for ts in transforms:
        tfn = reg.ref_for_lean(ts)
        arg = sv if sv is not None else lhs_e
        op = "≠" if (neg and not grammars and not preds) else "="
        # Emit `f x = x` (not `x = f x`) so `simp_all` never loops rewriting `x ↦ f x ↦ f (f x) ...`!
        parts.append(f"{tfn} {arg} {op} {arg}")
    if not parts:
        return None
    return " ∧ ".join(parts)


def _split_sum_variant_clauses(toks: list[Tok]) -> list[list[Tok]]:
    """Split conjoined predicate clauses on a sum-type variant (`... and does not ...` / `..., and has ...`)."""
    starter_re = re.compile(r"^(?:does\s+not|do\s+not|never|contains?|only\s+contains|consists?|has|is|'s)\b", flags=re.I)
    clauses: list[list[Tok]] = []
    cur: list[Tok] = []
    for idx, t in enumerate(toks):
        if t.kind == "text":
            m = re.search(r"(?:,\s*and\s+|,\s+|\s+and\s+)", t.val, flags=re.I)
            if m:
                pre = t.val[: m.start()].strip()
                post = t.val[m.end() :].strip()
                next_txt = post or (
                    toks[idx + 1].val.strip() if idx + 1 < len(toks) and toks[idx + 1].kind == "text" else ""
                )
                if starter_re.match(next_txt):
                    if pre:
                        cur.append(Tok("text", pre))
                    if cur:
                        clauses.append(cur)
                        cur = []
                    if post:
                        cur.append(Tok("text", post))
                    continue
        cur.append(t)
    if cur:
        clauses.append(cur)
    return clauses


def compile_sum_invariant(
    inv_els: list[Element],
    sum_sym: Symbol,
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Compile one or more normative `.invariant` blocks for a sum type into `def <Sum>.Invariant : <Sum> → Prop`."""
    first_line = el_line(inv_els[0])
    ctors = sum_sym.ctors or []
    ctor_clauses: dict[str, list[str]] = {}
    all_clause_strs: list[str] = []

    for inv_el in inv_els:
        line = el_line(inv_el)
        raw_toks = tokenize_inline(inv_el, ignored_classes)
        for sent in _strip_inv_gloss_and_split_sentences(raw_toks):
            # Locate the variant `<ref>` belonging to `sum_sym`
            var_idx: int | None = None
            matched_ctor: CtorSpec | None = None
            for idx, t in enumerate(sent):
                if t.kind != "ref":
                    continue
                rs = reg.resolve_tok(t, line, required=False)
                if rs is None:
                    continue
                par = reg.find_sum_parent_for_variant(rs)
                if par is not None and par[0].id == sum_sym.id:
                    var_idx = idx
                    matched_ctor = par[1]
                    break
            if var_idx is None or matched_ctor is None:
                raise CompileError(
                    f"Sum invariant block does not reference a variant of '{sum_sym.local_name}': {tok_str(sent)}",
                    source=source,
                    line=line,
                )

            payload_ty = matched_ctor.payload_type or ""
            var_nm = "payload"
            after_var = sent[var_idx + 1 :]
            for cl_toks in _split_sum_variant_clauses(after_var):
                cl_prop = _compile_sum_variant_clause(cl_toks, var_nm, payload_ty, reg, line, source, sum_sym.local_name)
                ctor_clauses.setdefault(matched_ctor.ctor, []).append(cl_prop)
                all_clause_strs.append(cl_prop)

    inv_name = f"{sum_sym.local_name}.Invariant"
    sum_sym.invariant_fn = inv_name
    sum_ty = _inv_type_ref_name(sum_sym, reg)
    _record_invariant_deps(inv_name, all_clause_strs, reg)

    out = [
        f"/-- Well-formedness invariant for `{sum_sym.local_name}`, compiled from `{source}`:L{first_line}. -/",
        f"def {inv_name} : {sum_ty} → Prop",
    ]
    if ctors:
        for c in ctors:
            cls = ctor_clauses.get(c.ctor)
            if cls:
                pat = f".{c.ctor} payload" if c.payload_type else f".{c.ctor}"
                out.append(f"  | {pat} => {' ∧ '.join(cls)}")
            else:
                pat = f".{c.ctor} _" if c.payload_type else f".{c.ctor}"
                out.append(f"  | {pat} => True")
    else:
        for cnm, cls in ctor_clauses.items():
            out.append(f"  | .{cnm} payload => {' ∧ '.join(cls)}")
        out.append("  | _ => True")
    return out


def _compile_sum_variant_clause(
    cl_toks: list[Tok],
    var_nm: str,
    payload_ty: str,
    reg: SymbolRegistry,
    line: int,
    source: str,
    sum_name: str,
) -> str:
    """Compile one invariant clause about a sum variant payload `payload : payload_ty`."""
    cl_txt = " ".join(t.val.lower() for t in cl_toks if t.kind == "text").strip()
    cl_refs = [t for t in cl_toks if t.kind == "ref"]

    # 1. Negative element membership: `does not contain [any|a|an] <pred-ref>` / `never contains ...` / `contains no <pred-ref>`
    if re.search(r"\b(?:does\s+not\s+contain|do\s+not\s+contain|never\s+contains?|contains?\s+no)\b", cl_txt):
        pred_syms = [
            rs
            for r in cl_refs
            if (rs := reg.resolve_tok(r, line, required=False)) is not None and rs.kind in ("set", "predicate", "alias")
        ]
        if len(pred_syms) == 1:
            pfn = reg.ref_for_lean(pred_syms[0])
            chars_e = _inv_chars_expr(var_nm, payload_ty, reg)
            if chars_e is not None:
                return f"∀ char ∈ {chars_e}, {pfn} char = false"
            if payload_ty.startswith("List "):
                return f"∀ item ∈ {var_nm}, {pfn} item = false"

    # 2. Positive universal element membership: `contains only <pred-ref>` / `only contains <pred-ref>` / `consists [only] of <pred-ref>`
    if re.search(r"\b(?:contains?\s+only|only\s+contains?|consists?\s+(?:only\s+)?of)\b", cl_txt):
        pred_syms = [
            rs
            for r in cl_refs
            if (rs := reg.resolve_tok(r, line, required=False)) is not None and rs.kind in ("set", "predicate", "alias")
        ]
        if len(pred_syms) == 1:
            pfn = reg.ref_for_lean(pred_syms[0])
            chars_e = _inv_chars_expr(var_nm, payload_ty, reg)
            if chars_e is not None:
                return f"∀ char ∈ {chars_e}, {pfn} char = true"
            if payload_ty.startswith("List "):
                return f"∀ item ∈ {var_nm}, {pfn} item = true"

    # 3. Exact length / element count: `has <N> <noun/ref>` / `'s size is <N>` / `has length <N>`
    m_len = re.search(r"\b(?:has\s+(?:a\s+)?(?:(?:size|length)\s+(?:of\s+)?)?|'s\s+(?:size|length)\s+is\s+)(\d+)\b", cl_txt)
    if m_len:
        n_val = int(m_len.group(1))
        if payload_ty.startswith("List "):
            return f"{var_nm}.length = {n_val}"
        chars_e = _inv_chars_expr(var_nm, payload_ty, reg)
        if chars_e is not None:
            return f"{chars_e}.length = {n_val}"

    # 4. Non-empty / empty check
    if re.match(r"^is\s+(?:non-empty|not\s+(?:the\s+)?empty(?:\s+string)?)$", cl_txt) and not cl_refs:
        if payload_ty.startswith("List "):
            return f"{var_nm} ≠ []"
        sv = _inv_str_val_expr(var_nm, payload_ty, reg)
        if sv is not None:
            return f'{sv} ≠ ""'

    # 5. Copula predicate / grammar / transform check (`is [not] [a(n)] [<transform>] <grammar/pred>`)
    for i, t in enumerate(cl_toks):
        if t.kind == "text":
            m_v = re.search(r"\b(?:is\s+not|is\s+never|is\s+always|is)\b", t.val, flags=re.I)
            if m_v:
                v_str = m_v.group(0).lower()
                neg = ("not" in v_str) or ("never" in v_str)
                tail_txt = t.val[m_v.end() :].strip()
                rhs_toks = ([Tok("text", tail_txt)] if tail_txt else []) + cl_toks[i + 1 :]
                pt = _compile_inv_rhs_pred_or_transform(var_nm, payload_ty, rhs_toks, neg, reg, line)
                if pt is not None:
                    return pt
                break

    raise CompileError(
        f"Unrecognized sum-variant invariant clause for '{sum_name}': {tok_str(cl_toks)}",
        source=source,
        line=line,
    )


_INV_CLAUSE_STARTER_RE = re.compile(
    r"^(?:its|it|is|are|does|do|has|have|never|always|satisfies|satisfy)\b",
    flags=re.I,
)


def _starts_inv_clause(toks: list[Tok], struct_sym: Symbol, reg: SymbolRegistry, line: int) -> bool:
    """Return True if `toks` begins a standalone/conjoined invariant clause (not an Oxford-comma list item)."""
    if not toks:
        return False
    first = toks[0]
    if first.kind == "text":
        t = first.val.lstrip()
        if _INV_CLAUSE_STARTER_RE.match(t):
            return True
        if re.match(r"^(?:a|an|the)$", t.strip(), flags=re.I) and len(toks) >= 2 and toks[1].kind == "ref":
            rs = reg.resolve_tok(toks[1], line, required=False)
            if rs is not None and rs.id == struct_sym.id:
                return True
    elif first.kind == "ref":
        rs = reg.resolve_tok(first, line, required=False)
        if rs is not None and rs.kind in ("predicate", "alias"):
            return True
    return False


def _split_inv_conjuncts(toks: list[Tok], struct_sym: Symbol, reg: SymbolRegistry, line: int) -> list[list[Tok]]:
    """Split a compound invariant predicate list into individual clauses while preserving Oxford lists and compound subjects."""
    # Pass 1: split on commas (with optional trailing `and`) only when the right side starts a new clause.
    comma_parts: list[list[Tok]] = []
    cur: list[Tok] = []
    for idx, t in enumerate(toks):
        if t.kind != "text" or "," not in t.val:
            cur.append(t)
            continue
        # Iterate through commas inside this text token
        rem = t.val
        while "," in rem:
            c_pos = rem.find(",")
            before = rem[:c_pos].strip()
            after = rem[c_pos + 1 :].lstrip()
            after_no_and = re.sub(r"^and\s+", "", after, flags=re.I)
            probe: list[Tok] = ([Tok("text", after_no_and)] if after_no_and else []) + toks[idx + 1 :]
            if _starts_inv_clause(probe, struct_sym, reg, line):
                if before:
                    cur.append(Tok("text", before))
                if cur:
                    comma_parts.append(cur)
                    cur = []
                rem = after_no_and
            else:
                # Keep this comma inside the current clause (e.g. Oxford list `a X, a Y, or a Z`)
                cur.append(Tok("text", rem[: c_pos + 1]))
                rem = rem[c_pos + 1 :]
        if rem.strip():
            cur.append(Tok("text", rem))
    if cur:
        comma_parts.append(cur)

    # Pass 2: split any remaining un-comma'd ` and ` that introduces a new clause starter
    out: list[list[Tok]] = []
    for part in comma_parts:
        sub_cur: list[Tok] = []
        for idx, t in enumerate(part):
            if t.kind != "text":
                sub_cur.append(t)
                continue
            rem = t.val
            while True:
                m_and = re.search(r"\band\b", rem, flags=re.I)
                if not m_and:
                    break
                before = rem[: m_and.start()].strip()
                after = rem[m_and.end() :].lstrip()
                probe = ([Tok("text", after)] if after else []) + part[idx + 1 :]
                if _starts_inv_clause(probe, struct_sym, reg, line):
                    if before:
                        sub_cur.append(Tok("text", before))
                    if sub_cur:
                        out.append(sub_cur)
                        sub_cur = []
                    rem = after
                else:
                    sub_cur.append(Tok("text", rem[: m_and.end()]))
                    rem = rem[m_and.end() :]
            if rem.strip():
                sub_cur.append(Tok("text", rem))
        if sub_cur:
            out.append(sub_cur)
    return out


def _negate_inv_prop(prop: str) -> str:
    """Negate a compiled invariant `Prop` cleanly (`= true` <-> `= false`, `=` <-> `≠`, or `¬ (...)`)."""
    p = prop.strip()
    if p.endswith(" = true"):
        return p[: -len(" = true")] + " = false"
    if p.endswith(" = false"):
        return p[: -len(" = false")] + " = true"
    return f"¬ ({p})"


def _match_sum_variants(
    toks: list[Tok],
    sum_sym: Symbol,
    reg: SymbolRegistry,
    line: int,
) -> list[CtorSpec] | None:
    """Match one or more `or`-separated variant refs (or `list`) for `sum_sym`; return None if `toks` contains other content."""
    ctors = sum_sym.ctors or []
    if not ctors:
        return None
    if any(t.kind in ("var", "code", "cp", "byte") for t in toks):
        return None
    for t in toks:
        if t.kind == "text":
            if not re.match(r"^(?:a|an|the|or|either|list|,|\s)*$", t.val.strip(), flags=re.I):
                return None

    matched: list[CtorSpec] = []
    for t in toks:
        if t.kind == "ref":
            rs = reg.resolve_tok(t, line, required=False)
            c_hit: CtorSpec | None = None
            if rs is not None:
                par = reg.find_sum_parent_for_variant(rs)
                if par is not None and par[0].id == sum_sym.id:
                    c_hit = par[1]
                elif rs.member_of == sum_sym.local_name and rs.ctor:
                    c_hit = next((c for c in ctors if c.ctor == rs.ctor), None)
            if c_hit is None and ((t.lt or t.val).lower().strip() == "list" or (rs is not None and rs.lean_name == "List")):
                c_hit = next((c for c in ctors if c.is_list), None)
            if c_hit is None:
                return None
            if c_hit not in matched:
                matched.append(c_hit)
        elif t.kind == "text" and re.search(r"\blist\b", t.val, flags=re.I):
            list_c = next((c for c in ctors if c.is_list), None)
            if list_c is not None and list_c not in matched:
                matched.append(list_c)
    return matched if matched else None


def _emit_sum_variant_prop(
    lhs_e: str,
    is_opt: bool,
    sum_sym: Symbol,
    matched: list[CtorSpec],
    neg: bool,
) -> str:
    """Emit a Lean `Prop` testing whether `lhs_e` (of type `sum_sym` or `Option sum_sym`) is / is not in `matched`."""
    parts: list[str] = []
    is_manual = sum_sym.manual is not None
    for c in matched:
        if not is_manual:
            cap = c.ctor[0].upper() + c.ctor[1:]
            want = "false" if neg else "true"
            if is_opt:
                parts.append(f"(∀ value, {lhs_e} = some value → {sum_sym.local_name}.is{cap} value = {want})")
            else:
                parts.append(f"{sum_sym.local_name}.is{cap} {lhs_e} = {want}")
        else:
            if neg:
                if c.payload_type is None:
                    parts.append(f"{lhs_e} ≠ some .{c.ctor}" if is_opt else f"{lhs_e} ≠ .{c.ctor}")
                else:
                    parts.append(
                        f"(∀ value, {lhs_e} ≠ some (.{c.ctor} value))" if is_opt else f"(∀ value, {lhs_e} ≠ .{c.ctor} value)"
                    )
            else:
                if c.payload_type is None:
                    parts.append(f"{lhs_e} = some .{c.ctor}" if is_opt else f"{lhs_e} = .{c.ctor}")
                else:
                    parts.append(
                        f"(∃ value, {lhs_e} = some (.{c.ctor} value))" if is_opt else f"(∃ value, {lhs_e} = .{c.ctor} value)"
                    )
    joiner = " ∧ " if neg else " ∨ "
    return joiner.join(parts)


def _extract_leading_fields(
    toks: list[Tok],
    struct_sym: Symbol,
    field_by_name: dict[str, FieldSpec],
    reg: SymbolRegistry,
    line: int,
) -> tuple[list[tuple[str, str]], list[Tok]] | None:
    """Extract leading `its <f1> [and <f2>...]` or `(?:a|an|the) <Struct>'s <f1> [and <f2>...]` subjects."""
    if not toks:
        return None
    idx = 0
    # Form A: `its <field-ref> ...`
    if toks[0].kind == "text" and re.match(r"^its$", toks[0].val.strip(), flags=re.I):
        idx = 1
    # Form B: `[a|an|the] <Struct>'s <field-ref> ...`
    else:
        s_pos = 0
        if toks[0].kind == "text" and re.match(r"^(?:a|an|the)$", toks[0].val.strip(), flags=re.I):
            s_pos = 1
        if (
            s_pos + 1 < len(toks)
            and toks[s_pos].kind == "ref"
            and toks[s_pos + 1].kind == "text"
            and toks[s_pos + 1].val.lstrip().startswith("'s")
        ):
            rs = reg.resolve_tok(toks[s_pos], line, required=False)
            if rs is not None and rs.id == struct_sym.id:
                rem_s = toks[s_pos + 1].val.lstrip()[2:].strip()
                if rem_s:
                    return None
                idx = s_pos + 2
            else:
                return None
        else:
            return None

    subjects: list[tuple[str, str]] = []
    while idx < len(toks):
        if toks[idx].kind != "ref":
            break
        fsym = reg.resolve_tok(toks[idx], line, required=False)
        if fsym is None or not fsym.field_name or fsym.member_of != struct_sym.local_name:
            break
        fspec = field_by_name.get(fsym.field_name)
        fty = fspec.type if fspec is not None else (fsym.type or "")
        subjects.append((f"record.{fsym.field_name}", fty))
        idx += 1
        # Check for compound subject connector (`and`, `, and`, `,`, `and its`) followed by another field ref
        if (
            idx + 1 < len(toks)
            and toks[idx].kind == "text"
            and re.match(r"^(?:,?\s*and(?:\s+its)?|,)$", toks[idx].val.strip(), flags=re.I)
            and toks[idx + 1].kind == "ref"
        ):
            nxt_sym = reg.resolve_tok(toks[idx + 1], line, required=False)
            if nxt_sym is not None and nxt_sym.field_name and nxt_sym.member_of == struct_sym.local_name:
                idx += 1
                continue
        break
    if not subjects:
        return None
    return subjects, toks[idx:]


def _compile_struct_inv_clause(
    clause_toks: list[Tok],
    default_subjects: list[tuple[str, str]],
    struct_sym: Symbol,
    field_by_name: dict[str, FieldSpec],
    reg: SymbolRegistry,
    ec: Any,
    env: dict[str, str],
    line: int,
    source: str,
) -> tuple[list[str], list[tuple[str, str]]]:
    """Compile one atomic struct invariant clause, returning `(props, resolved_subjects)`."""
    toks = list(clause_toks)
    if not toks:
        return [], default_subjects

    # Check explicit `is not the case that <subclause>` / `it is not the case that <subclause>`
    if toks[0].kind == "text":
        m_nc = re.match(r"^(?:it\s+)?is\s+not\s+the\s+case\s+that\b", toks[0].val.strip(), flags=re.I)
        if m_nc:
            rem_nc = toks[0].val.strip()[m_nc.end() :].strip()
            sub_toks = ([Tok("text", rem_nc)] if rem_nc else []) + toks[1:]
            sub_props, sub_subjs = _compile_struct_inv_clause(
                sub_toks, [("record", struct_sym.local_name)], struct_sym, field_by_name, reg, ec, env, line, source
            )
            return [_negate_inv_prop(" ∧ ".join(sub_props))], sub_subjs

    # 1. Check explicit leading subject override (`its <field>`, `the <Struct>'s <field>`, `the <Struct>`, `it`)
    subjects = list(default_subjects)
    saw_it = False
    fld_ext = _extract_leading_fields(toks, struct_sym, field_by_name, reg, line)
    if fld_ext is not None:
        subjects, rest = fld_ext
    else:
        s_pos = 0
        if toks[0].kind == "text" and re.match(r"^(?:a|an|the)$", toks[0].val.strip(), flags=re.I):
            s_pos = 1
        if s_pos < len(toks) and toks[s_pos].kind == "ref":
            rs0 = reg.resolve_tok(toks[s_pos], line, required=False)
            if rs0 is not None and rs0.id == struct_sym.id:
                subjects = [("record", struct_sym.local_name)]
                rest = toks[s_pos + 1 :]
            else:
                rest = toks
        elif toks[0].kind == "text" and re.match(r"^it\b", toks[0].val.strip(), flags=re.I):
            saw_it = True
            rem_it = re.sub(r"^it\b", "", toks[0].val.strip(), count=1, flags=re.I).strip()
            rest = ([Tok("text", rem_it)] if rem_it else []) + toks[1:]
        else:
            rest = toks

    if not rest:
        raise CompileError(
            f"Empty predicate in invariant clause for '{struct_sym.local_name}': {tok_str(clause_toks)}",
            source=source,
            line=line,
        )

    rest_txt = " ".join(t.val.lower() for t in rest if t.kind == "text").strip()
    rest_refs = [t for t in rest if t.kind == "ref"]

    # 2. Form V1: `satisfies [the] <Type-ref>['s] invariant(s)`
    if re.search(r"\bsatisfies\b", rest_txt) and re.search(r"\binvariants?\b", rest_txt) and len(rest_refs) == 1:
        tsym = reg.resolve_tok(rest_refs[0], line, required=False)
        if tsym is not None and tsym.invariant_fn:
            # Resolve `it` to the subject whose type (or Option inner type) matches `tsym`
            eff_subjects = subjects
            if saw_it:
                matching = [
                    (e, ty)
                    for e, ty in subjects
                    if (ty[7:].strip() if ty.startswith("Option ") else ty).split(".")[-1] == tsym.local_name
                ]
                if matching:
                    eff_subjects = matching
            out_props: list[str] = []
            for lhs_e, lhs_ty in eff_subjects:
                if lhs_ty.startswith("Option "):
                    out_props.append(f"Option.elim {lhs_e} True {tsym.invariant_fn}")
                else:
                    out_props.append(f"{tsym.invariant_fn} {lhs_e}")
            return out_props, eff_subjects

    # 3. Form V2: `[does not | never] (satisfy|satisfies|have|has) [a|an] <pred-ref>` OR bare verb-phrase `<pred-ref>`
    if len(rest_refs) == 1 and not any(t.kind in ("var", "code", "cp", "byte") for t in rest):
        if re.match(
            r"^(?:(?:does\s+not\s+|do\s+not\s+|never\s+|always\s+)?(?:satisfy|satisfies|have|has)(?:\s+an?)?|\s*)$",
            rest_txt,
        ):
            psym = reg.resolve_tok(rest_refs[0], line, required=False)
            if psym is not None and psym.kind in ("predicate", "alias", "set"):
                neg = bool(re.search(r"\b(?:not|never)\b", rest_txt))
                pfn = reg.ref_for_lean(psym)
                exp_ps = explicit_params(psym.params)
                p_ty = exp_ps[-1].type if exp_ps else ""
                if p_ty.split(".")[-1] == struct_sym.local_name:
                    return [f"{pfn} record = {'false' if neg else 'true'}"], [("record", struct_sym.local_name)]
                out_props = []
                for lhs_e, lhs_ty in subjects:
                    sv = _inv_str_val_expr(lhs_e, lhs_ty, reg)
                    arg = sv if (p_ty == "String" and sv is not None) else lhs_e
                    out_props.append(f"{pfn} {arg} = {'false' if neg else 'true'}")
                return out_props, subjects

    # 4. Copula `is` / `are` forms
    neg = False
    rhs_toks: list[Tok] = []
    found_verb = False
    for i, t in enumerate(rest):
        if t.kind == "text":
            m_v = re.search(
                r"\b(?:(?:is|are)\s+always\s+not|(?:is|are)\s+never|(?:is|are)\s+always|never\s+has|always\s+has|(?:is|are)\s+not|is|are)\b",
                t.val,
                flags=re.I,
            )
            if m_v:
                v_str = m_v.group(0).lower()
                neg = ("not" in v_str) or ("never" in v_str)
                tail_txt = t.val[m_v.end() :].strip()
                rhs_toks = ([Tok("text", tail_txt)] if tail_txt else []) + rest[i + 1 :]
                found_verb = True
                break
    if not found_verb:
        raise CompileError(
            f"Unrecognized invariant predicate phrasing for '{struct_sym.local_name}': {tok_str(clause_toks)}",
            source=source,
            line=line,
        )

    out_props = []
    for lhs_e, lhs_ty in subjects:
        concl = _compile_struct_inv_copula_rhs(
            lhs_e, lhs_ty, rhs_toks, neg, struct_sym, field_by_name, reg, ec, env, line, source
        )
        out_props.append(concl)
    return out_props, subjects


def _compile_struct_inv_copula_rhs(
    lhs_e: str,
    lhs_ty: str,
    rhs_toks: list[Tok],
    neg: bool,
    struct_sym: Symbol,
    field_by_name: dict[str, FieldSpec],
    reg: SymbolRegistry,
    ec: Any,
    env: dict[str, str],
    line: int,
    source: str,
) -> str:
    """Compile the RHS of `<lhs> is/are [not] <rhs_toks>` for a single struct/field subject."""
    rhs_refs = [t for t in rhs_toks if t.kind == "ref"]
    rhs_txt = " ".join(t.val.lower() for t in rhs_toks if t.kind == "text").strip()

    # 4a. `only when <cond>` / `only if <cond>` (e.g. `is an empty value only when the record's kind is "local"`)
    ow_split: tuple[list[Tok], list[Tok]] | None = None
    for idx, t in enumerate(rhs_toks):
        if t.kind == "text":
            m_ow = re.search(r"\bonly\s+(?:when|if)\b", t.val, flags=re.I)
            if m_ow:
                pre = t.val[: m_ow.start()].strip()
                post = t.val[m_ow.end() :].strip()
                lhs_part = rhs_toks[:idx] + ([Tok("text", pre)] if pre else [])
                cond_part = ([Tok("text", post)] if post else []) + rhs_toks[idx + 1 :]
                ow_split = (lhs_part, cond_part)
                break
    if ow_split is not None and not neg:
        var_part, cond_part = ow_split
        is_opt = lhs_ty.startswith("Option ")
        inner_ty = lhs_ty[7:].strip() if is_opt else lhs_ty
        sum_sym = reg.find_sum_type(inner_ty)
        if sum_sym is not None:
            matched_v = _match_sum_variants(var_part, sum_sym, reg, line)
            if matched_v is not None and len(matched_v) == 1:
                c = matched_v[0]
                cond_props, _ = _compile_struct_inv_clause(
                    cond_part, [("record", struct_sym.local_name)], struct_sym, field_by_name, reg, ec, env, line, source
                )
                cond_s = " ∧ ".join(cond_props)
                if sum_sym.manual is None:
                    cap = c.ctor[0].upper() + c.ctor[1:]
                    if is_opt:
                        return f"(∀ value, {lhs_e} = some value → {sum_sym.local_name}.is{cap} value = true → {cond_s})"
                    return f"({sum_sym.local_name}.is{cap} {lhs_e} = true → {cond_s})"
                if c.payload_type is None:
                    ant = f"{lhs_e} = some .{c.ctor}" if is_opt else f"{lhs_e} = .{c.ctor}"
                    return f"({ant} → {cond_s})"
                ant = f"{lhs_e} = some (.{c.ctor} value)" if is_opt else f"{lhs_e} = .{c.ctor} value"
                return f"(∀ value, {ant} → {cond_s})"

    # 4b. `null` / `non-null`
    if not rhs_refs and not any(t.kind in ("var", "code", "cp", "byte") for t in rhs_toks):
        if rhs_txt == "null":
            return f"{lhs_e}.isSome = true" if neg else f"{lhs_e} = none"
        if rhs_txt == "non-null":
            return f"{lhs_e} = none" if neg else f"{lhs_e}.isSome = true"
        if rhs_txt in ("the empty string", "empty string"):
            val_e = _inv_str_val_expr(lhs_e, lhs_ty, reg) or lhs_e
            return f'{val_e} ≠ ""' if neg else f'{val_e} = ""'

    # 4c. String literal: `"<code>lit</code>"`
    codes = [t for t in rhs_toks if t.kind == "code"]
    if len(codes) == 1 and not rhs_refs and re.match(r'^[""\u201c\u201d\s]*$', rhs_txt):
        val_e = _inv_str_val_expr(lhs_e, lhs_ty, reg) or lhs_e
        lit = lean_str(codes[0].val)
        return f"{val_e} ≠ {lit}" if neg else f"{val_e} = {lit}"

    # 4d. Function/table equality: `[the] <fn-ref> (?:for|of) <arg-toks>`
    for idx, t in enumerate(rhs_toks):
        if t.kind == "text":
            m_fo = re.search(r"\b(?:for|of)\b", t.val, flags=re.I)
            if m_fo:
                pre_t = t.val[: m_fo.start()].strip()
                post_t = t.val[m_fo.end() :].strip()
                fn_part = rhs_toks[:idx] + ([Tok("text", pre_t)] if pre_t else [])
                arg_part = ([Tok("text", post_t)] if post_t else []) + rhs_toks[idx + 1 :]
                fn_refs = [r for r in fn_part if r.kind == "ref"]
                fn_txt = " ".join(x.val.lower() for x in fn_part if x.kind == "text").strip()
                if len(fn_refs) == 1 and re.match(r"^(?:the|a|an)?$", fn_txt):
                    fsym = reg.resolve_tok(fn_refs[0], line, required=False)
                    if fsym is not None and fsym.kind in ("lookup-table", "algorithm", "predicate", "alias"):
                        arg_ext = _extract_leading_fields(arg_part, struct_sym, field_by_name, reg, line)
                        arg_e: str | None = None
                        arg_ty = ""
                        if arg_ext is not None and len(arg_ext[0]) == 1 and not arg_ext[1]:
                            arg_e, arg_ty = arg_ext[0][0]
                        elif len(arg_part) == 1 and arg_part[0].kind == "text" and arg_part[0].val.strip().lower() == "it":
                            arg_e, arg_ty = "record", struct_sym.local_name
                        if arg_e is not None:
                            exp_ps = explicit_params(fsym.params)
                            want_arg_ty = exp_ps[-1].type if exp_ps else ""
                            if want_arg_ty == "String":
                                arg_e = _inv_str_val_expr(arg_e, arg_ty, reg) or arg_e
                            call_e = f"{reg.ref_for_lean(fsym)} {arg_e}"
                            ret_ty = fsym.return_type or ""
                            lhs_cmp = lhs_e
                            rhs_cmp = call_e
                            if lhs_ty.startswith("Option ") and ret_ty and not ret_ty.startswith("Option "):
                                rhs_cmp = f"some ({call_e})"
                            elif ret_ty == "String" and _inv_str_val_expr(lhs_e, lhs_ty, reg) is not None:
                                lhs_cmp = _inv_str_val_expr(lhs_e, lhs_ty, reg) or lhs_e
                            return f"{lhs_cmp} ≠ {rhs_cmp}" if neg else f"{lhs_cmp} = {rhs_cmp}"
                break

    # 4e. Sum-variant membership (`Option <Sum>` or `<Sum>`)
    is_opt = lhs_ty.startswith("Option ")
    inner_ty = lhs_ty[7:].strip() if is_opt else lhs_ty
    sum_sym = reg.find_sum_type(inner_ty)
    if sum_sym is not None:
        matched_vs = _match_sum_variants(rhs_toks, sum_sym, reg, line)
        if matched_vs is not None:
            return _emit_sum_variant_prop(lhs_e, is_opt, sum_sym, matched_vs, neg)

    # 4f. `[a(n)] [<transform-ref>] <grammar-or-pred-ref>`
    pt = _compile_inv_rhs_pred_or_transform(lhs_e, lhs_ty, rhs_toks, neg, reg, line)
    if pt is not None:
        return pt

    # 4g. General fallback: synthesize `<record/record.field> is [not] <rhs_toks>` and compile as Bool condition
    synth: list[Tok] = [Tok("var", "record")]
    if lhs_e.startswith("record."):
        fld_nm = lhs_e[len("record.") :]
        fspec = field_by_name.get(fld_nm)
        if fspec is not None and fspec.spec_id:
            synth = [Tok("var", "record"), Tok("text", "'s"), Tok("ref", fld_nm, {"href": f"#{fspec.spec_id}"})]
    synth.append(Tok("text", "is not" if neg else "is"))
    synth.extend(rhs_toks)
    bcond = ec.compile_cond_toks(synth, env, line)
    return f"{bcond} = true"


def compile_struct_invariant(
    inv_els: list[Element],
    struct_sym: Symbol,
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Compile one or more normative `.invariant` blocks for `struct_sym` into `def <Struct>.Invariant (record : <Struct>) : Prop`."""
    from .expr import ExprCompiler

    ec = ExprCompiler(reg, source)
    clauses: list[str] = []
    first_line = el_line(inv_els[0])
    field_by_name = {f.name: f for f in (struct_sym.fields or [])}
    env = {"record": "record", "_ty_record": struct_sym.local_name}

    for inv_el in inv_els:
        line = el_line(inv_el)
        raw_toks = tokenize_inline(inv_el, ignored_classes)
        for toks in _strip_inv_gloss_and_split_sentences(raw_toks):
            # Form 1: Conditional `If <antecedent>, [then] <consequent>`
            if toks[0].kind == "text" and re.match(r"^if\b", toks[0].val.strip(), flags=re.I):
                rem0 = re.sub(r"^if\b", "", toks[0].val.strip(), count=1, flags=re.I).strip()
                body_toks = ([Tok("text", rem0)] if rem0 else []) + toks[1:]
                # Split at the first comma separating antecedent and consequent
                comma_split: tuple[list[Tok], list[Tok]] | None = None
                for idx, t in enumerate(body_toks):
                    if t.kind == "text" and "," in t.val:
                        c_pos = t.val.find(",")
                        pre = t.val[:c_pos].strip()
                        post = re.sub(r"^then\b", "", t.val[c_pos + 1 :].strip(), count=1, flags=re.I).strip()
                        ant_part = body_toks[:idx] + ([Tok("text", pre)] if pre else [])
                        cons_part = ([Tok("text", post)] if post else []) + body_toks[idx + 1 :]
                        comma_split = (ant_part, cons_part)
                        break
                if comma_split is None:
                    raise CompileError(
                        f"Conditional invariant missing comma between antecedent and consequent: {tok_str(toks)}",
                        source=source,
                        line=line,
                    )
                ant_part, cons_part = comma_split
                ant_props, ant_subjs = _compile_struct_inv_clause(
                    ant_part, [("record", struct_sym.local_name)], struct_sym, field_by_name, reg, ec, env, line, source
                )
                cons_parts = _split_inv_conjuncts(cons_part, struct_sym, reg, line)
                # Idiomatic collapse: `If a S's f is non-null, it satisfies the T invariants` -> `Option.elim u.f True T.Invariant`
                if (
                    len(ant_props) == 1
                    and ant_props[0].endswith(".isSome = true")
                    and len(ant_subjs) == 1
                    and ant_subjs[0][1].startswith("Option ")
                    and len(cons_parts) == 1
                ):
                    c_props, _ = _compile_struct_inv_clause(
                        cons_parts[0], ant_subjs, struct_sym, field_by_name, reg, ec, env, line, source
                    )
                    if len(c_props) == 1 and c_props[0].startswith(f"Option.elim {ant_subjs[0][0]} True "):
                        clauses.append(c_props[0])
                        continue
                cons_props: list[str] = []
                cur_subjs = ant_subjs
                for cp in cons_parts:
                    cp_props, cur_subjs = _compile_struct_inv_clause(
                        cp, cur_subjs, struct_sym, field_by_name, reg, ec, env, line, source
                    )
                    cons_props.extend(cp_props)
                hyp_s = " ∧ ".join(ant_props)
                concl_s = " ∧ ".join(cons_props)
                clauses.append(f"({hyp_s} → {concl_s})")
                continue

            # Form 2: Declarative `[A|An|The] [<mod-pred>...] <Struct>['s <field>...] <predicate-list>`
            subj_idx = next(
                (
                    i
                    for i, t in enumerate(toks)
                    if t.kind == "ref"
                    and (rs := reg.resolve_tok(t, line, required=False)) is not None
                    and rs.id == struct_sym.id
                ),
                None,
            )
            if subj_idx is None:
                raise CompileError(
                    f"Invariant block does not reference subject struct '{struct_sym.local_name}': {tok_str(toks)}",
                    source=source,
                    line=line,
                )

            hyp_conds: list[str] = []
            for idx_p, t in enumerate(toks[:subj_idx]):
                if t.kind == "ref":
                    psym = reg.resolve_tok(t, line, required=False)
                    if psym is not None and psym.kind in ("predicate", "alias", "set"):
                        pfn = reg.ref_for_lean(psym)
                        neg_mod = (
                            idx_p > 0
                            and toks[idx_p - 1].kind == "text"
                            and bool(re.search(r"(?:\bnot\s*$|\bnon-\s*$)", toks[idx_p - 1].val, flags=re.I))
                        )
                        hyp_conds.append(f"{pfn} record = {'false' if neg_mod else 'true'}")

            # Extract optional possessive field(s) right after `<Struct>`
            fld_ext = _extract_leading_fields(toks[subj_idx:], struct_sym, field_by_name, reg, line)
            if fld_ext is not None:
                init_subjs, pred_toks = fld_ext
            else:
                init_subjs = [("record", struct_sym.local_name)]
                pred_toks = toks[subj_idx + 1 :]

            pred_parts = _split_inv_conjuncts(pred_toks, struct_sym, reg, line)
            concl_props: list[str] = []
            cur_subjs = init_subjs
            for pp in pred_parts:
                pp_props, cur_subjs = _compile_struct_inv_clause(
                    pp, cur_subjs, struct_sym, field_by_name, reg, ec, env, line, source
                )
                concl_props.extend(pp_props)

            concl_s = " ∧ ".join(concl_props)
            if hyp_conds:
                clauses.append(f"({' ∧ '.join(hyp_conds)} → {concl_s})")
            else:
                clauses.append(concl_s)

    inv_name = f"{struct_sym.local_name}.Invariant"
    struct_sym.invariant_fn = inv_name
    body = " ∧ ".join(clauses)
    _record_invariant_deps(inv_name, clauses, reg)
    return [
        f"/-- Well-formedness invariant for `{struct_sym.local_name}`, compiled from `{source}`:L{first_line}. -/",
        f"def {inv_name} (record : {struct_sym.local_name}) : Prop :=",
        f"  {body}",
    ]


def compile_type_invariant(
    inv_els: list[Element],
    type_sym: Symbol,
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Dispatch `.invariant` compilation for either a `struct` or a `sum` (compiled or manual) type."""
    if type_sym.kind == "struct":
        return compile_struct_invariant(inv_els, type_sym, reg, ignored_classes, source)
    return compile_sum_invariant(inv_els, type_sym, reg, ignored_classes, source)


def compile_unit(
    p_el: Element,
    dfn_el: Element,
    sym: Symbol,
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Compile a `lean-kind=unit` escaped/composite token definition."""
    line = el_line(dfn_el) or el_line(p_el)
    toks = tokenize_inline(p_el, ignored_classes)
    rhs = _split_after_copula(toks, line, source)
    cps = [int(t.meta["int"]) for t in rhs if t.kind == "cp"]
    refs = [t for t in rhs if t.kind == "ref"]
    txt = " ".join(t.val.lower() for t in rhs if t.kind == "text")

    list_helper = el_attr(dfn_el, "data-lean-list-helper") or el_attr(p_el, "data-lean-list-helper")

    # Form 1: Escaped atom (`consisting of U+XXXX followed by two <pred>`)
    if len(cps) == 1 and refs and "followed by" in txt:
        pred_syms = [reg.resolve_tok(r, line, required=True) for r in refs]
        pred_sym = next((s for s in pred_syms if s is not None and s.kind in ("set", "predicate")), None)
        if pred_sym is None:
            raise CompileError(
                f"Expected character-class predicate reference in unit '{sym.local_name}': {tok_str(rhs)}",
                source=source,
                line=line,
            )
        esc_ch = lean_char(cps[0])
        pred_ref = reg.ref_for_lean(pred_sym)
        sym.unit_meta = {
            "form": "escaped",
            "esc_cp": cps[0],
            "esc_pred": pred_sym.lean_name,
            "esc_pred_local": pred_ref,
        }
        helper_name = list_helper or f"{sym.local_name}List"
        sym.list_helper = bs_lean.qualifyLeanName(helper_name, reg.namespace)
        sym.params = [ParamSpec(name="str", type="String")]
        sym.return_type = "Bool"
        sym.type = "String → Bool"
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
            f"def {helper_name} (chars : List Char) : Bool :=",
            f"  Bikeshed2Lean.hasPairMatching {esc_ch} {pred_ref} chars",
            "",
            f"def {sym.local_name} (str : String) : Bool :=",
            f"  {helper_name} str.toList",
        ]

    # Form 2: Union of single-char set and escaped unit (`<set-ref> and <escaped-unit-ref>`)
    if not cps and len(refs) >= 2:
        resolved = [reg.resolve_tok(r, line, required=True) for r in refs]
        set_sym = next((s for s in resolved if s is not None and s.kind == "set"), None)
        esc_sym = next(
            (s for s in resolved if s is not None and s.kind == "unit" and s.unit_meta and s.unit_meta.get("form") == "escaped"),
            None,
        )
        if set_sym is None or esc_sym is None or esc_sym.unit_meta is None:
            raise CompileError(
                f"Composite unit '{sym.local_name}' must reference a `set` and an escaped `unit`: {tok_str(rhs)}",
                source=source,
                line=line,
            )
        esc_cp = int(esc_sym.unit_meta["esc_cp"])
        esc_pred_sym = reg.by_lean_name.get(str(esc_sym.unit_meta["esc_pred"]))
        esc_pred_ref = reg.ref_for_lean(esc_pred_sym) if esc_pred_sym else str(esc_sym.unit_meta["esc_pred"])
        single_ref = reg.ref_for_lean(set_sym)
        sym.unit_meta = {
            "form": "sequence",
            "single_pred": set_sym.lean_name,
            "esc_cp": esc_cp,
            "esc_pred": str(esc_sym.unit_meta["esc_pred"]),
        }
        sym.params = [ParamSpec(name="excluded", type="Char → Bool"), ParamSpec(name="chars", type="List Char")]
        sym.return_type = "Bool"
        sym.type = "(Char → Bool) → List Char → Bool"
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
            f"def {sym.local_name} (excluded : Char → Bool) (chars : List Char) : Bool :=",
            f"  Bikeshed2Lean.matchesEscapedUnits {single_ref} {lean_char(esc_cp)} {esc_pred_ref} excluded chars",
        ]

    raise CompileError(f"Unrecognized unit definition '{sym.local_name}': {tok_str(rhs)}", source=source, line=line)


def _unique_vars(toks: list[Tok]) -> list[str]:
    out: list[str] = []
    for t in toks:
        if t.kind == "var":
            v = sanitize_ident(t.val)
            if v not in out:
                out.append(v)
    return out


def compile_alias(
    p_el: Element,
    dfn_el: Element,
    sym: Symbol,
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Compile a `lean-kind=alias` synonym, converse, or boolean negation wrapper from prose."""
    line = el_line(dfn_el) or el_line(p_el)
    toks = tokenize_inline(p_el, ignored_classes)
    sents = _split_tok_sentences(toks)
    sent_toks: list[Tok] = toks
    dfn_idx_in_sent = -1
    for s in sents:
        idx_s = next((i for i, t in enumerate(s) if t.kind == "dfn" and t.meta.get("id") == sym.id), -1)
        if idx_s >= 0:
            sent_toks = s
            dfn_idx_in_sent = idx_s
            break
    dfn_idx_full = next((i for i, t in enumerate(toks) if t.kind == "dfn" and t.meta.get("id") == sym.id), -1)

    # Locate immediately preceding `<dfn>` in the same `<p>` (for converse or negated sibling aliases)
    prev_dfn_sym: Symbol | None = None
    if dfn_idx_full > 0:
        for j in range(dfn_idx_full - 1, -1, -1):
            if toks[j].kind == "dfn":
                pid = toks[j].meta.get("id") or ""
                prev_dfn_sym = reg.local_symbols.get(pid)
                if prev_dfn_sym is not None:
                    break

    # Detect parenthetical `(and conversely, <var>B</var> is a <dfn>...</dfn> of <var>A</var>)`
    is_converse = False
    paren_toks: list[Tok] = []
    before_paren_toks: list[Tok] = []
    if dfn_idx_in_sent >= 0:
        open_idx: int | None = None
        for j in range(dfn_idx_in_sent - 1, -1, -1):
            if sent_toks[j].kind == "text":
                if ")" in sent_toks[j].val and "(" not in sent_toks[j].val:
                    break
                if "(" in sent_toks[j].val:
                    open_idx = j
                    break
        close_idx: int | None = None
        if open_idx is not None:
            for j in range(dfn_idx_in_sent + 1, len(sent_toks)):
                if sent_toks[j].kind == "text" and ")" in sent_toks[j].val:
                    close_idx = j
                    break
        if open_idx is not None and close_idx is not None:
            paren_toks = sent_toks[open_idx : close_idx + 1]
            paren_txt = " ".join(t.val.lower() for t in paren_toks if t.kind == "text")
            if "conversely" in paren_txt:
                is_converse = True
                before_paren_toks = sent_toks[:open_idx]

    sent_txt = " ".join(t.val.lower() for t in sent_toks if t.kind == "text")
    after_dfn_toks = sent_toks[dfn_idx_in_sent:] if dfn_idx_in_sent >= 0 else sent_toks
    p_txt = " ".join(t.val.lower() for t in after_dfn_toks if t.kind == "text")
    dfn_txt = clean_ws(el_text(dfn_el, ignored_classes)).lower()
    raw_neg = (
        bool(re.search(r"\b(?:is\s+not|does\s+not|not\s+a)\b", dfn_txt))
        or bool(re.search(r"\b(?:is\s+not|does\s+not|not\s+a)\b", p_txt))
    )

    target_sym: Symbol | None = None
    # Tier 1: Parenthetical `conversely` targets immediately preceding `<dfn>` in same `<p>`
    if is_converse and prev_dfn_sym is not None:
        target_sym = prev_dfn_sym
    # Tier 2: Negated sibling sentence right after a Bool-returning `<dfn>` in same `<p>` (without `synonym`)
    elif prev_dfn_sym is not None and raw_neg and prev_dfn_sym.return_type == "Bool" and "synonym" not in sent_txt:
        target_sym = prev_dfn_sym
    # Tier 3: First non-type, non-field link in the defining sentence after `<dfn>`
    if target_sym is None:
        scan_start = dfn_idx_in_sent + 1 if dfn_idx_in_sent >= 0 else 0
        for t in sent_toks[scan_start:]:
            if t.kind == "ref":
                cand = reg.resolve_tok(t, line, required=False)
                if (
                    cand is not None
                    and cand.id != sym.id
                    and cand.kind not in ("type", "struct", "field")
                    and cand.field_name is None
                ):
                    target_sym = cand
                    break
    if target_sym is None:
        raise CompileError(
            f"Could not infer target symbol for alias '{sym.local_name}' from prose.",
            source=source,
            line=line,
        )

    is_neg = raw_neg and (target_sym.return_type == "Bool")
    explicit_params_str = el_attr(dfn_el, "data-lean-params") or el_attr(p_el, "data-lean-params")

    # Infer parameter permutation from `<var>` order in `conversely` or `synonym for` clauses
    alias_vars: list[str] = []
    ref_vars: list[str] = []
    if is_converse:
        alias_vars = _unique_vars(paren_toks)
        ref_vars = _unique_vars(before_paren_toks)
    elif "synonym" in sent_txt:
        syn_pat = re.compile(r"\b(?:can\s+be\s+used\s+as\s+a\s+)?synonym\s+for\b", re.I)
        lhs_syn: list[Tok] = []
        rhs_syn: list[Tok] = []
        seen_syn = False
        for t in sent_toks:
            if not seen_syn and t.kind == "text":
                m_s = syn_pat.search(t.val)
                if m_s:
                    pre = t.val[: m_s.start()].strip()
                    post = t.val[m_s.end() :].strip()
                    if pre:
                        lhs_syn.append(Tok("text", pre))
                    if post:
                        rhs_syn.append(Tok("text", post))
                    seen_syn = True
                    continue
            if seen_syn:
                rhs_syn.append(t)
            else:
                lhs_syn.append(t)
        if seen_syn:
            alias_vars = _unique_vars(lhs_syn)
            ref_vars = _unique_vars(rhs_syn)

    target_exps = [p for p in target_sym.params if not (p.implicit or p.instance)]
    impls = [p for p in target_sym.params if p.implicit or p.instance]
    call_arg_override: list[str] | None = None

    if explicit_params_str:
        params = parse_lean_params(explicit_params_str)
    elif alias_vars and len(alias_vars) == len(target_exps):
        by_nm = {p.name: p for p in target_exps}
        if all(v in by_nm for v in alias_vars):
            params = list(impls) + [by_nm[v] for v in alias_vars]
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
            params = list(target_sym.params)
    else:
        params = list(target_sym.params)

    sym.params = params
    sym.return_type = target_sym.return_type
    sym.effect = target_sym.effect
    sym.type = target_sym.type

    binders = " ".join(p.to_lean_binder() for p in params)
    # Forward arguments in target's explicit parameter order
    self_exps = [p for p in params if not (p.implicit or p.instance)]
    self_names = {p.name for p in self_exps}
    call_args: list[str] = []
    if call_arg_override is not None:
        call_args = call_arg_override
    else:
        for idx, tp in enumerate(target_exps):
            if tp.name in self_names:
                call_args.append(tp.name)
            elif idx < len(self_exps):
                call_args.append(self_exps[idx].name)
            elif tp.default is not None:
                call_args.append(tp.default)
            else:
                raise CompileError(
                    f"Alias '{sym.local_name}' cannot forward parameter '{tp.name}' to '{target_sym.local_name}'.",
                    source=source,
                    line=line,
                )

    target_call = reg.ref_for_lean(target_sym)
    if call_args:
        call_expr = f"{target_call} " + " ".join(call_args)
    else:
        call_expr = target_call
    if is_neg:
        call_expr = f"!({call_expr})"

    ret_part = f" : {sym.return_type}" if sym.return_type else ""
    sig = f"def {sym.local_name}" + (f" {binders}" if binders else "") + f"{ret_part} :="
    return [
        f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
        sig,
        f"  {call_expr}",
    ]
