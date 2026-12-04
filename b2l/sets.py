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
    parse_lean_params,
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


def compile_set_expr(
    toks: list[Tok],
    var_name: str,
    is_byte: bool,
    reg: SymbolRegistry,
    line: int,
    source: str,
    *,
    is_char_like: bool = False,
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
    return " || ".join(disjuncts)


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
            ParamSpec(name="C", type="Type", implicit=True, raw_binder="{C : Type}"),
            ParamSpec(name="", type="CharLike C", instance=True, raw_binder="[CharLike C]"),
            ParamSpec(name="c", type="C"),
        ]
        var_name = "c"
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
        var_name = "b" if is_byte else "c"
        params = [ParamSpec(name=var_name, type=elem_ty)]

    expr = compile_set_expr(rhs, var_name, is_byte, reg, line, source, is_char_like=is_char_like)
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


def emit_refinement_struct(sym: Symbol, source: str, line: int) -> list[str]:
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
        f"@[ext] theorem {rname}.ext {{a b : {rname}}} (h : a.val = b.val) : a = b := by",
        "  cases a; cases b; cases h; rfl",
        "",
        f"instance : DecidableEq {rname} := fun a b =>",
        "  match decEq a.val b.val with",
        "  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)",
        f"  | isFalse h => isFalse (fun heq => h (congrArg {rname}.val heq))",
        "",
        f"instance : Repr {rname} where",
        "  reprPrec s prec := reprPrec s.val prec",
        "",
        f"instance : Coe {rname} {base_ty} := ⟨{rname}.val⟩",
        "",
        f"def {rname}.of? (v : {base_ty}) : Option {rname} :=",
        f"  if h : {pred} v = true then some ⟨v, h⟩ else none",
    ]
    if base_ty == "String":
        out.extend(
            [
                "",
                f"@[simp] def {rname}.toList (s : {rname}) : List Char :=",
                "  s.val.toList",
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
    elif inner_ty in ("Nat", "Int", "UInt8", "UInt16", "UInt32", "UInt64"):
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
        out.append("  " + " || ".join(checks))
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
                default_expr = f"{field_ty}.empty" if ref_sym.spec != reg.current_spec else '⟨"", by decide⟩'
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
            default_expr = f"⟨{lit}, by decide⟩" if (ref_sym is not None and (ref_sym.refined_base or "String") == "String") else lit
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
                    f"@[simp] theorem {sym.local_name}.is{cap}_{c2.ctor} (v : {c2.payload_type}) : "
                    f"{sym.local_name}.is{cap} (.{c2.ctor} v) = {want} := rfl"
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
            f"@[simp] theorem {sym.local_name}.is{cap1}_eq_not_is{cap0} (x : {sym.local_name}) :"
        )
        lines.append(f"    {sym.local_name}.is{cap1} x = !({sym.local_name}.is{cap0} x) := by")
        lines.append("  cases x <;> rfl")
    return lines


def find_invariant_subject_struct(
    inv_el: Element,
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
) -> Symbol | None:
    """Identify the local `struct` `Symbol` referenced as the subject of a `.invariant` block."""
    toks = tokenize_inline(inv_el, ignored_classes)
    for t in toks:
        if t.kind == "ref":
            rsym = reg.resolve_tok(t, el_line(inv_el), required=False)
            if rsym is not None and rsym.spec == reg.current_spec and rsym.kind == "struct" and rsym.field_name is None:
                return rsym
    return None


def compile_struct_invariant(
    inv_els: list[Element],
    struct_sym: Symbol,
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Compile one or more normative `.invariant` blocks for `struct_sym` into `def <Struct>.Invariant (u : <Struct>) : Prop`."""
    from .expr import ExprCompiler

    ec = ExprCompiler(reg, source)
    clauses: list[str] = []
    first_line = el_line(inv_els[0])
    field_by_name = {f.name: f for f in (struct_sym.fields or [])}
    env = {"u": "u", "_ty_u": struct_sym.local_name}

    for inv_el in inv_els:
        line = el_line(inv_el)
        raw_toks = tokenize_inline(inv_el, ignored_classes)
        # Drop `, i.e., ...` / `; i.e., ...` explanatory gloss and trailing period
        toks: list[Tok] = []
        for t in raw_toks:
            if t.kind == "text":
                m_ie = re.search(r"[,;]\s*i\.e\.,?.*$", t.val, flags=re.I)
                if m_ie:
                    pre = t.val[: m_ie.start()].strip()
                    if pre:
                        toks.append(Tok("text", pre))
                    break
            toks.append(t)
        if toks and toks[-1].kind == "text":
            tl = re.sub(r"\.\s*$", "", toks[-1].val).strip()
            toks = toks[:-1] + ([Tok("text", tl)] if tl else [])

        # Locate subject struct `<a href="#...">Struct</a>`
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

        # Optional leading hypothesis predicate before the struct ref (`A <pred-ref> <Struct>...`)
        hyp_conds: list[str] = []
        for t in toks[:subj_idx]:
            if t.kind == "ref":
                psym = reg.resolve_tok(t, line, required=False)
                if psym is not None and psym.kind in ("predicate", "alias", "set"):
                    pfn = reg.ref_for_lean(psym)
                    hyp_conds.append(f"{pfn} u = true")

        after_subj = toks[subj_idx + 1 :]
        # Check possessive field access: `'s <field-ref> ...`
        lhs_expr = "u"
        lhs_ty = struct_sym.local_name
        rhs_start = 0
        if (
            len(after_subj) >= 2
            and after_subj[0].kind == "text"
            and after_subj[0].val.lstrip().startswith("'s")
            and after_subj[1].kind == "ref"
        ):
            fsym = reg.resolve_tok(after_subj[1], line, required=False)
            if fsym is not None and fsym.field_name:
                lhs_expr = f"u.{fsym.field_name}"
                fspec = field_by_name.get(fsym.field_name)
                lhs_ty = fspec.type if fspec is not None else (fsym.type or "")
                rhs_start = 2

        rest = after_subj[rhs_start:]
        rest_txt = " ".join(t.val.lower() for t in rest if t.kind == "text").strip()
        neg = False
        rhs_toks: list[Tok] = []
        found_verb = False
        for i, t in enumerate(rest):
            if t.kind == "text":
                m_v = re.search(r"\b(?:is\s+always\s+not|is\s+never|is\s+always|never\s+has|always\s+has|is\s+not|is)\b", t.val, flags=re.I)
                if m_v:
                    v_str = m_v.group(0).lower()
                    neg = ("not" in v_str) or ("never" in v_str)
                    tail_txt = t.val[m_v.end() :].strip()
                    rhs_toks = ([Tok("text", tail_txt)] if tail_txt else []) + rest[i + 1 :]
                    found_verb = True
                    break
        if not found_verb:
            raise CompileError(
                f"Unrecognized invariant predicate phrasing for '{struct_sym.local_name}': {tok_str(toks)}",
                source=source,
                line=line,
            )

        concl: str | None = None
        sum_sym = reg.find_sum_type(lhs_ty)
        rhs_refs = [t for t in rhs_toks if t.kind == "ref"]
        rhs_low = " ".join(t.val.lower() for t in rhs_toks if t.kind in ("text", "ref")).strip()

        if sum_sym is not None and sum_sym.ctors:
            # Check variant ref or `list`
            matched_c: CtorSpec | None = None
            for r in rhs_refs:
                rs = reg.resolve_tok(r, line, required=False)
                if rs is not None and rs.member_of == sum_sym.local_name and rs.ctor:
                    matched_c = next((c for c in sum_sym.ctors if c.ctor == rs.ctor), None)
                    break
                if (r.lt or r.val).lower().strip() == "list" or (rs is not None and rs.lean_name == "List"):
                    matched_c = next((c for c in sum_sym.ctors if c.is_list), None)
                    break
            if matched_c is None and re.search(r"\blist\b", rhs_low):
                matched_c = next((c for c in sum_sym.ctors if c.is_list), None)
            if matched_c is not None:
                cap = matched_c.ctor[0].upper() + matched_c.ctor[1:]
                want = "false" if neg else "true"
                concl = f"{sum_sym.local_name}.is{cap} {lhs_expr} = {want}"

        if concl is None:
            # General fallback: synthesize `<u/u.field> is [not] <rhs_toks>` and compile as Bool condition
            synth: list[Tok] = [Tok("var", "u")]
            if lhs_expr != "u":
                # Keep possessive ref so ExprCompiler compiles `u.field`
                synth = [Tok("var", "u"), after_subj[0], after_subj[1]]
            synth.append(Tok("text", "is not" if neg else "is"))
            synth.extend(rhs_toks)
            bcond = ec.compile_cond_toks(synth, env, line)
            concl = f"{bcond} = true"

        if hyp_conds:
            clauses.append(f"({' ∧ '.join(hyp_conds)} → {concl})")
        else:
            clauses.append(concl)

    inv_name = f"{struct_sym.local_name}.Invariant"
    struct_sym.invariant_fn = inv_name
    body = " ∧ ".join(clauses)
    inv_deps: list[str] = []
    for lsym in reg.local_symbols.values():
        if lsym.kind in ("set", "predicate", "alias", "lookup-table") and lsym.local_name != inv_name:
            if re.search(rf"\b{re.escape(lsym.local_name)}\b", body):
                if lsym.local_name not in inv_deps:
                    inv_deps.append(lsym.local_name)
    if inv_deps:
        reg.record_pred_deps(inv_name, inv_deps)
    return [
        f"/-- Invariant compiled from `{source}`:L{first_line}. -/",
        f"def {inv_name} (u : {struct_sym.local_name}) : Prop :=",
        f"  {body}",
    ]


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
        sym.params = [ParamSpec(name="s", type="String")]
        sym.return_type = "Bool"
        sym.type = "String → Bool"
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
            f"def {helper_name} (cs : List Char) : Bool :=",
            f"  Bikeshed2Lean.hasPairMatching {esc_ch} {pred_ref} cs",
            "",
            f"def {sym.local_name} (s : String) : Bool :=",
            f"  {helper_name} s.toList",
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
        sym.params = [ParamSpec(name="excluded", type="Char → Bool"), ParamSpec(name="cs", type="List Char")]
        sym.return_type = "Bool"
        sym.type = "(Char → Bool) → List Char → Bool"
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
            f"def {sym.local_name} (excluded : Char → Bool) (cs : List Char) : Bool :=",
            f"  Bikeshed2Lean.matchesEscapedUnits {single_ref} {lean_char(esc_cp)} {esc_pred_ref} excluded cs",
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
