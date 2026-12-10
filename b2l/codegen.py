"""Spec-agnostic code generators for declarative predicates/algorithms, imperative `<ol>` algorithms, and `StepM` state machines."""

from __future__ import annotations

from dataclasses import dataclass, field, replace
import re
from typing import Any

from bikeshed import lean as bs_lean
from bikeshed.h.tree import Element

from .dom import (
    IGNORED_CLASSES,
    CompileError,
    Tok,
    clean_ws,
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
from .expr import ExprCompiler
from .sets import compile_set_expr
from .stmt import ImperativeParser, Stmt
from .symbols import (
    CtorSpec,
    ParamSpec,
    Symbol,
    SymbolRegistry,
    char_to_nat_expr,
    cp_lit_expr,
    env_char_like_set,
    env_string_like_map,
    explicit_params,
    extract_text_typeclasses,
    format_fn_type,
    format_params_sig,
    init_text_tc_env,
    instantiate_sym_return_type,
    is_bare_type_ctor,
    is_char_like_type,
    is_proof_param,
    is_string_like_type,
    list_elem_type,
    of_chars_expr,
    parse_lean_params,
    seq_like_elem_type,
    split_product_type,
    to_chars_expr,
    uint_bound,
    uint_of_nat,
)


def _has_skip_or_lookahead(stmts: list[Stmt]) -> bool:
    for st in stmts:
        if st.kind == "skip_items":
            return True
        if st.kind == "if":
            cond = st.data.get("cond")
            if _cond_has_text(cond, "after"):
                return True
            if _has_skip_or_lookahead(st.data["then"]) or _has_skip_or_lookahead(st.data["else"]):
                return True
        elif st.kind == "let":
            txt = " ".join(t.val.lower() for t in st.data.get("expr", []) if t.kind == "text")
            if "bytes after" in txt or "code points after" in txt:
                return True
        elif st.kind in ("while", "foreach", "foreach_map"):
            if _has_skip_or_lookahead(st.data["body"]):
                return True
    return False


def _cond_has_text(cond: Any, needle: str) -> bool:
    if isinstance(cond, tuple) and len(cond) == 2:
        tag, val = cond
        if tag == "raw":
            return any(isinstance(t, Tok) and t.kind == "text" and needle in t.val.lower() for t in val)
        if tag in ("and", "or"):
            return any(_cond_has_text(sub, needle) for sub in val)
    return False


def _resolve_this_slot(toks: list[Tok], reg: SymbolRegistry, line: int) -> tuple[str, list[Tok]] | None:
    """If `toks` begins with `<a>this</a>'s <slot-ref>` where `<slot-ref>` has `manual`, return `(slot_var, tail)`."""
    if (
        len(toks) >= 3
        and toks[0].kind == "ref"
        and toks[1].kind == "text"
        and toks[1].val.lstrip().startswith("'s")
        and toks[2].kind == "ref"
    ):
        bs = reg.resolve_tok(toks[0], line, required=False)
        ss = reg.resolve_tok(toks[2], line, required=False)
        if bs is not None and bs.manual == "this" and ss is not None and ss.manual:
            return ss.manual, toks[3:]
    return None


@dataclass
class AssertInfo:
    """Compiled `Assert:` proposition plus optional structured fact metadata for branch/state narrowing."""

    prop: str
    kind: str = "prop"  # prop | set_family_excl | refined | sum_variant | struct_sum_pred
    meta: dict[str, Any] = field(default_factory=dict)


def _refinement_simp_items(reg: SymbolRegistry, root_names: list[str], *, include_char_only: bool = False) -> tuple[list[str], list[str]]:
    """Return `(outer_simp_items, full_simp_items)` for proving refinement predicates over `String`."""
    outer: list[str] = []
    uses_sl_outer = False
    for r in root_names:
        if r and r not in outer:
            outer.append(r)
        sym = reg.by_lean_name.get(r) or reg.by_local_name.get(r)
        if sym is not None:
            sl, _ = extract_text_typeclasses(sym.params)
            if sl:
                uses_sl_outer = True
    if uses_sl_outer and "Bikeshed2Lean.StringLike.toChars_string" not in outer:
        outer.append("Bikeshed2Lean.StringLike.toChars_string")

    all_preds = reg.collect_transitive_pred_deps(root_names)
    uses_sl = False
    uses_cl = False
    for pnm in all_preds:
        ps = reg.by_lean_name.get(pnm) or reg.by_local_name.get(pnm)
        if ps is not None:
            sl, cl = extract_text_typeclasses(ps.params)
            if sl:
                uses_sl = True
            if cl:
                uses_cl = True
    full: list[str] = [p for p in all_preds if not (include_char_only and p in root_names)]
    if not include_char_only and uses_sl and "Bikeshed2Lean.StringLike.toChars_string" not in full:
        full.append("Bikeshed2Lean.StringLike.toChars_string")
    if uses_cl and "Bikeshed2Lean.CharLike.toNat_char" not in full:
        full.append("Bikeshed2Lean.CharLike.toNat_char")
    return outer, full


def _strip_assert_toks(toks: list[Tok]) -> list[Tok]:
    out = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
    while out and out[0].kind == "text" and not out[0].val.strip():
        out.pop(0)
    while out and out[-1].kind == "text":
        cleaned = re.sub(r"\.\s*$", "", out[-1].val).strip()
        if cleaned:
            out[-1].val = cleaned
            break
        out.pop()
    # Strip trailing parenthetical explanatory glosses `(and therefore ...)`, `(i.e., ...)`, `(e.g., ...)`, `(that is, ...)`
    if out and out[-1].kind == "text" and out[-1].val.endswith(")"):
        gloss_re = re.compile(r"\(\s*(?:and\s+therefore|therefore|i\.e\.|e\.g\.|that\s+is)\b", flags=re.I)
        for idx in range(len(out) - 1, -1, -1):
            if out[idx].kind == "text":
                m_gl = gloss_re.search(out[idx].val)
                if m_gl:
                    pre = out[idx].val[: m_gl.start()].strip()
                    out = out[:idx] + ([Tok("text", pre)] if pre else [])
                    while out and out[-1].kind == "text":
                        cleaned = re.sub(r"[.,]\s*$", "", out[-1].val).strip()
                        if cleaned:
                            out[-1].val = cleaned
                            break
                        out.pop()
                    break
    return out


def _split_assert_top_keyword(toks: list[Tok], kw: str) -> list[list[Tok]]:
    """Split assertion tokens on top-level `and` / `or` (outside parentheses), preserving clauses."""
    parts: list[list[Tok]] = []
    cur: list[Tok] = []
    depth = 0
    pat = re.compile(rf"(?:,\s*(?=\b{kw}\b)|\b{kw}\b)", flags=re.I) if kw == "or" else re.compile(rf"\b{kw}\b", flags=re.I)
    for t in toks:
        if t.kind != "text":
            cur.append(t)
            continue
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
                m = re.match(rf"^(?:,\s+{kw}\b|\b{kw}\b)", s[i:], flags=re.I)
                if m:
                    # Do not split `zero or more` / `one or more`
                    prev_s = "".join(buf).rstrip().lower()
                    after_s = s[i + len(m.group(0)) :].lstrip().lower()
                    if kw == "or" and (prev_s.endswith("zero") or prev_s.endswith("one") or after_s.startswith("more")):
                        buf.append(m.group(0))
                        i += len(m.group(0))
                        continue
                    left = "".join(buf).strip().rstrip(",").strip()
                    if left:
                        cur.append(Tok("text", left))
                    if cur:
                        parts.append(cur)
                        cur = []
                    buf = []
                    i += len(m.group(0))
                    continue
            buf.append(ch)
            i += 1
        rem = "".join(buf).strip()
        if rem:
            cur.append(Tok("text", rem))
    if cur:
        parts.append(cur)
    return parts


def _split_assert_comma_list(toks: list[Tok]) -> list[list[Tok]]:
    """Split comma-separated alternatives inside a coordinated `or`-list (e.g. `is A, B, or C`)."""
    parts: list[list[Tok]] = []
    cur: list[Tok] = []
    depth = 0
    for t in toks:
        if t.kind != "text":
            cur.append(t)
            continue
        s = t.val
        buf: list[str] = []
        for ch in s:
            if ch == "(":
                depth += 1
                buf.append(ch)
            elif ch == ")":
                depth = max(0, depth - 1)
                buf.append(ch)
            elif ch == "," and depth == 0:
                left = "".join(buf).strip()
                if left:
                    cur.append(Tok("text", left))
                if cur:
                    parts.append(cur)
                    cur = []
                buf = []
            else:
                buf.append(ch)
        rem = "".join(buf).strip()
        if rem:
            cur.append(Tok("text", rem))
    if cur:
        parts.append(cur)
    return parts


def _assert_has_verb(toks: list[Tok]) -> bool:
    txt = " ".join(t.val.lower() for t in toks if t.kind == "text")
    return bool(re.search(r"\b(?:is|are|does|has|have|includes|equals|contains)\b", txt))


def _assert_extract_subject_prefix(toks: list[Tok]) -> tuple[list[Tok], str]:
    """Return `(subject_toks, verb_str)` before the first copula `is [not]` in an assertion clause."""
    subj: list[Tok] = []
    for t in toks:
        if t.kind == "text":
            m = re.search(r"\b(is\s+not|is)\b", t.val, flags=re.I)
            if m:
                pre = t.val[: m.start()].strip()
                if pre:
                    subj.append(Tok("text", pre))
                return subj, m.group(1).lower()
        subj.append(t)
    return [], ""


def compile_assert_prop(
    toks: list[Tok],
    env: dict[str, str],
    ec: ExprCompiler,
    reg: SymbolRegistry,
    line: int,
    source: str,
) -> AssertInfo:
    """Compile an `Assert:` proposition into a Lean 4 `Prop` (fail-closed on unrecognized prose)."""
    toks = _strip_assert_toks(toks)
    if not toks:
        raise CompileError("Empty `Assert:` statement.", source=source, line=line)

    txt_low = " ".join(t.val.lower() for t in toks if t.kind == "text").strip()
    full_low = " ".join(t.val.lower() for t in toks if t.kind in ("text", "ref")).strip()

    # 1. Implication: `If <cond1>, then <cond2>`
    if toks[0].kind == "text" and re.match(r"^if\b", toks[0].val.strip(), flags=re.I) and re.search(r"\bthen\b", txt_low):
        # Strip leading `If`
        stripped = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
        stripped[0].val = re.sub(r"^if\b\s*", "", stripped[0].val.strip(), flags=re.I)
        if not stripped[0].val:
            stripped.pop(0)
        ante_toks = ExprCompiler._toks_before_re(stripped, r",?\s*\bthen\b")
        cons_toks = ExprCompiler._toks_after_re(stripped, r",?\s*\bthen\b")
        if ante_toks and cons_toks:
            ante = compile_assert_prop(ante_toks, env, ec, reg, line, source)
            cons = compile_assert_prop(cons_toks, env, ec, reg, line, source)
            return AssertInfo(prop=f"({ante.prop}) → ({cons.prop})", kind="prop", meta={"clauses": [ante, cons]})

    # 2. Top-level `and` conjunction (only when not inside `If ... then ...`)
    and_parts = _split_assert_top_keyword(toks, "and")
    if len(and_parts) >= 2:
        sub_infos = [compile_assert_prop(p, env, ec, reg, line, source) for p in and_parts]
        return AssertInfo(
            prop=" ∧ ".join(f"({si.prop})" if "→" in si.prop or "∨" in si.prop else si.prop for si in sub_infos),
            kind="and",
            meta={"clauses": sub_infos},
        )

    # 3. Top-level `or` disjunction (supporting shared subject & comma-separated `or`-lists)
    or_raw_parts = _split_assert_top_keyword(toks, "or")
    if len(or_raw_parts) >= 2:
        expanded: list[list[Tok]] = []
        for idx_p, part in enumerate(or_raw_parts):
            c_subs = _split_assert_comma_list(part)
            if len(c_subs) > 1 and (idx_p > 0 or not _assert_has_verb(c_subs[1])):
                expanded.extend(c_subs)
            else:
                expanded.append(part)
        # Propagate subject/verb to elliptical continuations (`is B`, `C`)
        prev_subj: list[Tok] = []
        prev_verb = "is"
        all_elliptical_after_first = len(expanded) >= 2 and all(not _assert_has_verb(cl) for cl in expanded[1:])
        norm_clauses: list[list[Tok]] = []
        for cl in expanded:
            cl_txt = " ".join(t.val.lower() for t in cl if t.kind == "text").strip()
            cl_first_txt = cl[0].val.strip().lower() if cl and cl[0].kind == "text" else ""
            if _assert_has_verb(cl):
                if re.match(r"^(?:is\s+not|is)\b", cl_first_txt) and prev_subj:
                    norm_clauses.append(list(prev_subj) + cl)
                    prev_verb = "is not" if re.match(r"^is\s+not\b", cl_first_txt) else "is"
                else:
                    s_toks, v_str = _assert_extract_subject_prefix(cl)
                    if s_toks:
                        prev_subj = s_toks
                        prev_verb = "is" if ("not given" in cl_txt) else (v_str or "is")
                    norm_clauses.append(cl)
            elif prev_subj:
                norm_clauses.append(list(prev_subj) + [Tok("text", prev_verb)] + cl)
            else:
                norm_clauses.append(cl)
        sub_infos = [compile_assert_prop(c, env, ec, reg, line, source) for c in norm_clauses]
        if all_elliptical_after_first and prev_verb == "is not":
            return AssertInfo(
                prop=" ∧ ".join(f"({si.prop})" if "→" in si.prop or "∨" in si.prop else si.prop for si in sub_infos),
                kind="and",
                meta={"clauses": sub_infos},
            )
        return AssertInfo(
            prop=" ∨ ".join(f"({si.prop})" if "→" in si.prop or "∧" in si.prop else si.prop for si in sub_infos),
            kind="or",
            meta={"clauses": sub_infos},
        )

    # 4. Universal item/byte/code-point set check: `All <items|bytes|code points> in <var> are <set-ref>`
    if re.match(r"^all\s+(?:bytes|code\s+points|items|characters)\s+in\b", full_low) and re.search(r"\bare\b", txt_low):
        v_tok = next((t for t in toks if t.kind == "var"), None)
        after_are = ExprCompiler._toks_after_re(toks, r"\bare\b")
        ref_tok = next((t for t in after_are if t.kind == "ref"), None)
        if v_tok is not None and ref_tok is not None:
            psym = reg.resolve_tok(ref_tok, line, required=True)
            assert psym is not None
            ve = ec._var_expr(v_tok.val, env)
            v_ty = ec._var_type(v_tok.val, env)
            pfn = ec._fn_name_for(psym)
            v_ref = reg.find_refined_type(v_ty)
            if v_ty == "String":
                seq_e = f"{ve}.toList"
            elif v_ref is not None and (v_ref.refined_base or "String") == "String":
                seq_e = f"{ve}.val.toList"
            elif seq_like_elem_type(v_ty, reg) is not None:
                seq_e = f"(Bikeshed2Lean.SeqLike.toList {ve})"
            else:
                seq_e = ve
            return AssertInfo(prop=f"{seq_e}.all {pfn} = true", kind="all_set", meta={"var": v_tok.val, "pred_sym": psym})

    # 5. Closed `set-family` inclusion: `<var> includes all non-<set-ref>`
    if re.search(r"\bincludes\s+all\s+non-", full_low):
        v_tok = next((t for t in toks if t.kind == "var"), None)
        after_non = ExprCompiler._toks_after_re(toks, r"\bnon-")
        ref_tok = next((t for t in after_non if t.kind == "ref"), None)
        if v_tok is not None and ref_tok is not None:
            ve = ec._var_expr(v_tok.val, env)
            v_ty = ec._var_type(v_tok.val, env)
            fam_sym = reg.find_by_type_name(v_ty)
            psym = reg.resolve_tok(ref_tok, line, required=True)
            assert psym is not None
            if fam_sym is None or fam_sym.kind != "set-family":
                raise CompileError(
                    f"`Assert: ... includes all non-...` requires a closed `set-family` variable (got '{v_tok.val} : {v_ty}').",
                    source=source,
                    line=line,
                )
            pfn = ec._fn_name_for(psym)
            return AssertInfo(
                prop=f"∀ char : Char, !({pfn} char) = true → {ve}.contains char = true",
                kind="set_family_excl",
                meta={"var": v_tok.val, "var_expr": ve, "fam_sym": fam_sym, "pred_sym": psym},
            )

    # 6. `<lhs> does not have [a(n)] <pred-ref>` / `<lhs> has [a(n)] <pred-ref>`
    m_has = re.search(r"\b(does\s+not\s+have|has)\b", txt_low)
    if m_has:
        neg = "not" in m_has.group(1)
        lhs_toks = ExprCompiler._toks_before_re(toks, r"\b(?:does\s+not\s+have|has)\b")
        rhs_toks = ExprCompiler._toks_after_re(toks, r"\b(?:does\s+not\s+have|has)\b")
        ref_tok = next((t for t in rhs_toks if t.kind == "ref"), None)
        if lhs_toks and ref_tok is not None:
            psym = reg.resolve_tok(ref_tok, line, required=False)
            if psym is not None and psym.kind in ("predicate", "alias", "set"):
                lhs_e = ec.compile_expr(lhs_toks, env, line)
                lhs_ty = ec._infer_toks_type(lhs_toks, env, line)
                arg_e = f"({lhs_e}.getD default)" if lhs_ty.startswith("Option ") else lhs_e
                pfn = ec._fn_name_for(psym)
                want = "false" if neg else "true"
                return AssertInfo(
                    prop=f"{pfn} {arg_e} = {want}",
                    kind="struct_sum_pred",
                    meta={"expr": arg_e, "pred_sym": psym, "positive": not neg},
                )

    # 6b. Structural equality (`<lhs> equals <rhs>`, `<lhs> does not equal <rhs>`, `<lhs> is [not] equal to <rhs>`)
    cmp_toks = ec._coalesce_cmp_toks(toks, line)
    cmp_txt = " ".join(t.val.lower() for t in cmp_toks if t.kind == "text")
    m_eq = re.search(r"\b(is\s+not\s+equal\s+to|is\s+equal\s+to|does\s+not\s+equal|do\s+not\s+equal|equals)\b", cmp_txt)
    if m_eq:
        neg_eq = "not" in m_eq.group(1)
        lhs_toks_e = ExprCompiler._toks_before_re(cmp_toks, r"\b(?:is\s+not\s+equal\s+to|is\s+equal\s+to|does\s+not\s+equal|do\s+not\s+equal|equals)\b")
        rhs_toks_e = ExprCompiler._toks_after_re(cmp_toks, r"\b(?:is\s+not\s+equal\s+to|is\s+equal\s+to|does\s+not\s+equal|do\s+not\s+equal|equals)\b")
        if lhs_toks_e and rhs_toks_e:
            lhs_e = ec.compile_expr(lhs_toks_e, env, line)
            rhs_e = ec.compile_expr(rhs_toks_e, env, line)
            want_eq = "false" if neg_eq else "true"
            return AssertInfo(prop=f"({lhs_e} == {rhs_e}) = {want_eq}", kind="prop")

    # 7. Copula `<lhs> is [not] [identical to] <rhs>`
    m_cop = re.search(r"\b(is\s+not\s+identical\s+to|is\s+identical\s+to|is\s+not|is)\b", cmp_txt)
    if m_cop:
        neg = "not" in m_cop.group(1)
        lhs_toks = ExprCompiler._toks_before_re(cmp_toks, r"\b(?:is\s+not\s+identical\s+to|is\s+identical\s+to|is\s+not|is)\b")
        rhs_toks = ExprCompiler._toks_after_re(cmp_toks, r"\b(?:is\s+not\s+identical\s+to|is\s+identical\s+to|is\s+not|is)\b")
        if lhs_toks and rhs_toks:
            lhs_e = ec.compile_expr(lhs_toks, env, line)
            lhs_ty = ec._infer_toks_type(lhs_toks, env, line)
            rhs_txt = " ".join(t.val.lower() for t in rhs_toks if t.kind == "text").strip()
            rhs_full = " ".join(t.val.lower() for t in rhs_toks if t.kind in ("text", "ref")).strip()
            rhs_refs = [t for t in rhs_toks if t.kind == "ref"]

            # 7a. `is [not] given` / `is [not] null` / `is [not] non-null`
            if rhs_txt in ("given", "null", "non-null"):
                if rhs_txt in ("given", "non-null"):
                    return AssertInfo(prop=f"{lhs_e} = none" if neg else f"{lhs_e}.isSome = true", kind="prop")
                return AssertInfo(prop=f"{lhs_e}.isSome = true" if neg else f"{lhs_e} = none", kind="prop")

            # 7b. `is [not] the empty string`
            if re.match(r"^(?:the\s+)?empty\s+string$", rhs_full):
                lhs_ref = reg.find_refined_type(lhs_ty)
                cmp_lhs = f"{lhs_e}.val" if (lhs_ref is not None and (lhs_ref.refined_base or "String") == "String") else lhs_e
                want = "false" if neg else "true"
                return AssertInfo(
                    prop=f'Bikeshed2Lean.isIdentical ({cmp_lhs}) ("") = {want}',
                    kind="nonempty" if neg else "prop",
                    meta={"expr": lhs_e},
                )

            # 7c. Sum-type variant or list check (`is [not] a <variant>`, `is [not] a list`)
            sum_sym = reg.find_sum_type(lhs_ty)
            if sum_sym is not None and sum_sym.ctors:
                matched_c: CtorSpec | None = None
                for r in rhs_refs:
                    rs = reg.resolve_tok(r, line, required=False)
                    if rs is not None and rs.member_of == sum_sym.local_name and rs.ctor:
                        matched_c = next((c for c in sum_sym.ctors if c.ctor == rs.ctor), None)
                        break
                    if (r.lt or r.val).lower().strip() == "list" or (rs is not None and rs.lean_name == "List"):
                        matched_c = next((c for c in sum_sym.ctors if c.is_list), None)
                        break
                if matched_c is None and re.search(r"\blist\b", rhs_full):
                    matched_c = next((c for c in sum_sym.ctors if c.is_list), None)
                if matched_c is not None:
                    cap = matched_c.ctor[0].upper() + matched_c.ctor[1:]
                    want = "false" if neg else "true"
                    return AssertInfo(
                        prop=f"{sum_sym.local_name}.is{cap} {lhs_e} = {want}",
                        kind="sum_variant",
                        meta={"expr": lhs_e, "sum_sym": sum_sym, "ctor": matched_c.ctor, "positive": not neg},
                    )

            # 7d. Single ref predicate / refinement type / enum ctor
            if len(rhs_refs) == 1 and not any(t.kind in ("var", "code", "cp", "byte") for t in rhs_toks):
                rsym = reg.resolve_tok(rhs_refs[0], line, required=False)
                if rsym is not None:
                    # Enum / set-family constructor equality (`mode is alpha`, `set is foo-set`, `override is init state`)
                    lhs_base_ty = lhs_ty[len("Option ") :].strip() if lhs_ty.startswith("Option ") else lhs_ty
                    if rsym.ctor is not None and rsym.member_of and (
                        not lhs_base_ty or lhs_base_ty.split(".")[-1] == rsym.member_of.split(".")[-1]
                    ):
                        rhs_ctor = f"{rsym.member_of}.{rsym.ctor}"
                        if lhs_ty.startswith("Option "):
                            rhs_ctor = f"some {rhs_ctor}"
                        want = "false" if neg else "true"
                        return AssertInfo(
                            prop=f"Bikeshed2Lean.isIdentical ({lhs_e}) ({rhs_ctor}) = {want}",
                            kind="prop",
                        )
                    if rsym.kind in ("set", "predicate", "lookup-table", "alias"):
                        pfn = ec._fn_name_for(rsym)
                        want = "false" if neg else "true"
                        arg_e = lhs_e
                        if lhs_ty.startswith("Option "):
                            arg_e = f"({lhs_e}.getD default)"
                        kind_out = "refined" if (not neg and rsym.refined_type) else "prop"
                        return AssertInfo(
                            prop=f"{pfn} {arg_e} = {want}",
                            kind=kind_out,
                            meta={"expr": lhs_e, "ref_sym": rsym} if kind_out == "refined" else {},
                        )

            # 7e. General identity: keep structural `= none` / `≠ none`, and emit `Bikeshed2Lean.isIdentical` otherwise
            rhs_e = ec.compile_expr(rhs_toks, env, line)
            lhs_ref = reg.find_refined_type(lhs_ty)
            cmp_lhs = lhs_e
            if lhs_ref is not None and (lhs_ref.refined_base or "String") == "String" and rhs_e.startswith('"'):
                cmp_lhs = f"{lhs_e}.val"
            elif lhs_ty.startswith("Option ") and rhs_e != "none" and not rhs_e.startswith("some ") and not rhs_e.startswith("(some "):
                rhs_e = f"some ({rhs_e})"
            if rhs_e == "none":
                op = "≠" if neg else "="
                return AssertInfo(prop=f"{cmp_lhs} {op} {rhs_e}", kind="prop")
            want = "false" if neg else "true"
            return AssertInfo(prop=f"Bikeshed2Lean.isIdentical ({cmp_lhs}) ({rhs_e}) = {want}", kind="prop")

    # 8. Fail-closed fallback: compile as boolean condition via ExprCompiler
    bcond = ec.compile_cond_toks(toks, env, line)
    return AssertInfo(prop=f"({bcond}) = true", kind="prop")


def _extract_dite_refinements(
    cond: Any,
    env: dict[str, str],
    ec: ExprCompiler,
    reg: SymbolRegistry,
    line: int,
) -> tuple[bool, dict[str, Any]]:
    """Inspect a branch condition to see whether `if h : ...` yields useful refinement/non-empty/sum facts."""
    if not isinstance(cond, tuple) or len(cond) != 2 or cond[0] != "raw":
        return False, {}
    toks: list[Tok] = cond[1]
    txt_low = " ".join(t.val.lower() for t in toks if t.kind == "text").strip()
    full_low = " ".join(t.val.lower() for t in toks if t.kind in ("text", "ref")).strip()

    # Pattern A: `<var> is [not] in <set-family-var>` when `_set_excludes_non_pred_<set_e>` is active
    if " in " in f" {txt_low} " and any(t.kind == "var" for t in toks):
        vs = [t.val for t in toks if t.kind == "var"]
        if len(vs) == 2:
            item_e = ec._var_expr(vs[0], env)
            set_e = ec._var_expr(vs[1], env)
            excl_key = f"_set_excludes_non_pred_{set_e}"
            if excl_key in env:
                neg = bool(re.search(r"\bnot\s+in\b", txt_low))
                return True, {"kind": "set_excl", "item_e": item_e, "set_e": set_e, "neg": neg}

    # Pattern B: `<lhs> is [not] the empty string` or `<lhs> is [not] ""`
    if not re.search(r"\b(?:and|or)\b", txt_low) and (
        re.search(r"\bis(?:\s+not)?\s+(?:the\s+)?empty\s+string\b", full_low)
        or (len(toks) >= 2 and any(t.kind == "code" and t.val == "" for t in toks))
    ):
        lhs_toks = ExprCompiler._toks_before_re(toks, r"\bis(?:\s+not)?\b")
        if lhs_toks:
            lhs_e = ec.compile_expr(lhs_toks, env, line)
            neg = bool(re.search(r"\bis\s+not\b", txt_low))
            return True, {"kind": "empty_str", "lhs_e": lhs_e, "neg": neg}

    # Pattern C: `<lhs> is [not] a(n) <refined-type-pred>` (e.g. `domain is an ASCII string`)
    m_cop = None if re.search(r"\b(?:and|or)\b", txt_low) else re.search(r"\b(is\s+not|is)\b", txt_low)
    if m_cop:
        neg = "not" in m_cop.group(1)
        lhs_toks = ExprCompiler._toks_before_re(toks, r"\b(?:is\s+not|is)\b")
        rhs_toks = ExprCompiler._toks_after_re(toks, r"\b(?:is\s+not|is)\b")
        rhs_refs = [t for t in rhs_toks if t.kind == "ref"]
        if lhs_toks and len(rhs_refs) == 1 and not any(t.kind in ("var", "code", "cp", "byte") for t in rhs_toks):
            rsym = reg.resolve_tok(rhs_refs[0], line, required=False)
            if rsym is not None and rsym.refined_type:
                lhs_e = ec.compile_expr(lhs_toks, env, line)
                return True, {"kind": "refined", "lhs_e": lhs_e, "ref_sym": rsym, "neg": neg}
            if rsym is not None and rsym.kind in ("predicate", "alias") and rsym.value_type == "String":
                lhs_ty = ec._infer_toks_type(lhs_toks, env, line)
                if (
                    lhs_ty
                    and lhs_ty != "String"
                    and reg.find_refined_type(lhs_ty) is None
                    and reg.find_wrapper_type(lhs_ty) is None
                ):
                    lhs_e = ec.compile_expr(lhs_toks, env, line)
                    return False, {"kind": "narrow_value_type", "lhs_e": lhs_e, "value_type": "String", "neg": neg}
            if rsym is not None and rsym.kind == "sum" and rsym.member_of and rsym.ctor:
                return True, {"kind": "sum_test"}

    # Pattern C2: trailing unary predicate `<lhs> [not|does not] <pred-ref>` with `value_type == "String"`
    if not re.search(r"\b(?:and|or)\b", txt_low) and len(toks) >= 2 and toks[-1].kind == "ref":
        rsym = reg.resolve_tok(toks[-1], line, required=False)
        if rsym is not None and rsym.kind in ("predicate", "alias") and rsym.value_type == "String" and not rsym.refined_type:
            lhs_toks = list(toks[:-1])
            neg = False
            if lhs_toks and lhs_toks[-1].kind == "text":
                m_strip = re.search(
                    r"\b(?:is\s+not(?:\s+(?:an?|the))?|are\s+not(?:\s+(?:an?|the))?|does\s+not|do\s+not|not|is(?:\s+(?:an?|the))?|are(?:\s+(?:an?|the))?)\s*$",
                    lhs_toks[-1].val,
                    flags=re.I,
                )
                if m_strip:
                    if re.search(r"\bnot\b", m_strip.group(0), flags=re.I):
                        neg = True
                    rem = lhs_toks[-1].val[: m_strip.start()].strip()
                    lhs_toks = lhs_toks[:-1] + ([Tok("text", rem)] if rem else [])
            if lhs_toks:
                lhs_ty = ec._infer_toks_type(lhs_toks, env, line)
                if (
                    lhs_ty
                    and lhs_ty != "String"
                    and reg.find_refined_type(lhs_ty) is None
                    and reg.find_wrapper_type(lhs_ty) is None
                ):
                    lhs_e = ec.compile_expr(lhs_toks, env, line)
                    return False, {"kind": "narrow_value_type", "lhs_e": lhs_e, "value_type": "String", "neg": neg}

    # Pattern D: `<lhs> has / does not have <pred-ref>` (e.g. `rec has a tagged variant`)
    if re.search(r"\b(?:does\s+not\s+have|has)\b", txt_low) and any(t.kind == "ref" for t in toks):
        return True, {"kind": "sum_test"}

    return False, {}


def _coerce_rhs_to_type(
    rhs_e: str,
    expr_toks: list[Tok],
    target_ty: str,
    env: dict[str, str],
    ec: ExprCompiler,
    line: int,
) -> str:
    """Coerce a compiled Lean expression `rhs_e` to match a declared/field `target_ty`."""
    if not target_ty:
        return rhs_e
    src_ty = ec._infer_toks_type(expr_toks, env, line)
    if target_ty == "String":
        src_ref = ec.reg.find_refined_type(src_ty) if src_ty else None
        if src_ref is not None and (src_ref.refined_base or "String") == "String":
            return f"({rhs_e}).val"
        if list_elem_type(src_ty, ec.reg) == "Char":
            return f"(String.ofList {rhs_e})"
        coerced, _ = ec._coerce_narrowed_string_like(rhs_e, src_ty, "String", env)
        return coerced
    if list_elem_type(target_ty, ec.reg) == "Char":
        if src_ty == "String":
            return f"({rhs_e}.toList)"
        src_ref = ec.reg.find_refined_type(src_ty) if src_ty else None
        if src_ref is not None and (src_ref.refined_base or "String") == "String":
            return f"({rhs_e}.val.toList)"
    if target_ty == src_ty:
        return rhs_e

    # Sum type target: coerce `« »` (`[]`) to `.list []`
    sum_sym = ec.reg.find_sum_type(target_ty)
    if sum_sym is not None and rhs_e == "[]":
        list_c = next((c for c in (sum_sym.ctors or []) if c.is_list), None)
        if list_c is not None:
            return f".{list_c.ctor} []"

    # Refinement type target over `String`.
    # Emit `rfl` (not `by decide`) on concrete literals so Lean 4.36 `module` `@[expose]`
    # does not lift a nested `_proof_N` inside `let`-bound record-update chains.
    dst_ref = ec.reg.find_refined_type(target_ty)
    if dst_ref is not None and (dst_ref.refined_base or "String") == "String":
        if rhs_e.startswith('"') and rhs_e.endswith('"'):
            return f"⟨{rhs_e}, rfl⟩"
        if rhs_e == "StringLike.empty":
            return '⟨"", rfl⟩'
        h_ref = env.get(f"_refined_hyp_{rhs_e}")
        if h_ref:
            return f"⟨{rhs_e}, {h_ref}⟩"
        src_ref = ec.reg.find_refined_type(src_ty)
        if src_ref is not None:
            return ec._maybe_widen_refinement(rhs_e, src_ty, target_ty)
        return rhs_e

    # Non-empty wrapper struct target (inferred from refined-type prose)
    dst_wrap = ec.reg.find_wrapper_type(target_ty)
    if dst_wrap is not None:
        wname = ec.reg.ref_for_lean(dst_wrap)
        if rhs_e.startswith(f"{wname}.mk") or rhs_e.startswith(f"({wname}.mk"):
            return rhs_e
        if rhs_e.startswith('"') and rhs_e.endswith('"'):
            if dst_wrap.refined_base and ec.reg.find_refined_type(dst_wrap.refined_base) is not None:
                return f"({wname}.mk ⟨{rhs_e}, rfl⟩ (by decide))"
            return f"({wname}.mk {rhs_e} (by decide))"
        if dst_wrap.refined_base and (
            src_ty.split(".")[-1] == dst_wrap.refined_base.split(".")[-1] or ec.reg.find_refined_type(src_ty) is not None
        ):
            hne = env.get(f"_nonempty_hyp_{rhs_e}")
            if hne:
                return f"({wname}.mk {rhs_e} {hne})"
            return f"({wname}.mk {rhs_e} (by simp_all))"

    if target_ty.startswith("Option "):
        inner = target_ty[len("Option ") :].strip()
        if rhs_e == "none" or rhs_e.startswith("some ") or rhs_e.startswith("(some ") or ".find?" in rhs_e or rhs_e.endswith("]?)") or rhs_e.endswith(".value"):
            return rhs_e
        if src_ty.startswith("Option "):
            return rhs_e
        # Handle inline conditional `(if cond then none else val)` -> wrap non-`none` branch
        m_if_none = re.match(r"^\(if\s+(.+?)\s+then\s+none\s+else\s+(.+)\)$", rhs_e)
        if m_if_none:
            cond_s, else_s = m_if_none.group(1), m_if_none.group(2)
            inner_of_nat = uint_of_nat(inner)
            if inner_of_nat is not None and not else_s.startswith("some ") and not else_s.startswith("(some "):
                else_s = f"(some ({inner_of_nat} {ec._atom_arg(else_s)}))"
            elif not else_s.startswith("some ") and not else_s.startswith("(some "):
                else_s = f"(some ({else_s}))"
            return f"(if {cond_s} then none else {else_s})"
        inner_ref = ec.reg.find_refined_type(inner)
        if inner_ref is not None and (inner_ref.refined_base or "String") == "String":
            if rhs_e.startswith('"') and rhs_e.endswith('"'):
                return f"(some ⟨{rhs_e}, rfl⟩)"
            h_ref = env.get(f"_refined_hyp_{rhs_e}")
            if h_ref:
                return f"(some ⟨{rhs_e}, {h_ref}⟩)"
        inner_of_nat = uint_of_nat(inner)
        if inner_of_nat is not None and src_ty in ("Nat", ""):
            return f"(some ({inner_of_nat} {ec._atom_arg(rhs_e)}))"
        if src_ty or rhs_e.startswith('"') or rhs_e.startswith("'") or rhs_e.isdigit() or rhs_e.startswith("String."):
            return f"(some ({rhs_e}))"
        return rhs_e
    target_of_nat = uint_of_nat(target_ty)
    if target_of_nat is not None and src_ty in ("Nat", "Option Nat", ""):
        if len(expr_toks) == 1 and expr_toks[0].kind == "byte":
            return rhs_e
        base = f"({rhs_e}.getD 0)" if src_ty == "Option Nat" else ec._atom_arg(rhs_e)
        return f"({target_of_nat} {base})"
    if src_ty.startswith("Option ") and not target_ty.startswith("Option "):
        if target_ty == "String":
            return f"({rhs_e}.getD \"\")"
        if target_ty == "Nat":
            return f"({rhs_e}.getD 0)"
        if target_ty == "Char":
            return f"({rhs_e}.getD '\\x00')"
        return f"({rhs_e}.getD default)"
    if rhs_e == "[]" and seq_like_elem_type(target_ty, ec.reg) is not None:
        return f"(Bikeshed2Lean.SeqLike.empty : {target_ty})"
    if seq_like_elem_type(target_ty, ec.reg) is not None and list_elem_type(src_ty, ec.reg) is not None:
        return f"(Bikeshed2Lean.SeqLike.ofList {ec._atom_arg(rhs_e)})"
    if list_elem_type(target_ty, ec.reg) is not None and seq_like_elem_type(src_ty, ec.reg) is not None:
        return f"(Bikeshed2Lean.SeqLike.toList {ec._atom_arg(rhs_e)})"
    if rhs_e == "[]" and not target_ty.startswith("List ") and target_ty != "List":
        return f"({{}} : {target_ty})"
    return rhs_e


def _split_top_vars(
    stmts: list[Stmt],
    reg: SymbolRegistry | None = None,
    *,
    state_struct_var: str | None = None,
    state_struct_type: str | None = None,
) -> set[str]:
    """Collect all variable names mutated across a statement block (for loop/if SSA state)."""
    muts: set[str] = set()
    for st in stmts:
        k = st.kind
        if k in ("set", "append", "prepend", "inc", "dec", "empty_list", "replace_at", "remove_first", "remove_last", "remove_trim", "remove_all"):
            tgt = st.data.get("target")
            if isinstance(tgt, str):
                muts.add(tgt)
            elif isinstance(tgt, list):
                if reg is not None:
                    slot = _resolve_this_slot(tgt, reg, st.line)
                    if slot is not None:
                        muts.add(slot[0])
                    elif state_struct_var and state_struct_type and len(tgt) == 1 and tgt[0].kind == "ref":
                        fsym = reg.resolve_tok(tgt[0], st.line, required=False)
                        if fsym is not None and fsym.field_name and fsym.member_of and fsym.member_of.split(".")[-1] == state_struct_type.split(".")[-1]:
                            muts.add(state_struct_var)
                for t in tgt:
                    if isinstance(t, Tok) and t.kind == "var":
                        muts.add(t.val)
                        break
            if k == "set":
                _collect_expr_muts(st.data.get("expr", []), reg, muts)
        elif k == "swap":
            for side in ("a", "b"):
                for t in st.data.get(side, []):
                    if isinstance(t, Tok) and t.kind == "var":
                        muts.add(t.val)
                        break
        elif k == "call_stmt":
            sym: Symbol = st.data["sym"]
            toks: list[Tok] = st.data["toks"]
            vs = [t.val for t in toks if t.kind == "var"]
            if sym.effect == "mut-pos" and vs:
                muts.add(vs[-1])
            elif vs:
                # If `to <target>` appears at the tail of the call (e.g. `<op> <val> to <target>`), mutate `<target>`
                after_to = _toks_after_last_to(toks[1:])
                to_vs = [t.val for t in after_to if t.kind == "var"] if after_to else []
                if len(to_vs) == 1:
                    muts.add(to_vs[0])
                elif sym.effect == "mut-self":
                    muts.add(vs[0])
                elif sym.kind == "state-machine" or sym.effect == "state-machine":
                    muts.update(vs)
                elif len(split_product_type(sym.return_type or "")) >= 2:
                    muts.update(vs)
                else:
                    muts.add(vs[0])
            elif reg is not None:
                for i_t in range(len(toks)):
                    sh = _resolve_this_slot(toks[i_t:], reg, st.line)
                    if sh is not None:
                        muts.add(sh[0])
                        break
        elif k == "let":
            _collect_expr_muts(st.data.get("expr", []), reg, muts)
        elif k == "if":
            muts |= _split_top_vars(st.data["then"], reg, state_struct_var=state_struct_var, state_struct_type=state_struct_type)
            muts |= _split_top_vars(st.data["else"], reg, state_struct_var=state_struct_var, state_struct_type=state_struct_type)
        elif k == "switch":
            for arm in st.data["arms"]:
                muts |= _split_top_vars(arm["body"], reg, state_struct_var=state_struct_var, state_struct_type=state_struct_type)
        elif k == "switch_assign":
            for v in st.data["vars"]:
                muts.add(v)
        elif k in ("while", "foreach", "foreach_map"):
            muts |= _split_top_vars(st.data["body"], reg, state_struct_var=state_struct_var, state_struct_type=state_struct_type)
    return muts


def _toks_after_last_to(toks: list[Tok]) -> list[Tok] | None:
    """Return tokens after the last standalone `to` keyword in `toks`, or `None` if absent."""
    pat = re.compile(r"\bto\b", re.I)
    for idx in range(len(toks) - 1, -1, -1):
        t = toks[idx]
        if t.kind == "text":
            ms = list(pat.finditer(t.val))
            if ms:
                m = ms[-1]
                post = t.val[m.end() :].strip()
                return ([Tok("text", post)] if post else []) + toks[idx + 1 :]
    return None


def _split_at_last_to(toks: list[Tok]) -> tuple[list[Tok], list[Tok]] | None:
    """Split `toks` on the last standalone `to` keyword into `(before, after)`."""
    pat = re.compile(r"\bto\b", re.I)
    for idx in range(len(toks) - 1, -1, -1):
        t = toks[idx]
        if t.kind == "text":
            ms = list(pat.finditer(t.val))
            if ms:
                m = ms[-1]
                pre = t.val[: m.start()].strip().rstrip(",").strip()
                post = t.val[m.end() :].strip()
                lhs = toks[:idx] + ([Tok("text", pre)] if pre else [])
                rhs = ([Tok("text", post)] if post else []) + toks[idx + 1 :]
                return lhs, rhs
    return None


def _collect_expr_muts(expr_toks: list[Tok], reg: SymbolRegistry | None, muts: set[str]) -> None:
    vs = [t.val for t in expr_toks if t.kind == "var"]
    if not vs:
        return
    txt = " ".join(t.val.lower() for t in expr_toks if t.kind in ("text", "ref"))
    if "given" in txt:
        muts.add(vs[-1])
    if "dequeue" in txt or "dequeuing" in txt:
        muts.add(vs[-1])
    if reg is not None:
        for t in expr_toks:
            if t.kind == "ref":
                rsym = reg.resolve_tok(t, 0, required=False)
                if rsym is not None:
                    if rsym.effect == "mut-pos":
                        muts.add(vs[-1])
                    elif rsym.effect == "mut-queue" and len(vs) >= 3:
                        muts.add(vs[0])
                        muts.add(vs[2])
                    elif rsym.effect == "mut-self":
                        muts.add(vs[0])
                    elif len(split_product_type(rsym.return_type or "")) >= 2:
                        muts.update(vs)


def _has_break(stmts: list[Stmt]) -> bool:
    for st in stmts:
        if st.kind == "break":
            return True
        if st.kind == "if" and (_has_break(st.data["then"]) or _has_break(st.data["else"])):
            return True
        if st.kind == "switch" and any(_has_break(arm["body"]) for arm in st.data["arms"]):
            return True
    return False


def _stmts_mention_var(stmts: list[Stmt], var_name: str) -> bool:
    for st in stmts:
        for v in st.data.values():
            if isinstance(v, str) and v == var_name:
                return True
            if isinstance(v, list):
                for item in v:
                    if isinstance(item, Tok) and item.kind == "var" and item.val == var_name:
                        return True
                    if isinstance(item, Stmt) and _stmts_mention_var([item], var_name):
                        return True
            if isinstance(v, tuple):
                if _cond_mentions_var(v, var_name):
                    return True
    return False


def _stmts_call_mut_pos(stmts: list[Stmt], reg: SymbolRegistry) -> bool:
    for st in stmts:
        if st.kind == "call_stmt" and st.data["sym"].effect == "mut-pos":
            return True
        if st.kind == "let":
            for t in st.data.get("expr", []):
                if t.kind == "ref":
                    rs = reg.resolve_tok(t, 0, required=False)
                    if rs is not None and rs.effect == "mut-pos":
                        return True
        if st.kind == "if" and (_stmts_call_mut_pos(st.data["then"], reg) or _stmts_call_mut_pos(st.data["else"], reg)):
            return True
        if st.kind in ("while", "foreach", "foreach_map") and _stmts_call_mut_pos(st.data["body"], reg):
            return True
    return False


def _extract_indexed_elem_from_cond(cond: Any, env: dict[str, str], expr_comp: ExprCompiler, line: int) -> tuple[str, str] | None:
    """If a condition mentions `the (code point|code unit|byte|item) at <pos> within <seq>`, return `(lean_expr, elem_ty)`."""
    if not isinstance(cond, tuple) or len(cond) != 2:
        return None
    tag, val = cond
    if tag in ("and", "or"):
        for sub in val:
            found = _extract_indexed_elem_from_cond(sub, env, expr_comp, line)
            if found is not None:
                return found
        return None
    if tag != "raw":
        return None
    toks: list[Tok] = val
    full_txt = " ".join(t.val.lower() for t in toks if t.kind in ("text", "ref"))
    if "at" in full_txt and "within" in full_txt:
        # Find the two `<var>`s around `at <pos> within <seq>`
        after_at = ExprCompiler._toks_after_re(toks, r"\bat\b")
        pos_toks = ExprCompiler._toks_before_re(after_at, r"\bwithin\b")
        seq_toks = ExprCompiler._toks_after_re(after_at, r"\bwithin\b")
        pos_v = next((t.val for t in pos_toks if t.kind == "var"), None)
        seq_v = next((t.val for t in seq_toks if t.kind == "var"), None)
        if pos_v and seq_v:
            pos_e = expr_comp._var_expr(pos_v, env)
            seq_e = expr_comp._var_expr(seq_v, env)
            seq_ty = expr_comp._var_type(seq_v, env)
            if "code unit" in full_txt and seq_ty == "String":
                return f"((Bikeshed2Lean.utf16CodeUnits {seq_e})[{pos_e}]!)", "UInt16"
            if seq_ty == "String":
                return f"({seq_e}.toList[{pos_e}]!)", "Char"
            sl_map = env_string_like_map(env)
            if seq_ty in sl_map and "code unit" not in full_txt:
                return f"((StringLike.toChars {seq_e})[{pos_e}]!)", sl_map[seq_ty]
            elem_ty = "UInt8" if "byte" in full_txt else ("Char" if "code point" in full_txt else "")
            return f"({seq_e}[{pos_e}]!)", elem_ty
    return None


def _var_appends_code_units(var_name: str, stmts: list[Stmt]) -> bool:
    """Return True if `var_name` is appended with `code unit` (`UInt16`) elements inside `stmts`."""
    for st in stmts:
        if st.kind == "append":
            tgt = st.data.get("target", [])
            if any(isinstance(t, Tok) and t.kind == "var" and t.val == var_name for t in tgt):
                etoks = st.data.get("expr", [])
                etxt = " ".join(t.val.lower() for t in etoks if t.kind in ("text", "ref"))
                if "code unit" in etxt:
                    return True
        if st.kind == "if" and (_var_appends_code_units(var_name, st.data["then"]) or _var_appends_code_units(var_name, st.data["else"])):
            return True
        if st.kind in ("while", "foreach", "foreach_map") and _var_appends_code_units(var_name, st.data["body"]):
            return True
    return False


def _last_mut_pos_skip_in_stmts(stmts: list[Stmt], reg: SymbolRegistry) -> tuple[str, str, str] | None:
    """If `stmts` ends with a void `mut-pos` call having `collect_while_skip`, return `(skip_pred, seq_var, pos_var)`."""
    if not stmts:
        return None
    last = stmts[-1]
    if last.kind != "call_stmt":
        return None
    sym: Symbol = last.data["sym"]
    if not (sym.effect == "mut-pos" and sym.unit_meta and sym.unit_meta.get("collect_while_skip")):
        return None
    vs = [t.val for t in last.data["toks"] if t.kind == "var"]
    if len(vs) < 2:
        return None
    return str(sym.unit_meta["collect_while_skip"]), vs[-2], vs[-1]


def try_lower_collect_while(
    fn_name: str,
    params: list[ParamSpec],
    ret_ty: str,
    stmts: list[Stmt],
    sym: Symbol,
    reg: SymbolRegistry,
    source: str,
    line: int,
) -> list[str] | None:
    """Lower canonical `mut-pos` collector (`let res := ""/[]; while pos < len && pred: append elem; pos += 1; return res`)
    to `Bikeshed2Lean.collectWhile` with a `@[simp]` `_snd` lemma for zero-warning caller termination proofs."""
    if len(stmts) != 3:
        return None
    s_let, s_while, s_ret = stmts
    if s_let.kind != "let" or s_while.kind != "while" or s_ret.kind != "return":
        return None
    if len(s_let.data.get("vars", [])) != 1:
        return None
    res_v = s_let.data["vars"][0]
    let_txt = " ".join(t.val.lower() for t in s_let.data["expr"] if t.kind in ("text", "ref"))
    if "empty" not in let_txt:
        return None
    ret_toks = s_ret.data.get("expr") or []
    if not (len(ret_toks) == 1 and ret_toks[0].kind == "var" and ret_toks[0].val == res_v):
        return None
    wbody: list[Stmt] = s_while.data["body"]
    if len(wbody) != 2 or wbody[0].kind != "append" or wbody[1].kind != "inc":
        return None
    if not any(isinstance(t, Tok) and t.kind == "var" and t.val == res_v for t in wbody[0].data.get("target", [])):
        return None

    exp_params = [p for p in params if not (p.implicit or p.instance)]
    if len(exp_params) < 2:
        return None
    pos_p = exp_params[-1]
    seq_p = exp_params[-2]
    sl_map, _ = extract_text_typeclasses(params)
    if seq_p.type not in ("String", "List Char", "List UInt8") and seq_p.type not in sl_map:
        return None

    # Extract element predicate from the `while` condition (`... and <elem> meets <cond_var> / is a <set-ref>`)
    cond = s_while.data["cond"]
    if isinstance(cond, tuple) and cond[0] == "and" and len(cond[1]) == 2:
        c1_raw, c2_raw = cond[1]
        if not (isinstance(c1_raw, tuple) and c1_raw[0] == "raw" and isinstance(c2_raw, tuple) and c2_raw[0] == "raw"):
            return None
        c1_toks, c2_toks = c1_raw[1], c2_raw[1]
    elif isinstance(cond, tuple) and cond[0] == "raw":
        ec_tmp = ExprCompiler(reg, source)
        parts = ec_tmp._split_top_conj_disj(cond[1], "and")
        if len(parts) != 2:
            return None
        c1_toks, c2_toks = parts[0], parts[1]
    else:
        return None
    c1_txt = " ".join(t.val.lower() for t in c1_toks if t.kind in ("text", "ref"))
    if "past the end" not in c1_txt:
        return None
    c2_txt = " ".join(t.val.lower() for t in c2_toks if t.kind in ("text", "ref"))

    pred_expr: str | None = None
    fixed_pred = False
    # Case 1: predicate parameter (`meets the condition <var>` / `satisfies <var>`)
    cond_param = next((p for p in exp_params[:-2] if "→ Bool" in p.type or "-> Bool" in p.type), None)
    if cond_param is not None and any(t.kind == "var" and sanitize_ident(t.val) == cond_param.name for t in c2_toks):
        pred_expr = cond_param.name
    else:
        # Case 2: fixed set/predicate `<ref>` in `c2_toks` (after `within <seq>`)
        after_within = ExprCompiler._toks_after_re(c2_toks, r"\bwithin\b") or c2_toks
        for t in after_within:
            if t.kind == "ref":
                rs = reg.resolve_tok(t, line, required=False)
                if rs is not None and rs.kind in ("set", "set-family", "predicate"):
                    pfn = reg.ref_for_lean(rs)
                    neg = bool(re.search(r"\bis\s+not\b", c2_txt))
                    pred_expr = f"(fun char => !({pfn} char))" if neg else pfn
                    fixed_pred = True
                    break
    if pred_expr is None:
        return None

    sl_map, _ = extract_text_typeclasses(params)
    seq_is_sl = seq_p.type in sl_map
    seq_list_e = (
        f"(StringLike.toChars {seq_p.name})"
        if seq_is_sl
        else (f"{seq_p.name}.toList" if seq_p.type == "String" else seq_p.name)
    )
    binders = " ".join(p.to_lean_binder() for p in params)
    arg_names = " ".join(p.name for p in exp_params)
    full_ret = f"{ret_ty} × Nat" if ret_ty not in ("", "Unit") else "Nat"

    sym.unit_meta = {
        "collect_while": True,
        "seq_is_string": (seq_p.type == "String"),
        "seq_is_string_like": seq_is_sl,
        **({"fixed_pred": pred_expr} if fixed_pred else {}),
    }

    out = [
        f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
        f"def {fn_name} {binders} : {full_ret} :=",
    ]
    if ret_ty == "String":
        out.append(f"  let collected := Bikeshed2Lean.collectWhile ({pred_expr}) {seq_list_e} {pos_p.name}")
        out.append("  (String.ofList collected.1, collected.2)")
    elif ret_ty in sl_map:
        out.append(f"  let collected := Bikeshed2Lean.collectWhile ({pred_expr}) {seq_list_e} {pos_p.name}")
        out.append("  (StringLike.ofChars collected.1, collected.2)")
    else:
        out.append(f"  Bikeshed2Lean.collectWhile ({pred_expr}) {seq_list_e} {pos_p.name}")
    out.append("")
    out.append(f"@[simp] theorem {fn_name}_snd {binders} :")
    out.append(f"    ({fn_name} {arg_names}).2 = (Bikeshed2Lean.collectWhile ({pred_expr}) {seq_list_e} {pos_p.name}).2 := rfl")
    return out


def _cond_mentions_var(cond: Any, var_name: str) -> bool:
    if isinstance(cond, tuple) and len(cond) == 2:
        tag, val = cond
        if tag == "raw":
            return any(isinstance(t, Tok) and t.kind == "var" and t.val == var_name for t in val)
        if tag in ("and", "or"):
            return any(_cond_mentions_var(sub, var_name) for sub in val)
    return False


def format_def_body(header: str, body_lines: list[str], indent: str = "  ") -> list[str]:
    """Attach `Id.run do` onto the `:=` header line when present to avoid a redundant indent level."""
    if body_lines and body_lines[0] == "Id.run do":
        return [f"{header} Id.run do"] + [
            indent + (ln[2:] if ln.startswith("  ") else ln) for ln in body_lines[1:]
        ]
    return [header] + [indent + ln for ln in body_lines]


@dataclass(frozen=True)
class _PureCtx:
    """Compilation context threaded through pure / `Id.run do` statement sequences."""

    in_do: bool = False
    in_for_loop: bool = False
    is_subblock: bool = False
    scope_muts: frozenset[str] = frozenset()
    active_muts: frozenset[str] = frozenset()
    term_vars: frozenset[str] = frozenset()
    in_loop_ret: str | None = None
    loop_state_vars: list[str] | None = None


@dataclass(frozen=True)
class _ParseCtx:
    """Compilation context threaded through monadic `ParseM` statement sequences."""

    in_loop_ret: str | None = None
    loop_state_vars: list[str] | None = None
    end_return_vars: list[str] | None = None
    end_subtype_proof: bool = False


class ImperativeCompiler:
    """Compiles a `list[Stmt]` AST into total Lean 4 code (`pure`, `option`, `except`, `parse`, `mut-pos`, `mut-self`, `state-machine`)."""

    def __init__(
        self,
        reg: SymbolRegistry,
        expr_comp: ExprCompiler,
        source: str,
        *,
        effect: str = "pure",
        ret_type: str = "Unit",
        error_type: str | None = None,
        mut_pos_var: str | None = None,
        mut_self_var: str | None = None,
        mut_self_type: str | None = None,
        non_ctx_params: list[ParamSpec] | None = None,
        proof_params: list[ParamSpec] | None = None,
        env_field_names: set[str] | None = None,
        env_field_types: dict[str, str] | None = None,
        use_ssa_env: bool = False,
        env_type_name: str | None = None,
        primary_env_field: str | None = None,
        state_struct_var: str | None = None,
        state_struct_type: str | None = None,
    ) -> None:
        self.reg = reg
        self.expr = expr_comp
        self.source = source
        self.effect = effect
        self.ret_type = ret_type
        self.error_type = error_type
        self.mut_pos_var = mut_pos_var
        self.mut_self_var = mut_self_var
        self.mut_self_type = mut_self_type
        self.non_ctx_params = list(non_ctx_params or [])
        self.proof_params = list(proof_params or [])
        self.env_field_names = set(env_field_names or ())
        self.env_field_types = dict(env_field_types or {})
        self.use_ssa_env = use_ssa_env
        self.env_type_name = env_type_name
        self.primary_env_field = primary_env_field
        self.state_struct_var = state_struct_var
        self.state_struct_type = state_struct_type
        self._while_depth: int = 0
        self._while_counts: dict[int, int] = {}
        self._while_rec: tuple[str, list[str], bool, str] | None = None  # (loop_fn, mut_vars, direct_ret, ret_ty)
        self._while_skip_inv: tuple[str, str, str, str] | None = None  # (skip_pred, seq_list_e, pos_var, inv_name)
        self._while_bound_inv: tuple[str, int, str] | None = None  # (var_name, bound, hyp_name)
        self._in_step_foreach: bool = False

    def _alloc_loop_name(self) -> str:
        """Pick a descriptive `let rec` loop name (`loop`, `innerLoop`, `nestedLoop`, numbered only on siblings)."""
        d = self._while_depth
        cnt = self._while_counts.get(d, 0) + 1
        self._while_counts[d] = cnt
        base = "loop" if d == 0 else ("innerLoop" if d == 1 else "nestedLoop")
        return base if cnt == 1 else f"{base}{cnt}"

    @staticmethod
    def _pick_branch_cond_name(env: dict[str, str], *, extra_used: str | None = None) -> str:
        """Pick a non-colliding dependent `if` proof name (`branchCondition`, `innerBranchCondition`, ...)."""
        active = [v for k, v in env.items() if k.startswith(("_refined_hyp_", "_nonempty_hyp_", "_char_excl_hyp_"))]
        if extra_used:
            active.append(extra_used)
        if not any(re.search(r"\bbranchCondition\b", v) for v in active):
            return "branchCondition"
        if not any(re.search(r"\binnerBranchCondition\b", v) for v in active):
            return "innerBranchCondition"
        idx = 2
        while any(re.search(rf"\bbranchCondition{idx}\b", v) for v in active):
            idx += 1
        return f"branchCondition{idx}"

    @staticmethod
    def _branches_need_cond_proof(h_if: str, lines: list[str]) -> bool:
        """Return True iff branch lines reference `h_if` or run a tactic that inspects ambient hypotheses."""
        joined = "\n".join(lines)
        if re.search(rf"\b{re.escape(h_if)}\b", joined):
            return True
        return bool(re.search(r"\b(?:simp_all|omega|False\.elim|dup_prop_hyps)\b", joined))

    @property
    def is_monadic(self) -> bool:
        return self.effect in ("parse", "state-machine")

    @property
    def mut_self_returns_pair(self) -> bool:
        if self.effect != "mut-self" or not self.mut_self_var:
            return False
        rt = self.ret_type.strip()
        st = (self.mut_self_type or "").strip()
        if not rt or rt == "Unit" or not st or rt == st:
            return False
        parts = split_product_type(rt)
        if len(parts) >= 2 and parts[-1].strip().strip("()") == st.strip("()"):
            return False
        return True

    @staticmethod
    def _strip_balanced_parens(ty: str) -> str:
        s = ty.strip()
        while s.startswith("(") and s.endswith(")"):
            depth = 0
            wraps_all = True
            for i, ch in enumerate(s):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0 and i < len(s) - 1:
                        wraps_all = False
                        break
            if not wraps_all:
                break
            s = s[1:-1].strip()
        return s

    @classmethod
    def _is_indexed_pred_type(cls, ty: str) -> bool:
        """Return True when `ty` is a 2-argument `(Nat → α → Bool)` index-and-item predicate type."""
        s = cls._strip_balanced_parens(ty)
        parts: list[str] = []
        depth = 0
        start = 0
        i = 0
        n = len(s)
        while i < n:
            ch = s[i]
            if ch in "({[":
                depth += 1
                i += 1
            elif ch in ")}]":
                depth = max(0, depth - 1)
                i += 1
            elif depth == 0 and ch == "→":
                parts.append(s[start:i].strip())
                i += 1
                start = i
            elif depth == 0 and s[i : i + 2] == "->":
                parts.append(s[start:i].strip())
                i += 2
                start = i
            else:
                i += 1
        parts.append(s[start:].strip())
        return len(parts) == 3 and parts[0] == "Nat" and parts[2] == "Bool" and bool(parts[1])

    def _resolve_list_append_fn(self, sym: Symbol | None, tgt_ty: str, env: dict[str, str]) -> str | None:
        """Return Lean callee name if `sym` is a 2-explicit-param list algorithm and `tgt_ty` is not text or nominal `SeqLike`."""
        if sym is None or sym.kind != "algorithm":
            return None
        exp_ps = [p for p in sym.params if not p.implicit and not p.instance and not is_proof_param(p)]
        if len(exp_ps) != 2:
            return None
        if tgt_ty == "String" or is_string_like_type(tgt_ty, env):
            return None
        tgt_ref = self.reg.find_refined_type(tgt_ty) if tgt_ty else None
        if tgt_ref is not None and (tgt_ref.refined_base or "String") == "String":
            return None
        if seq_like_elem_type(tgt_ty, self.reg) is not None:
            return None
        return self.expr._fn_name_for(sym)

    def _compile_remove_last_rhs(self, ve: str, v_ty: str, sym: Symbol | None, env: dict[str, str]) -> str:
        """Compile `remove <var>'s last item` via a resolved 2-arg indexed `mut-self` removal algorithm when available."""
        if sym is not None and sym.kind == "algorithm" and sym.effect == "mut-self":
            exp_ps = [p for p in sym.params if not p.implicit and not p.instance and not is_proof_param(p)]
            if (
                len(exp_ps) == 2
                and self._is_indexed_pred_type(exp_ps[1].type)
                and self._resolve_list_append_fn(sym, v_ty, env) is not None
            ):
                fn = self.expr._fn_name_for(sym)
                call = f"({fn} {ve} (fun idx _ => idx == {ve}.length - 1))"
                ret_s = sym.return_type.strip()
                self_ty = exp_ps[0].type.strip()
                if "×" in ret_s or (ret_s not in ("", "Unit", self_ty)):
                    return f"{call}.2"
                return call
        return f"{ve}.dropLast"

    def _is_mut_self_var(self, var_name: str) -> bool:
        return (
            self.effect == "mut-self"
            and self.mut_self_var is not None
            and sanitize_ident(var_name) == sanitize_ident(self.mut_self_var)
        )

    def _is_mut_pos_var(self, var_name: str) -> bool:
        return (
            self.effect == "mut-pos"
            and self.mut_pos_var is not None
            and sanitize_ident(var_name) == sanitize_ident(self.mut_pos_var)
        )

    @staticmethod
    def _lookup_env_var(env: dict[str, str], var_name: str) -> str:
        """Look up `var_name` in `env`, preferring a mutated raw `<var>` key when `var_name` is sanitized (e.g. `set_` vs `set`)."""
        san = sanitize_ident(var_name)
        for k, v in env.items():
            if not k.startswith("_") and k != var_name and sanitize_ident(k) == san:
                return v
        return env.get(var_name, san)

    def _self_pair_default(self, env: dict[str, str]) -> str | None:
        """For void-fallthrough functions returning `T × List Err` or `T` where first non-context param has type `T`, return the updated self value."""
        if not self.non_ctx_params:
            return None
        first_p = self.non_ctx_params[0]
        if " × List " in self.ret_type:
            lhs_ty = self.ret_type.split(" × ", 1)[0].strip()
            if first_p.type == lhs_ty:
                self_e = self._lookup_env_var(env, first_p.name)
                errs_e = env.get("_last_errors", "[]")
                return f"({self_e}, {errs_e})"
        elif self.ret_type and first_p.type == self.ret_type.strip():
            return self._lookup_env_var(env, first_p.name)
        return None

    @staticmethod
    def _is_top_level_tuple_expr(expr: str, expected_arity: int) -> bool:
        s = expr.strip()
        if not (s.startswith("(") and s.endswith(")")):
            return False
        depth = 0
        commas = 0
        for i, ch in enumerate(s):
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    return False
            elif ch == "," and depth == 1:
                commas += 1
        return commas + 1 == expected_arity

    def _match_trailing_return_slots(self, slot_types: list[str], env: dict[str, str]) -> list[str] | None:
        """Match trailing product return slots `T_1..T_k` against in-scope params / state struct by type."""
        cands: list[tuple[str, str]] = []
        seen: set[str] = set()
        for p in self.non_ctx_params:
            if p.name not in seen:
                cands.append((p.name, p.type))
                seen.add(p.name)
        if self.state_struct_var and self.state_struct_var not in seen:
            cands.append((self.state_struct_var, self.state_struct_type or env.get(f"_ty_{self.state_struct_var}", "")))
            seen.add(self.state_struct_var)
        used: set[str] = set()
        matched: list[str] = []
        for slot_ty in slot_types:
            st_clean = slot_ty.strip()
            hit: str | None = None
            for nm, pty in cands:
                if nm in used or not pty:
                    continue
                if pty.strip() == st_clean or pty.strip().split(".")[-1] == st_clean.split(".")[-1]:
                    hit = nm
                    break
            if hit is None:
                return None
            used.add(hit)
            matched.append(env.get(hit, sanitize_ident(hit)))
        return matched

    def _wrap_return(self, val_expr: str | None, env: dict[str, str], *, expr_toks: list[Tok] | None = None, line: int = 0) -> str:
        ret_parts = split_product_type(self.ret_type) if self.ret_type else []
        assemble_prod = (
            val_expr is not None
            and len(ret_parts) >= 2
            and self.effect not in ("mut-pos", "state-machine", "parse")
            and not self._is_top_level_tuple_expr(val_expr, len(ret_parts))
        )
        eff_ret_ty = ret_parts[0] if assemble_prod else self.ret_type
        if val_expr is not None:
            if expr_toks is not None and eff_ret_ty and eff_ret_ty not in ("Unit", ""):
                src_ty_chk = self.expr._infer_toks_type(expr_toks, env, line) or self._infer_expr_type(expr_toks, env, None)
                if assemble_prod and src_ty_chk and "×" in src_ty_chk:
                    assemble_prod = False
                    eff_ret_ty = self.ret_type
                dst_ref = self.reg.find_refined_type(eff_ret_ty)
                if dst_ref is not None and (dst_ref.refined_base or "String") == "String":
                    src_ty = src_ty_chk
                    if src_ty.split(".")[-1] != dst_ref.refined_type:
                        src_ref = self.reg.find_refined_type(src_ty)
                        base_e = f"({val_expr}).val" if src_ref is not None else val_expr
                        all_proof = next((hp for hp in self.proof_params if ".all " in hp.type), None)
                        if all_proof is not None:
                            hp = all_proof
                            callees: list[str] = []
                            for t in expr_toks:
                                if t.kind == "ref":
                                    cs = self.reg.resolve_tok(t, line, required=False)
                                    if cs is not None and cs.spec == self.reg.current_spec and cs.kind == "algorithm":
                                        if cs.local_name not in callees:
                                            callees.append(cs.local_name)
                            pred_roots = self.reg.extract_local_pred_names(hp.type) + [self.reg.ref_for_lean(dst_ref)]
                            _, full_preds = _refinement_simp_items(self.reg, pred_roots)
                            simp_items: list[str] = callees + full_preds
                            simp_items.extend(
                                [
                                    "String.toList_ofList",
                                    "List.all_eq_true",
                                    "List.mem_map",
                                    "Bikeshed2Lean.uint8_le_iff_toNat",
                                    "Bool.and_eq_true",
                                    "decide_eq_true_eq",
                                ]
                            )
                            val_expr = (
                                f"⟨{base_e}, by "
                                f"simp only [{', '.join(simp_items)}] at {hp.name} ⊢; "
                                f"rintro _ ⟨byte, byteMem, rfl⟩; "
                                f"rw [Bikeshed2Lean.char_ofNat_uint8_toNat]; "
                                f"have byteValid := {hp.name} byte byteMem; "
                                f"simp at byteValid; omega⟩"
                            )
                        else:
                            val_expr = _coerce_rhs_to_type(val_expr, expr_toks, eff_ret_ty, env, self.expr, line)
                else:
                    val_expr = _coerce_rhs_to_type(val_expr, expr_toks, eff_ret_ty, env, self.expr, line)
            if assemble_prod:
                trailing = self._match_trailing_return_slots(ret_parts[1:], env)
                if trailing is not None:
                    val_expr = "(" + ", ".join([val_expr] + trailing) + ")"
        if self.effect == "option":
            if val_expr is None:
                return "some ()"
            return f"some ({val_expr})"
        if self.effect == "except":
            if val_expr is None:
                pair = self._self_pair_default(env)
                return f"Except.ok {pair}" if pair else "Except.ok ()"
            return f"Except.ok ({val_expr})"
        if self.effect == "parse":
            if val_expr is None:
                return "pure ()"
            return f"pure ({val_expr})"
        if self.effect == "state-machine":
            return "Bikeshed2Lean.finish"
        if self.effect == "mut-pos":
            assert self.mut_pos_var is not None
            pos_e = self._lookup_env_var(env, self.mut_pos_var)
            if val_expr is None:
                return pos_e
            return f"({val_expr}, {pos_e})"
        if self.effect == "mut-self":
            assert self.mut_self_var is not None
            self_e = self._lookup_env_var(env, self.mut_self_var)
            if val_expr is not None:
                if self.mut_self_returns_pair:
                    return f"({val_expr}, {self_e})"
                return val_expr
            return self_e
        if val_expr is None:
            pair = self._self_pair_default(env)
            if pair is not None:
                return pair
            return "()"
        return val_expr

    def _wrap_failure(self, env: dict[str, str] | None = None) -> str:
        if self.effect == "option":
            return "none"
        if self.effect == "except":
            if env and "_last_errors" in env:
                return f"Except.error {env['_last_errors']}"
            if self.error_type and self.error_type.startswith("List "):
                return "Except.error []"
            if self.error_type and self.error_type != "Unit":
                return "Except.error default"
            return "Except.error ()"
        if self.effect in ("parse", "state-machine"):
            return "Bikeshed2Lean.MonadParse.fail"
        raise CompileError(f"`return failure` is not supported in effect='{self.effect}'.", source=self.source)

    def _full_ret_type(self) -> str:
        if self.effect == "option":
            ret_s = f"({self.ret_type})" if " " in self.ret_type else self.ret_type
            return f"Option {ret_s}"
        if self.effect == "except":
            err = self.error_type or "Unit"
            err_s = f"({err})" if " " in err else err
            ret_s = f"({self.ret_type})" if " " in self.ret_type else self.ret_type
            return f"Except {err_s} {ret_s}"
        if self.effect == "mut-pos":
            if self.ret_type in ("", "Unit"):
                return "Nat"
            return f"{self.ret_type} × Nat"
        if self.mut_self_returns_pair:
            assert self.mut_self_type is not None
            rt = self.ret_type.strip()
            st = self.mut_self_type.strip()
            val_s = f"({rt})" if " " in rt else rt
            self_s = f"({st})" if " " in st else st
            return f"{val_s} × {self_s}"
        return self.ret_type

    def _should_use_id_run_do(
        self,
        stmts: list[Stmt],
        *,
        falls_through_end: bool = False,
        term_vars: frozenset[str] = frozenset(),
    ) -> bool:
        """Return True iff `stmts` has native `for` loops or non-trivial branching that benefits from `Id.run do`."""
        if not stmts:
            return False
        exit_kinds = ("return", "return_failure", "throw", "break", "continue")

        def san_muts(sub: list[Stmt]) -> set[str]:
            return {
                sanitize_ident(v)
                for v in _split_top_vars(
                    sub,
                    self.reg,
                    state_struct_var=self.state_struct_var,
                    state_struct_type=self.state_struct_type,
                )
            }

        def needs_do(seq: list[Stmt], end_falls: bool) -> bool:
            for idx, st in enumerate(seq):
                k = st.kind
                after = seq[idx + 1 :]
                has_cont = bool(after) or end_falls
                if k == "foreach":
                    fbody: list[Stmt] = st.data["body"]
                    if not _has_skip_or_lookahead(fbody) and not (term_vars and (san_muts(fbody) & term_vars)):
                        return True
                elif k == "foreach_map":
                    fbody = st.data["body"]
                    if not (term_vars and (san_muts(fbody) & term_vars)):
                        return True
                elif k == "if":
                    then_b: list[Stmt] = st.data["then"]
                    else_b: list[Stmt] = st.data["else"]
                    # Simple terminal two-exit choice (`if c then <exit> else <exit>` or `if c then <exit>; <exit>`)
                    if not has_cont and else_b:
                        if needs_do(then_b, False) or needs_do(else_b, False):
                            return True
                        continue
                    if (
                        not else_b
                        and len(then_b) == 1
                        and then_b[0].kind in exit_kinds
                        and (
                            (not end_falls and len(after) == 1 and after[0].kind in exit_kinds)
                            or (end_falls and not after)
                        )
                    ):
                        continue
                    # Trailing `if` inside a `while` loop mutating a `termination_by` var must remain CPS anyway
                    if not else_b and not after and end_falls and term_vars:
                        if san_muts(then_b) & term_vars:
                            if needs_do(then_b, True):
                                return True
                            continue
                    return True
                elif k == "switch":
                    if has_cont:
                        return True
                    if any(needs_do(arm["body"], False) for arm in st.data["arms"]):
                        return True
            return False

        return needs_do(stmts, falls_through_end)

    def _find_do_mut_vars(
        self,
        stmts: list[Stmt],
        env: dict[str, str],
        *,
        exclude_vars: frozenset[str] = frozenset(),
        falls_through_end: bool = False,
    ) -> set[str]:
        """Find sanitized Lean variable names in `env` or declared at top level of `stmts` that require `let mut`."""
        declared: set[str] = {sanitize_ident(k) for k in env if not k.startswith("_")}
        for k, val in env.items():
            if not k.startswith("_") and re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", val):
                declared.add(val)
        aliases: dict[str, str] = {}
        for k, val in env.items():
            if k.startswith("_alias_") and ":" in val:
                aliases[sanitize_ident(k[len("_alias_") :])] = sanitize_ident(val.split(":", 1)[0])
            elif k.startswith("_var_alias_"):
                aliases[sanitize_ident(k[len("_var_alias_") :])] = sanitize_ident(val)

        excl = {sanitize_ident(v) for v in exclude_vars}
        muts: set[str] = set()

        def record_let_alias(st: Stmt) -> None:
            vs: list[str] = st.data.get("vars", [])
            if len(vs) != 1:
                return
            v0 = sanitize_ident(vs[0])
            etoks: list[Tok] = st.data.get("expr", [])
            slot_alias = _resolve_this_slot(etoks, self.reg, st.line)
            if slot_alias is not None and not slot_alias[1]:
                aliases[v0] = sanitize_ident(slot_alias[0])
            elif (
                len(etoks) >= 3
                and etoks[0].kind == "var"
                and etoks[1].kind == "text"
                and etoks[1].val.lstrip().startswith("'s")
                and etoks[2].kind == "ref"
            ):
                fsym = self.reg.resolve_tok(etoks[2], st.line, required=False)
                if fsym is not None and fsym.field_name:
                    aliases[v0] = sanitize_ident(etoks[0].val)

        def block_muts(sub: list[Stmt]) -> set[str]:
            return {
                sanitize_ident(v)
                for v in _split_top_vars(
                    sub,
                    self.reg,
                    state_struct_var=self.state_struct_var,
                    state_struct_type=self.state_struct_type,
                )
            }

        def scan(seq: list[Stmt], visible: set[str], end_falls_through: bool) -> None:
            cur_visible = set(visible)
            for idx, st in enumerate(seq):
                k = st.kind
                has_cont = (idx < len(seq) - 1) or end_falls_through
                if k == "let":
                    record_let_alias(st)
                    for v in st.data.get("vars", []):
                        cur_visible.add(sanitize_ident(v))
                elif k == "switch_assign":
                    for v in st.data.get("vars", []):
                        cur_visible.add(sanitize_ident(v))
                elif k == "foreach":
                    body: list[Stmt] = st.data["body"]
                    if not _has_skip_or_lookahead(body):
                        lv = sanitize_ident(st.data["var"])
                        bmuts = block_muts(body)
                        if not (bmuts & excl):
                            muts.update(v for v in bmuts if v in cur_visible and v != lv)
                elif k == "foreach_map":
                    body = st.data["body"]
                    kv, vv = sanitize_ident(st.data["key_var"]), sanitize_ident(st.data["val_var"])
                    bmuts = block_muts(body)
                    if not (bmuts & excl):
                        muts.update(v for v in bmuts if v in cur_visible and v not in (kv, vv))
                elif k == "if":
                    for arm in (st.data["then"], st.data["else"]):
                        if not arm:
                            continue
                        arm_falls = has_cont and not self._always_exits(arm)
                        if arm_falls:
                            muts.update(v for v in block_muts(arm) if v in cur_visible)
                        scan(arm, cur_visible, arm_falls)
                elif k == "switch":
                    for arm_d in st.data["arms"]:
                        arm = arm_d["body"]
                        if not arm:
                            continue
                        arm_falls = has_cont and not self._always_exits(arm)
                        if arm_falls:
                            muts.update(v for v in block_muts(arm) if v in cur_visible)
                        scan(arm, cur_visible, arm_falls)

        scan(stmts, declared, falls_through_end)

        # Propagate alias writebacks (`alias` mutated -> backing `obj` / `slot` must also be mutable).
        changed = True
        while changed:
            changed = False
            for a_var, target_var in aliases.items():
                if a_var in muts and target_var not in muts:
                    muts.add(target_var)
                    changed = True

        return {v for v in muts if v not in excl}

    def _emit_assign(
        self,
        raw_var: str,
        lean_v: str,
        rhs: str,
        ctx: _PureCtx,
        lines: list[str],
        *,
        ty_ann: str = "",
        force_let: bool = False,
    ) -> _PureCtx:
        """Emit `x := rhs`, `let mut x := rhs`, or `let x := rhs` according to `_PureCtx`."""
        if ctx.in_do and not force_let:
            if lean_v in ctx.active_muts:
                lines.append(f"{lean_v} := {rhs}")
                return ctx
            if lean_v in ctx.scope_muts or sanitize_ident(raw_var) in ctx.scope_muts:
                lines.append(f"let mut {lean_v}{ty_ann} := {rhs}")
                return replace(ctx, active_muts=ctx.active_muts | {lean_v})
        lines.append(f"let {lean_v}{ty_ann} := {rhs}")
        return ctx

    def _emit_tuple_assign(
        self,
        slots: list[tuple[str | None, str]],
        rhs_e: str,
        ctx: _PureCtx,
        lines: list[str],
    ) -> _PureCtx:
        """Emit tuple destructuring into a mix of new `let`/`let mut` bindings and active `let mut` vars."""
        if not ctx.in_do:
            pats = [lv if raw is not None else "_" for raw, lv in slots]
            lines.append(f"let ({', '.join(pats)}) := {rhs_e}")
            return ctx
        non_wild = [(raw, lv) for raw, lv in slots if raw is not None]
        if non_wild and all(lv in ctx.active_muts for _, lv in non_wild):
            pats = [lv if raw is not None else "_" for raw, lv in slots]
            lines.append(f"({', '.join(pats)}) := {rhs_e}")
            return ctx
        pats = []
        post_assigns: list[tuple[str, str]] = []
        new_muts: list[str] = []
        for raw, lv in slots:
            if raw is None:
                pats.append("_")
            elif lv in ctx.active_muts:
                tmp = f"next{lv[0].upper()}{lv[1:]}"
                pats.append(tmp)
                post_assigns.append((lv, tmp))
            else:
                pats.append(lv)
                if lv in ctx.scope_muts or sanitize_ident(raw) in ctx.scope_muts:
                    new_muts.append(lv)
        lines.append(f"let ({', '.join(pats)}) := {rhs_e}")
        for lv, tmp in post_assigns:
            lines.append(f"{lv} := {tmp}")
        new_active = set(ctx.active_muts)
        for lv in new_muts:
            lines.append(f"let mut {lv} := {lv}")
            new_active.add(lv)
        return replace(ctx, active_muts=frozenset(new_active))

    def _invalidate_mutated_env(self, env: dict[str, str], mutated_vars: set[str]) -> dict[str, str]:
        """Invalidate tracked struct-field values and direct invariant hyps for vars mutated in a branch/loop."""
        if not mutated_vars:
            return dict(env)
        env2 = dict(env)
        for v in mutated_vars:
            sv = sanitize_ident(v)
            env2[f"_inv_stale_{sv}"] = "1"
            prefix = f"_field_val_{sv}_"
            for k in [key for key in env2 if key.startswith(prefix)]:
                env2.pop(k, None)
        return env2

    def _emit_if_else_lines(
        self,
        if_hdr: str,
        t_lines: list[str],
        e_lines: list[str] | None,
        *,
        is_else_if_stmt: bool = False,
        do_kw: str = "",
    ) -> list[str]:
        """Format `if ... then ... [else [if] ...]` with clean `else if` collapsing."""
        out = [if_hdr]
        out.extend("  " + ln for ln in (t_lines or ["pure ()"]))
        if e_lines is None:
            return out
        if is_else_if_stmt and e_lines and e_lines[0].startswith("if "):
            out.append("else " + e_lines[0])
            out.extend(e_lines[1:])
        else:
            out.append(f"else{do_kw}")
            out.extend("  " + ln for ln in (e_lines or ["pure ()"]))
        return out

    def _compile_append_rhs(
        self,
        tgt_e: str,
        tgt_ty: str,
        val_e: str,
        expr_toks: list[Tok],
        sym: Symbol | None,
        env: dict[str, str],
        line: int,
        *,
        is_prepend: bool,
    ) -> str:
        """Compile the updated RHS expression for `Append`/`Prepend` (shared across pure and `ParseM`)."""
        sl_map = env_string_like_map(env)
        tgt_is_sl = tgt_ty in sl_map
        tgt_ref = self.reg.find_refined_type(tgt_ty) if tgt_ty else None
        if tgt_ref is not None and (tgt_ref.refined_base or "String") == "String":
            return self._compile_refined_append(tgt_e, val_e, expr_toks, tgt_ref, env, line, is_prepend=is_prepend)
        if (list_fn := self._resolve_list_append_fn(sym, tgt_ty, env)) is not None:
            if self.effect == "parse":
                return f"({list_fn} {tgt_e} ({val_e}))"
            return f"{list_fn} {tgt_e} {val_e}"
        if tgt_ty == "String" or tgt_is_sl:
            elem_ty_exp = sl_map[tgt_ty] if tgt_is_sl else "Char"
            val_is_char = len(expr_toks) == 1 and expr_toks[0].kind == "cp"
            if not val_is_char and len(expr_toks) == 1 and expr_toks[0].kind == "var":
                val_is_char = env.get(f"_ty_{expr_toks[0].val}", "") == elem_ty_exp
            if not val_is_char and any(t.kind in ("text", "ref") and ("code point" in t.val.lower() or "code unit" in t.val.lower()) for t in expr_toks):
                val_is_char = True
            if not val_is_char and env.get("_ty__that_elem") == elem_ty_exp and val_e == env.get("_that_elem"):
                val_is_char = True
            if not val_is_char and not tgt_is_sl and self.expr._infer_toks_type(expr_toks, env, line) == "Char":
                val_is_char = True
            if tgt_is_sl:
                if val_is_char:
                    return f"(StringLike.prepend ({val_e}) {tgt_e})" if is_prepend else f"(StringLike.push {tgt_e} ({val_e}))"
                return (
                    f"StringLike.ofChars (StringLike.toChars ({val_e}) ++ StringLike.toChars {tgt_e})"
                    if is_prepend
                    else f"StringLike.ofChars (StringLike.toChars {tgt_e} ++ StringLike.toChars ({val_e}))"
                )
            if val_is_char:
                return f"(String.singleton ({val_e}) ++ {tgt_e})" if is_prepend else f"({tgt_e}.push ({val_e}))"
            return f"(({val_e}) ++ {tgt_e})" if is_prepend else f"({tgt_e} ++ ({val_e}))"
        seq_elem = seq_like_elem_type(tgt_ty, self.reg)
        if seq_elem is not None:
            if uint_of_nat(seq_elem) is not None:
                val_ty = self.expr._infer_toks_type(expr_toks, env, line)
                if val_ty in ("Nat", "Option Nat"):
                    val_e = _coerce_rhs_to_type(val_e, expr_toks, seq_elem, env, self.expr, line)
            return f"(Bikeshed2Lean.SeqLike.prepend ({val_e}) {tgt_e})" if is_prepend else f"(Bikeshed2Lean.SeqLike.push {tgt_e} ({val_e}))"
        elem_ty = list_elem_type(tgt_ty, self.reg)
        if elem_ty and uint_of_nat(elem_ty) is not None:
            val_ty = self.expr._infer_toks_type(expr_toks, env, line)
            if val_ty in ("Nat", "Option Nat"):
                val_e = _coerce_rhs_to_type(val_e, expr_toks, elem_ty, env, self.expr, line)
        return f"(({val_e}) :: {tgt_e})" if is_prepend else f"({tgt_e} ++ [{val_e}])"

    def _compile_mut_op_rhs(self, st: Stmt, env: dict[str, str]) -> tuple[str, str, str]:
        """Compile a collection mutation statement into `(raw_var, new_lean_var, rhs_expr)` (shared across pure and `ParseM`)."""
        k = st.kind
        line = st.line
        if k == "remove_last":
            v = st.data["target"]
            ve = env.get(v, sanitize_ident(v))
            return v, sanitize_ident(v), self._compile_remove_last_rhs(ve, env.get(f"_ty_{v}", ""), st.data.get("sym"), env)
        if k == "remove_first":
            v = st.data["target"]
            ve = env.get(v, sanitize_ident(v))
            n = st.data["n"]
            ty = env.get(f"_ty_{v}", "")
            v_ref = self.reg.find_refined_type(ty) if ty else None
            if v_ref is not None and (v_ref.refined_base or "String") == "String":
                rhs = self._compile_refined_drop(ve, int(n), v_ref)
            elif ty == "String" or is_string_like_type(ty, env):
                rhs = of_chars_expr(f"{to_chars_expr(ve, ty, env)}.drop {n}", ty, env)
            else:
                rhs = f"{ve}.drop {n}"
            return v, sanitize_ident(v), rhs
        if k == "remove_trim":
            v = st.data["target"]
            ve = env.get(v, sanitize_ident(v))
            psym = self.reg.resolve_tok(st.data["refs"][0], line, required=True)
            assert psym is not None
            ty = env.get(f"_ty_{v}", "")
            pfn = self.expr._fn_name_for(psym)
            rhs = (
                of_chars_expr(f"Bikeshed2Lean.trimList {pfn} {to_chars_expr(ve, ty, env)}", ty, env)
                if (ty == "String" or is_string_like_type(ty, env))
                else f"Bikeshed2Lean.trimList {pfn} {ve}"
            )
            return v, sanitize_ident(v), rhs
        if k == "remove_all":
            v = st.data["target"]
            ve = env.get(v, sanitize_ident(v))
            pred_var = st.data.get("pred_var")
            refs = st.data.get("refs", [])
            ty = env.get(f"_ty_{v}", "")
            if pred_var:
                pfn = env.get(pred_var, sanitize_ident(pred_var))
            elif refs:
                psym = self.reg.resolve_tok(refs[0], line, required=True)
                assert psym is not None
                pfn = self.expr._fn_name_for(psym)
            else:
                raise CompileError(f"Missing predicate in Remove all on '{v}'", source=self.source, line=line)
            if ty == "String" or is_string_like_type(ty, env):
                rhs = of_chars_expr(f"{to_chars_expr(ve, ty, env)}.filter (fun char => !({pfn} char))", ty, env)
            elif pred_var and self._is_indexed_pred_type(env.get(f"_ty_{pred_var}", "")):
                rhs = f"Bikeshed2Lean.filterIdx (fun idx item => !({pfn} idx item)) {ve}"
            else:
                rhs = f"{ve}.filter (fun item => !({pfn} item))"
            return v, sanitize_ident(v), rhs
        if k == "empty_list":
            tgt_toks: list[Tok] = st.data["target"]
            slot_hit = _resolve_this_slot(tgt_toks, self.reg, line)
            if slot_hit is not None:
                tgt_toks = [Tok("var", slot_hit[0])] + slot_hit[1]
            if len(tgt_toks) >= 2 and tgt_toks[0].kind == "var" and tgt_toks[1].kind == "text" and tgt_toks[1].val.lstrip().startswith("'s"):
                v = tgt_toks[0].val
                ve = env.get(v, sanitize_ident(v))
                fld_ref = next((t for t in tgt_toks[1:] if t.kind == "ref"), None)
                fld_name = None
                fld_ty = ""
                if fld_ref is not None:
                    fsym = self.reg.resolve_tok(fld_ref, line, required=False)
                    if fsym is not None and fsym.field_name:
                        fld_name = fsym.field_name
                        fld_ty = fsym.type or fsym.return_type
                if fld_name is None:
                    fld_name = sanitize_ident(" ".join(t.val for t in tgt_toks[1:] if t.kind in ("text", "ref")).replace("'s", "").strip())
                empty_e = "[]" if (not fld_ty or fld_ty.startswith("List ")) else f"({{}} : {fld_ty})"
                return v, sanitize_ident(v), f"{{ {ve} with {fld_name} := {empty_e} }}"
            v = next((t.val for t in tgt_toks if t.kind == "var"), "")
            if not v:
                raise CompileError(f"Expected `<var>` in Empty: {tok_str(tgt_toks)}", source=self.source, line=line)
            v_ty = env.get(f"_ty_{v}", "")
            rhs = "[]" if (not v_ty or v_ty.startswith("List ")) else f"({{}} : {v_ty})"
            return v, sanitize_ident(v), rhs
        if k == "swap":
            a_toks: list[Tok] = st.data["a"]
            b_toks: list[Tok] = st.data["b"]
            v = next((t.val for t in a_toks if t.kind == "var"), "")
            if not v:
                raise CompileError(f"Expected `<var>` in Swap: {tok_str(a_toks)}", source=self.source, line=line)
            ve = env.get(v, sanitize_ident(v))
            idx_a = self._extract_bracket_index_expr(a_toks, env, line)
            idx_b = self._extract_bracket_index_expr(b_toks, env, line)
            return v, sanitize_ident(v), f"Bikeshed2Lean.swapAt {ve} ({idx_a}) ({idx_b})"
        if k == "replace_at":
            v = st.data["target"]
            ve = env.get(v, sanitize_ident(v))
            idx_val = int(st.data["index"])
            val_e = self.expr.compile_expr(st.data["val"], env, line)
            ty = env.get(f"_ty_{v}", "")
            rhs = (
                f"String.ofList (Bikeshed2Lean.replaceAt {ve}.toList {idx_val} {val_e})"
                if ty == "String"
                else f"Bikeshed2Lean.replaceAt {ve} {idx_val} {val_e}"
            )
            return v, sanitize_ident(v), rhs
        raise CompileError(f"Unsupported mut op '{k}'", source=self.source, line=line)

    def _compile_seq_iter_info(self, seq_toks: list[Tok], env: dict[str, str], line: int) -> tuple[str, str]:
        """Compile a `for each` sequence expression into `(iter_expr, elem_ty)` (shared across pure and `ParseM`)."""
        seq_e = self.expr.compile_expr(seq_toks, env, line)
        seq_ty = self.expr._infer_toks_type(seq_toks, env, line)
        seq_ref = self.reg.find_refined_type(seq_ty)
        if seq_ty == "String" or (len(seq_toks) == 1 and seq_toks[0].kind == "var" and env.get(f"_ty_{seq_toks[0].val}") == "String"):
            return f"{seq_e}.toList", "Char"
        if seq_ref is not None and (seq_ref.refined_base or "String") == "String":
            return f"{seq_e}.toList", "Char"
        sl_elem = seq_like_elem_type(seq_ty, self.reg)
        if sl_elem is not None:
            return f"Bikeshed2Lean.SeqLike.toList ({seq_e})", sl_elem
        if seq_ty.startswith("List "):
            return seq_e, seq_ty[5:].strip()
        return seq_e, ""

    def compile_body(
        self,
        stmts: list[Stmt],
        init_env: dict[str, str],
        init_types: dict[str, str],
        *,
        in_loop_ret: str | None = None,
        loop_state_vars: list[str] | None = None,
    ) -> list[str]:
        env = dict(init_env)
        for k, ty in init_types.items():
            env[f"_ty_{k}"] = ty
            env[f"_ty_{sanitize_ident(k)}"] = ty
        # Set `_given_value` when a second non-context param exists (WebIDL setter convention)
        if len(self.non_ctx_params) >= 2 and "_given_value" not in env:
            env["_given_value"] = self.non_ctx_params[1].name
        if self.effect == "parse":
            return self._compile_parse_seq(stmts, env)
        if self.effect == "state-machine":
            return self._compile_step_seq(stmts, env, env_dirty=True)
        if in_loop_ret is None and self._should_use_id_run_do(
            stmts,
            falls_through_end=(self.effect in ("mut-self", "mut-pos")),
        ):
            scope_muts = frozenset(
                self._find_do_mut_vars(
                    stmts,
                    env,
                    falls_through_end=(self.effect in ("mut-self", "mut-pos")),
                )
            )
            san_to_lv: dict[str, str] = {}
            for k, val in env.items():
                if not k.startswith("_") and re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", val):
                    san_to_lv.setdefault(sanitize_ident(k), val)
                    san_to_lv.setdefault(val, val)
            init_mut_lines: list[str] = []
            active_muts: set[str] = set()
            ordered_env_vars: list[str] = [p.name for p in self.non_ctx_params]
            if self.state_struct_var:
                ss_san = sanitize_ident(self.state_struct_var)
                if ss_san not in ordered_env_vars:
                    ordered_env_vars.append(ss_san)
            for k in sorted(scope_muts):
                if k not in ordered_env_vars:
                    ordered_env_vars.append(k)
            for v in ordered_env_vars:
                if v in scope_muts and v in san_to_lv:
                    lv = san_to_lv[v]
                    if lv not in active_muts:
                        init_mut_lines.append(f"let mut {lv} := {lv}")
                        active_muts.add(lv)
            ctx = _PureCtx(
                in_do=True,
                scope_muts=scope_muts,
                active_muts=frozenset(active_muts),
            )
            body_lines = self._compile_pure_seq(stmts, env, ctx=ctx)
            return ["Id.run do"] + ["  " + ln for ln in init_mut_lines + body_lines]
        return self._compile_pure_seq(
            stmts,
            env,
            ctx=_PureCtx(in_loop_ret=in_loop_ret, loop_state_vars=loop_state_vars),
        )

    def _emit_mid_assert(self, st: Stmt, env: dict[str, str]) -> tuple[list[str], dict[str, str]]:
        """Compile a mid-algorithm `Stmt('assert')` into an inline verified `have` witness (fail-closed)."""
        info = compile_assert_prop(st.data["toks"], env, self.expr, self.reg, st.line, self.source)
        h_name = "assertProof"
        env2 = dict(env)
        if info.kind == "set_family_excl":
            ve: str = info.meta["var_expr"]
            fam_sym: Symbol = info.meta["fam_sym"]
            psym: Symbol = info.meta["pred_sym"]
            fam_name = self.reg.ref_for_lean(fam_sym)
            roots: list[str] = [self.reg.ref_for_lean(psym)]
            for c in fam_sym.ctors or []:
                if c.pred:
                    ms = self.reg.by_lean_name.get(c.pred) or self.reg.by_local_name.get(c.pred)
                    roots.append(self.reg.ref_for_lean(ms) if ms is not None else c.pred)
            _, full_preds = _refinement_simp_items(self.reg, roots)
            simp_list = [f"{fam_name}.contains"] + full_preds
            lines = [
                f"have {h_name} : {info.prop} := by",
                "  intro char charMem",
                f"  cases {ve} <;> simp [{', '.join(simp_list)}] at charMem ⊢ <;> omega",
            ]
            env2[f"_set_excludes_non_pred_{ve}"] = h_name
            env2[f"_set_excludes_pred_fn_{ve}"] = self.reg.ref_for_lean(psym)
            return lines, env2
        if info.kind == "refined":
            ref_sym: Symbol = info.meta["ref_sym"]
            expr_s: str = info.meta["expr"]
            env2[f"_refined_hyp_{expr_s}"] = h_name
            env2[f"_refined_ty_{expr_s}"] = ref_sym.refined_type or ""
        elif info.kind == "nonempty":
            env2[f"_nonempty_hyp_{info.meta['expr']}"] = f"(by simpa using {h_name})"
        # General mid-algorithm assertion: fail-closed in Lean if unprovable (`S.is<Ctor>` are `@[simp]`)
        simp_defs: list[str] = []
        inv_defs: list[str] = []
        for sym in self.reg.local_symbols.values():
            if sym.kind == "struct" and sym.invariant_fn:
                if sym.invariant_fn in info.prop:
                    simp_defs.append(sym.invariant_fn)
                elif sym.invariant_fn not in inv_defs:
                    inv_defs.append(sym.invariant_fn)
            elif sym.kind in ("predicate", "alias") and sym.local_name in info.prop:
                simp_defs.append(sym.local_name)
        extra = f" [{', '.join(simp_defs)}]" if simp_defs else ""
        need_named = info.kind in ("refined", "nonempty")
        binder = f" {h_name}" if need_named else ""
        if inv_defs:
            extra_inv = f" [{', '.join(simp_defs + inv_defs)}]"
            lines = [f"have{binder} : {info.prop} := by first | (simp_all +zetaDelta{extra}; done) | (simp_all +zetaDelta{extra_inv}; done)"]
        else:
            lines = [f"have{binder} : {info.prop} := by simp_all +zetaDelta{extra}"]
        return lines, env2

    def _apply_dite_branches(
        self,
        info: dict[str, Any],
        h_name: str,
        t_env: dict[str, str],
        e_env: dict[str, str],
    ) -> None:
        """Record branch-local refinement / non-empty / set-exclusion facts from `if h_name : ...`."""
        dk = info.get("kind")
        if dk == "refined":
            lhs_e = info["lhs_e"]
            ref_sym: Symbol = info["ref_sym"]
            rty = ref_sym.refined_type or ""
            target_env = e_env if info.get("neg") else t_env
            if info.get("neg"):
                target_env[f"_refined_hyp_{lhs_e}"] = f"(by simpa using {h_name})"
            else:
                target_env[f"_refined_hyp_{lhs_e}"] = h_name
            target_env[f"_refined_ty_{lhs_e}"] = rty
        elif dk == "narrow_value_type":
            lhs_e = info["lhs_e"]
            vty = info["value_type"]
            target_env = e_env if info.get("neg") else t_env
            target_env[f"_narrowed_vt_{lhs_e}"] = vty
        elif dk == "empty_str":
            lhs_e = info["lhs_e"]
            # If `neg` (`lhs != ""`), then-branch is non-empty; else else-branch is non-empty!
            ne_env = t_env if info.get("neg") else e_env
            ne_env[f"_nonempty_hyp_{lhs_e}"] = f"(by simpa using {h_name})"
        elif dk == "set_excl":
            item_e = info["item_e"]
            set_e = info["set_e"]
            # Non-membership branch guarantees `!(set.contains item)` -> satisfies excluded pred!
            non_mem_env = t_env if info.get("neg") else e_env
            non_mem_env[f"_char_excl_hyp_{item_e}"] = h_name
            non_mem_env[f"_char_excl_set_{item_e}"] = set_e

    def _compile_refined_append(
        self,
        tgt_e: str,
        val_e: str,
        expr_toks: list[Tok],
        tgt_ref: Symbol,
        env: dict[str, str],
        line: int,
        *,
        is_prepend: bool,
    ) -> str:
        """Construct a proof-carrying append/prepend on a refinement struct `R` over `String`."""
        outer_s, full_s = _refinement_simp_items(self.reg, [self.reg.ref_for_lean(tgt_ref)])
        char_only_s = [p for p in full_s if p != self.reg.ref_for_lean(tgt_ref) and p != "Bikeshed2Lean.StringLike.toChars_string"]
        outer_str = ", ".join(outer_s)
        char_str = ", ".join(char_only_s + ["Bool.and_eq_true", "decide_eq_true_eq"])
        val_ty = self.expr._infer_toks_type(expr_toks, env, line) or self._infer_expr_type(expr_toks, env, None)
        val_ref = self.reg.find_refined_type(val_ty)

        # Case 1: Appending another value of the same refinement type `R`
        if val_ref is not None and val_ref.refined_type == tgt_ref.refined_type:
            cat = f"({val_e}).val ++ ({tgt_e}).val" if is_prepend else f"({tgt_e}).val ++ ({val_e}).val"
            pair = "⟨valValid, targetValid⟩" if is_prepend else "⟨targetValid, valValid⟩"
            return (
                f"⟨{cat}, by "
                f"have targetValid := ({tgt_e}).valid; have valValid := ({val_e}).valid; "
                f"simp only [{outer_str}, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; "
                f"exact {pair}⟩"
            )

        # Case 2: Appending a `String` variable with an in-scope refinement proof
        if f"_refined_hyp_{val_e}" in env:
            h_v = env[f"_refined_hyp_{val_e}"]
            cat = f"({val_e}) ++ ({tgt_e}).val" if is_prepend else f"({tgt_e}).val ++ ({val_e})"
            pair = "⟨valValid, targetValid⟩" if is_prepend else "⟨targetValid, valValid⟩"
            return (
                f"⟨{cat}, by "
                f"have targetValid := ({tgt_e}).valid; have valValid := {h_v}; "
                f"simp only [{outer_str}, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; "
                f"exact {pair}⟩"
            )

        # Case 3: Appending a constant `String` literal (`"..."`)
        if val_e.startswith('"') and val_e.endswith('"'):
            cat = f"{val_e} ++ ({tgt_e}).val" if is_prepend else f"({tgt_e}).val ++ {val_e}"
            pair = "⟨by decide, targetValid⟩" if is_prepend else "⟨targetValid, by decide⟩"
            return (
                f"⟨{cat}, by "
                f"have targetValid := ({tgt_e}).valid; "
                f"simp only [{outer_str}, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid ⊢; "
                f"exact {pair}⟩"
            )

        # Case 4: Appending a `Char` (literal or excluded-set variable)
        val_is_char = val_ty == "Char" or (len(expr_toks) == 1 and expr_toks[0].kind == "cp")
        if val_is_char:
            cat = f"(String.singleton ({val_e}) ++ ({tgt_e}).val)" if is_prepend else f"({tgt_e}).val.push ({val_e})"
            list_rw = "String.toList_append, String.toList_singleton" if is_prepend else "String.toList_push"
            if f"_char_excl_hyp_{val_e}" in env:
                set_e = env[f"_char_excl_set_{val_e}"]
                h_assert = env[f"_set_excludes_non_pred_{set_e}"]
                ch_proof = f"exact Decidable.byContradiction fun notValid => by have inSet := {h_assert} ({val_e}) (by simp [notValid]); simp_all"
            else:
                ch_proof = "decide"
            if is_prepend:
                return (
                    f"⟨{cat}, by "
                    f"have targetValid := ({tgt_e}).valid; "
                    f"simp only [{outer_str}, {list_rw}, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at targetValid ⊢; "
                    f"refine ⟨?_, targetValid⟩; {ch_proof}⟩"
                )
            return (
                f"⟨{cat}, by "
                f"have targetValid := ({tgt_e}).valid; "
                f"simp only [{outer_str}, {list_rw}, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at targetValid ⊢; "
                f"refine ⟨targetValid, ?_⟩; {ch_proof}⟩"
            )

        # Case 5: Concatenation involving `Bikeshed2Lean.natToDecList` and/or string literals
        if "Bikeshed2Lean.natToDecList" in val_e:
            cat = f"({val_e}) ++ ({tgt_e}).val" if is_prepend else f"({tgt_e}).val ++ ({val_e})"
            return (
                f"⟨{cat}, by "
                f"have targetValid := ({tgt_e}).valid; "
                f"simp only [{outer_str}, String.toList_append, String.toList_ofList, List.all_append, Bool.and_eq_true] at targetValid ⊢; "
                f"repeat (first | exact targetValid | decide | (apply And.intro) | "
                f"(rw [List.all_eq_true]; intro char charMem; have charBound := Bikeshed2Lean.natToDecList_toNat_le _ char charMem; simp only [{char_str}]; omega))⟩"
            )

        # Case 6: Fallback (e.g. `val_e` is a `String` expression whose chars satisfy the refinement via `simp_all`)
        cat = f"({val_e}) ++ ({tgt_e}).val" if is_prepend else f"({tgt_e}).val ++ ({val_e})"
        pair = "⟨by simp_all, targetValid⟩" if is_prepend else "⟨targetValid, by simp_all⟩"
        return (
            f"⟨{cat}, by "
            f"have targetValid := ({tgt_e}).valid; "
            f"simp only [{outer_str}, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid ⊢; "
            f"exact {pair}⟩"
        )

    def _compile_refined_drop(self, ve: str, n: int, ref_sym: Symbol) -> str:
        """Construct a proof-carrying `.drop n` on a refinement struct `R` over `String`."""
        outer_s, _ = _refinement_simp_items(self.reg, [self.reg.ref_for_lean(ref_sym)])
        outer_str = ", ".join(outer_s)
        ref_ty = self.reg.ref_for_lean_refined(ref_sym)
        return (
            f"(⟨String.ofList ({ve}.val.toList.drop {n}), by "
            f"have valueValid := ({ve}).valid; "
            f"simp only [{outer_str}, String.toList_ofList] at valueValid ⊢; "
            f"exact Bikeshed2Lean.all_drop _ _ {n} valueValid⟩ : {ref_ty})"
        )

    def _compile_pure_seq(
        self,
        stmts: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        if not stmts:
            if ctx.in_do and (ctx.is_subblock or ctx.in_for_loop):
                return []
            if self._while_rec is not None:
                lfn, mvars, _, _ = self._while_rec
                args_s = " ".join(env.get(v, sanitize_ident(v)) for v in mvars)
                if self._while_skip_inv is not None:
                    spred, sseq, spos, _ = self._while_skip_inv
                    last_skip = env.get(f"_last_skip_prev_{spos}")
                    if last_skip:
                        args_s += f" (fun inBounds => Bikeshed2Lean.collectWhile_stop ({spred}) {sseq} {last_skip} inBounds)"
                return [f"return {lfn} {args_s}"] if ctx.in_do else [f"{lfn} {args_s}"]
            if ctx.in_loop_ret is not None and ctx.loop_state_vars is not None:
                st_tuple = self._state_tuple(ctx.loop_state_vars, env)
                if env.get("_skip_loop") == "1":
                    return [f"Bikeshed2Lean.LoopStep.continue_ ({st_tuple}, {env.get('_skip_n', '0')})"]
                return [f"Bikeshed2Lean.LoopStep.continue_ {st_tuple}"]
            if self.effect == "mut-self" and self.mut_self_var:
                ret_e = self._lookup_env_var(env, self.mut_self_var)
            elif self.effect == "mut-pos" and self.mut_pos_var:
                ret_e = self._lookup_env_var(env, self.mut_pos_var)
            else:
                ret_e = self._wrap_return(None, env)
            return [f"return {ret_e}"] if ctx.in_do else [ret_e]

        st = stmts[0]
        rest = stmts[1:]
        k = st.kind
        line = st.line

        if k == "return":
            expr_toks = st.data.get("expr")
            val_e = self._compile_expr_with_int_hint(expr_toks, env, line) if expr_toks else None
            if (
                val_e is not None
                and expr_toks
                and len(expr_toks) == 1
                and expr_toks[0].kind == "var"
                and env.get(f"_cu_acc_{expr_toks[0].val}") == "1"
                and self.ret_type == "String"
            ):
                val_e = f"(Bikeshed2Lean.fromUTF16CodeUnits {val_e})"
            wrapped = self._wrap_return(val_e, env, expr_toks=expr_toks, line=line)
            if self._while_rec is not None:
                _, _, direct_ret, _ = self._while_rec
                res_e = wrapped if direct_ret else f"Bikeshed2Lean.LoopOutcome.earlyReturn ({wrapped})"
                return [f"return {res_e}"] if ctx.in_do else [res_e]
            if ctx.in_do:
                return [f"return {wrapped}"]
            if ctx.in_loop_ret is not None:
                return [f"Bikeshed2Lean.LoopStep.ret ({wrapped})"]
            return [wrapped]

        if k in ("return_failure", "throw"):
            wrapped = self._wrap_failure(env)
            if self._while_rec is not None:
                _, _, direct_ret, _ = self._while_rec
                res_e = wrapped if direct_ret else f"Bikeshed2Lean.LoopOutcome.earlyReturn ({wrapped})"
                return [f"return {res_e}"] if ctx.in_do else [res_e]
            if ctx.in_do:
                return [f"return {wrapped}"]
            if ctx.in_loop_ret is not None:
                return [f"Bikeshed2Lean.LoopStep.ret ({wrapped})"]
            return [wrapped]

        if k == "skip_items":
            env2 = dict(env)
            prev_n = int(env.get("_skip_n", "0"))
            env2["_skip_n"] = str(prev_n + int(st.data.get("n", 1)))
            return self._compile_pure_seq(rest, env2, ctx=ctx)

        if k == "continue":
            if ctx.in_do and ctx.in_for_loop:
                return ["continue"]
            if self._while_rec is not None:
                lfn, mvars, _, _ = self._while_rec
                args_s = " ".join(env.get(v, sanitize_ident(v)) for v in mvars)
                if self._while_skip_inv is not None:
                    spred, sseq, spos, _ = self._while_skip_inv
                    last_skip = env.get(f"_last_skip_prev_{spos}")
                    if last_skip:
                        args_s += f" (fun inBounds => Bikeshed2Lean.collectWhile_stop ({spred}) {sseq} {last_skip} inBounds)"
                return [f"return {lfn} {args_s}"] if ctx.in_do else [f"{lfn} {args_s}"]
            if ctx.loop_state_vars is None:
                raise CompileError("`continue` outside loop.", source=self.source, line=line)
            st_tuple = self._state_tuple(ctx.loop_state_vars, env)
            if env.get("_skip_loop") == "1":
                return [f"Bikeshed2Lean.LoopStep.continue_ ({st_tuple}, {env.get('_skip_n', '0')})"]
            return [f"Bikeshed2Lean.LoopStep.continue_ {st_tuple}"]

        if k == "break":
            if ctx.in_do and ctx.in_for_loop:
                return ["break"]
            if self._while_rec is not None:
                _, mvars, _, rty = self._while_rec
                br_e = f"(Bikeshed2Lean.LoopOutcome.completed {self._state_tuple(mvars, env)} : Bikeshed2Lean.LoopOutcome _ ({rty}))"
                return [f"return {br_e}"] if ctx.in_do else [br_e]
            if ctx.loop_state_vars is None:
                raise CompileError("`break` outside loop.", source=self.source, line=line)
            st_tuple = self._state_tuple(ctx.loop_state_vars, env)
            if env.get("_skip_loop") == "1":
                return [f"Bikeshed2Lean.LoopStep.stop ({st_tuple}, 0)"]
            return [f"Bikeshed2Lean.LoopStep.stop {st_tuple}"]

        if k == "assert":
            a_lines, env2 = self._emit_mid_assert(st, env)
            return a_lines + self._compile_pure_seq(rest, env2, ctx=ctx)

        if k == "let":
            return self._compile_pure_let(st, rest, env, ctx=ctx)

        if k == "set":
            return self._compile_pure_set(st, rest, env, ctx=ctx)

        if k in ("append", "prepend"):
            return self._compile_pure_append(st, rest, env, ctx=ctx, is_prepend=(k == "prepend"))

        if k in ("inc", "dec"):
            return self._compile_pure_inc_dec(st, rest, env, is_inc=(k == "inc"), ctx=ctx)

        if k in ("remove_first", "remove_last", "remove_trim", "remove_all", "empty_list", "replace_at", "swap"):
            return self._compile_pure_mut_op(st, rest, env, ctx=ctx)

        if k == "call_stmt":
            return self._compile_pure_call_stmt(st, rest, env, ctx=ctx)

        if k == "if":
            return self._compile_pure_if(st, rest, env, ctx=ctx)

        if k == "switch":
            return self._compile_pure_switch(st, rest, env, ctx=ctx)

        if k == "switch_assign":
            return self._compile_pure_switch_assign(st, rest, env, ctx=ctx)

        if k == "foreach":
            return self._compile_pure_foreach(st, rest, env, ctx=ctx)

        if k == "foreach_map":
            return self._compile_pure_foreach_map(st, rest, env, ctx=ctx)

        if k == "while":
            return self._compile_pure_while(st, rest, env, ctx=ctx)

        raise CompileError(f"Unsupported statement kind '{k}' in pure function.", source=self.source, line=line)

    def _compile_expr_with_int_hint(self, toks: list[Tok], env: dict[str, str], line: int, *, force_int: bool = False) -> str:
        if force_int:
            env2 = dict(env)
            env2["_int_arith"] = "1"
            return self.expr.compile_expr(toks, env2, line)
        return self.expr.compile_expr(toks, env, line)

    def _infer_expr_type(self, toks: list[Tok], env: dict[str, str], explicit_ty: str | None) -> str:
        if explicit_ty:
            return explicit_ty
        txt = re.sub(r"^(?:the|a|an)\s+", "", " ".join(t.val.lower() for t in toks if t.kind == "text").strip())
        full_txt = re.sub(r"^(?:the|a|an)\s+", "", " ".join(t.val.lower() for t in toks if t.kind in ("text", "ref")).strip())
        if "position variable" in full_txt or "pointer for" in full_txt or "smallest index" in txt:
            return "Nat"
        if "converted to" in full_txt:
            conv_ty = self.expr._resolve_converted_target_type(ExprCompiler._toks_after_re(toks, r"\bconverted\s+to\b"), 0)
            if conv_ty and not is_bare_type_ctor(conv_ty, self.reg):
                return conv_ty
        if txt in ("true", "false"):
            return "Bool"
        if "empty string" in full_txt:
            ret_ty = env.get("_ret_ty", "")
            return ret_ty if is_string_like_type(ret_ty, env) else "String"
        if txt in ("« »", "«»", "empty list", "empty set", "empty ordered set", "empty map", "empty ordered map"):
            return "List"
        if len(toks) == 1 and toks[0].kind == "code":
            return "String"
        if len(toks) == 1 and toks[0].kind == "cp":
            return "Char"
        if len(toks) == 1 and toks[0].kind == "byte":
            return "UInt8"
        if len(toks) == 1 and toks[0].kind == "text" and toks[0].val.isdigit():
            return "Nat"
        if len(toks) == 1 and toks[0].kind == "var":
            return env.get(f"_ty_{toks[0].val}", "")
        for t in toks:
            if t.kind == "ref":
                sym = self.reg.resolve_tok(t, 0, required=False)
                if sym is not None:
                    if sym.kind == "struct":
                        return self.reg.ref_for_lean(sym)
                    if sym.kind in ("algorithm", "predicate", "lookup-table", "alias") and sym.return_type:
                        arg_tys: list[str] = []
                        arg_exprs: list[str] = []
                        for x in toks:
                            if x is t:
                                continue
                            if x.kind in ("var", "code", "cp", "byte"):
                                arg_tys.append(self.expr._infer_toks_type([x], env, 0))
                                arg_exprs.append(self.expr._var_expr(x.val, env) if x.kind == "var" else x.val)
                            elif x.kind == "text":
                                for mb in re.findall(r"\b(true|false)\b", x.val.lower()):
                                    arg_tys.append("Bool")
                                    arg_exprs.append(mb)
                        arg_tys = self.expr._promote_string_like_arg_types(sym, arg_tys, arg_exprs, env)
                        return instantiate_sym_return_type(sym, arg_tys, arg_exprs)
        return ""

    def _compile_pure_let(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        vars_: list[str] = st.data["vars"]
        var_types: dict[str, str] = st.data.get("var_types", {})
        expr_toks: list[Tok] = st.data["expr"]
        line = st.line
        env2 = dict(env)

        # Check if RHS calls a `mut-pos` function (e.g. `result of collecting ... given position`)
        mut_pos_sym = self._find_call_with_effect(expr_toks, "mut-pos", line)
        if mut_pos_sym is not None and len(vars_) == 1:
            return self._compile_mut_pos_let(vars_[0], expr_toks, mut_pos_sym, rest, env, line, ctx=ctx)

        # Check if RHS calls a `mut-queue` (`QueueConsumer`) function
        mut_q_sym = self._find_call_with_effect(expr_toks, "mut-queue", line)
        if mut_q_sym is not None and len(vars_) == 1:
            return self._compile_mut_queue_let(vars_[0], expr_toks, mut_q_sym, rest, env, line, ctx=ctx)

        # Check if RHS calls a `state-machine` (e.g. `Let parsed be the result of running the machine parser on ...`)
        sm_sym = next(
            (
                rs
                for t in expr_toks
                if t.kind == "ref"
                and (rs := self.reg.resolve_tok(t, line, required=False)) is not None
                and (rs.kind == "state-machine" or rs.effect == "state-machine")
            ),
            None,
        )
        if sm_sym is not None and len(vars_) == 1:
            if (sm_sym.unit_meta or {}).get("has_inv_witness"):
                sm_call, _ = self._compile_named_state_machine_call(sm_sym, expr_toks, env, line)
            else:
                sm_call = self.expr.compile_expr(expr_toks, env, line)
            sm_tmp = "machineResult"
            env_fld = (sm_sym.unit_meta or {}).get("primary_env_field") or "record"
            lv = sanitize_ident(vars_[0])
            env2["_last_errors"] = f"{sm_tmp}.errors"
            lines = [f"let {sm_tmp} := {sm_call}"]
            # If the very next statement is `If <v> is failure, then return failure / throw ...`, branch cleanly!
            if (
                rest
                and rest[0].kind == "if"
                and not rest[0].data["else"]
                and len(rest[0].data["then"]) == 1
                and rest[0].data["then"][0].kind in ("return_failure", "throw")
                and _cond_mentions_var(rest[0].data["cond"], vars_[0])
            ):
                fail_e = self._wrap_failure(env2)
                env2[vars_[0]] = lv
                if ctx.in_do:
                    lines.append(f"if !{sm_tmp}.succeeded then")
                    lines.append(f"  return {fail_e}")
                    ctx2 = self._emit_assign(vars_[0], lv, f"{sm_tmp}.env.{env_fld}", ctx, lines)
                    lines.extend(self._compile_pure_seq(rest[1:], env2, ctx=ctx2))
                    return lines
                lines.append(f"if !{sm_tmp}.succeeded then")
                lines.append(f"  {fail_e}")
                lines.append("else")
                lines.append(f"  let {lv} := {sm_tmp}.env.{env_fld}")
                sub = self._compile_pure_seq(rest[1:], env2, ctx=ctx)
                lines.extend("  " + ln for ln in sub)
                return lines
            env2[vars_[0]] = lv
            ctx2 = self._emit_assign(vars_[0], lv, f"if {sm_tmp}.succeeded then some {sm_tmp}.env.{env_fld} else none", ctx, lines)
            lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
            return lines

        # Check if RHS calls a `parse`-effect sub-parser inside a `pure`/`option` function (e.g. a validator calling a parser)
        parse_sym = self._find_call_with_effect(expr_toks, "parse", line)
        if parse_sym is not None and len(vars_) == 1:
            p_call = self.expr.compile_expr(expr_toks, env, line)
            pr_tmp = "parseResult"
            lv = sanitize_ident(vars_[0])
            env2["_last_errors"] = f"{pr_tmp}.errors"
            lines = [f"let {pr_tmp} := {p_call}"]
            # If the next statement checks `If <v> is failure, then return ...`, unwrap directly into `match`!
            if (
                rest
                and rest[0].kind == "if"
                and not rest[0].data["else"]
                and len(rest[0].data["then"]) == 1
                and rest[0].data["then"][0].kind in ("return", "return_failure", "throw")
                and _cond_mentions_var(rest[0].data["cond"], vars_[0])
            ):
                none_lines = self._compile_pure_seq(rest[0].data["then"], dict(env2), ctx=ctx)
                if ctx.in_do and lv in ctx.active_muts:
                    lv = f"parsed{lv[0].upper()}{lv[1:]}"
                env2[vars_[0]] = lv
                if parse_sym.return_type:
                    env2[f"_ty_{vars_[0]}"] = parse_sym.return_type
                    env2[f"_ty_{lv}"] = parse_sym.return_type
                lines.append(f"match {pr_tmp}.value with")
                lines.append(f"| none => {self._indent_expr(none_lines, '  ')}")
                lines.append(f"| some {lv} =>")
                sub_ctx = ctx
                pre_mut_p: list[str] = []
                if ctx.in_do:
                    loc_muts = self._find_do_mut_vars(
                        rest[1:],
                        env2,
                        exclude_vars=ctx.term_vars,
                        falls_through_end=(ctx.is_subblock or ctx.in_for_loop or self.effect in ("mut-self", "mut-pos")),
                    )
                    sub_scope = ctx.scope_muts | frozenset(loc_muts)
                    sub_active = set(ctx.active_muts)
                    if lv in sub_scope and lv not in sub_active:
                        pre_mut_p.append(f"let mut {lv} := {lv}")
                        sub_active.add(lv)
                    sub_ctx = replace(ctx, scope_muts=sub_scope, active_muts=frozenset(sub_active))
                sub = pre_mut_p + self._compile_pure_seq(rest[1:], env2, ctx=sub_ctx)
                lines.extend("  " + ln for ln in sub)
                return lines
            env2[vars_[0]] = lv
            if parse_sym.return_type:
                env2[f"_ty_{vars_[0]}"] = f"Option {parse_sym.return_type}"
                env2[f"_ty_{lv}"] = f"Option {parse_sym.return_type}"
            ctx2 = self._emit_assign(vars_[0], lv, f"{pr_tmp}.value", ctx, lines)
            lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
            return lines

        # Check if RHS is `result of dequeuing from <queue>` / `dequeue from <queue>`
        rhs_txt_low = " ".join(t.val.lower() for t in expr_toks if t.kind in ("text", "ref"))
        if ("dequeuing" in rhs_txt_low or "dequeue" in rhs_txt_low) and len(vars_) == 1:
            q_vars = [t.val for t in expr_toks if t.kind == "var"]
            if q_vars:
                q_var = q_vars[-1]
                q_e = env.get(q_var, sanitize_ident(q_var))
                q_ty = env.get(f"_ty_{q_var}", "")
                elem_ty = q_ty[5:].strip() if q_ty.startswith("List ") else ""
                item_v = sanitize_ident(vars_[0])
                q_san = sanitize_ident(q_var)
                q_used = (
                    (ctx.in_do and (ctx.is_subblock or ctx.in_for_loop) and q_san in ctx.active_muts)
                    or _stmts_mention_var(rest, q_var)
                    or (ctx.loop_state_vars is not None and q_var in ctx.loop_state_vars)
                )
                if q_used:
                    new_q = f"rest{q_san[0].upper()}{q_san[1:]}" if q_san == item_v else q_san
                else:
                    new_q = "_"
                env2[vars_[0]] = item_v
                if q_used:
                    env2[q_var] = new_q
                if elem_ty:
                    env2[f"_ty_{vars_[0]}"] = f"Option {elem_ty}"
                    env2[f"_ty_{item_v}"] = f"Option {elem_ty}"
                    if q_used:
                        env2[f"_ty_{new_q}"] = q_ty
                lines = []
                ctx2 = self._emit_tuple_assign(
                    [(vars_[0], item_v), (q_var if q_used else None, new_q)],
                    f"match {q_e} with | [] => (none, []) | head :: tail => (some head, tail)",
                    ctx,
                    lines,
                )
                lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
                return lines

        # Check if RHS calls a tuple-returning function whose trailing slots update in-scope vars/state
        if len(vars_) == 1 and not var_types.get(vars_[0]):
            call_sym = self._find_primary_call_sym(expr_toks, line)
            if call_sym is not None:
                unpacked = self._try_compile_tuple_unpack(
                    call_sym,
                    expr_toks,
                    vars_[0],
                    rest,
                    env,
                    line,
                    ctx=ctx,
                )
                if unpacked is not None:
                    return unpacked

        # Check if any declared variable is compared with `< 0` in `rest` -> use `Int` arithmetic!
        uses_neg = self._vars_compared_below_zero(set(vars_), rest)
        force_int = uses_neg or any(ty == "Int" for ty in var_types.values())
        rhs_expr = self._compile_expr_with_int_hint(expr_toks, env, line, force_int=force_int)

        # Record struct-field alias (`Let f be x's field`) or slot alias (`Let x be this's slot`) for write-back!
        if len(vars_) == 1:
            v0 = vars_[0]
            slot_alias = _resolve_this_slot(expr_toks, self.reg, line)
            if slot_alias is not None and not slot_alias[1]:
                env2[f"_var_alias_{v0}"] = slot_alias[0]
            elif (
                len(expr_toks) >= 3
                and expr_toks[0].kind == "var"
                and expr_toks[1].kind == "text"
                and expr_toks[1].val.lstrip().startswith("'s")
                and expr_toks[2].kind == "ref"
            ):
                fsym = self.reg.resolve_tok(expr_toks[2], line, required=False)
                if fsym is not None and fsym.field_name:
                    obj_v = expr_toks[0].val
                    obj_e = env.get(obj_v, sanitize_ident(obj_v))
                    f_ty = fsym.type or fsym.return_type
                    sum_sym = self.reg.find_sum_type(f_ty)
                    # Flow-sensitive narrowing: if `<obj>'s <sum-field>` is known non-opaque/list via proof params, narrow with `match`!
                    if (
                        sum_sym is not None
                        and sum_sym.ctors
                        and len(sum_sym.ctors) == 2
                        and any(re.search(rf"\b{re.escape(obj_e)}\b", pp.type) for pp in self.proof_params)
                    ):
                        list_c = next((c for c in sum_sym.ctors if c.is_list), None)
                        other_c = next((c for c in sum_sym.ctors if not c.is_list), None)
                        if list_c is not None and other_c is not None:
                            lean_v = sanitize_ident(v0)
                            if ctx.in_do and lean_v in ctx.active_muts:
                                lean_v = f"narrowed{lean_v[0].upper()}{lean_v[1:]}"
                            h_m = "caseProof"
                            other_pat = f".{other_c.ctor} _" if other_c.payload_type else f".{other_c.ctor}"
                            imp_prf = self.expr.impossible_sum_branch_proof(sum_sym, f"{obj_e}.{fsym.field_name}", env)
                            env2[v0] = lean_v
                            env2[f"_alias_{v0}"] = f"{obj_v}:{fsym.field_name}:.{list_c.ctor}"
                            if list_c.payload_type:
                                env2[f"_ty_{v0}"] = list_c.payload_type
                                env2[f"_ty_{lean_v}"] = list_c.payload_type
                            sub_ctx = ctx
                            pre_mut: list[str] = []
                            if ctx.in_do:
                                loc_muts = self._find_do_mut_vars(
                                    rest,
                                    env2,
                                    exclude_vars=ctx.term_vars,
                                    falls_through_end=(ctx.is_subblock or ctx.in_for_loop or self.effect in ("mut-self", "mut-pos")),
                                )
                                sub_scope = ctx.scope_muts | frozenset(loc_muts)
                                sub_active = set(ctx.active_muts)
                                if lean_v in sub_scope and lean_v not in sub_active:
                                    pre_mut.append(f"let mut {lean_v} := {lean_v}")
                                    sub_active.add(lean_v)
                                sub_ctx = replace(ctx, scope_muts=sub_scope, active_muts=frozenset(sub_active))
                            sub = pre_mut + self._compile_pure_seq(rest, env2, ctx=sub_ctx)
                            out_m = [
                                f"match {h_m} : {obj_e}.{fsym.field_name} with",
                                f"| {other_pat} => {imp_prf}",
                                f"| .{list_c.ctor} {lean_v} =>",
                            ]
                            out_m.extend("  " + ln for ln in sub)
                            return out_m
                    env2[f"_alias_{v0}"] = f"{obj_v}:{fsym.field_name}"

        let_lines: list[str] = []
        ctx2 = ctx
        for v in vars_:
            lean_v = sanitize_ident(v)
            v_ty = "Int" if force_int else (
                self._infer_expr_type(expr_toks, env, var_types.get(v))
                or self.expr._infer_toks_type(expr_toks, env, line)
            )
            if rhs_expr in ('""', "StringLike.empty") and _var_appends_code_units(v, rest):
                acc_ty = self.ret_type if (self.ret_type and self.ret_type != "String") else "List UInt16"
                init_empty = (
                    f"(Bikeshed2Lean.SeqLike.empty : {acc_ty})"
                    if seq_like_elem_type(acc_ty, self.reg) is not None
                    else "[]"
                )
                ctx2 = self._emit_assign(v, lean_v, init_empty, ctx2, let_lines, ty_ann=f" : {acc_ty}")
                env2[v] = lean_v
                env2[f"_ty_{v}"] = acc_ty
                env2[f"_ty_{lean_v}"] = acc_ty
                env2[f"_cu_acc_{v}"] = "1"
                continue
            # Refinement-type string accumulator (`let output : Refined := ⟨"", rfl⟩`)
            ret_ref = self.reg.find_refined_type(self.ret_type) if self.ret_type else None
            exp_ref = self.reg.find_refined_type(v_ty) if v_ty else None
            if rhs_expr in ('""', "StringLike.empty") and (
                (exp_ref is not None and (exp_ref.refined_base or "String") == "String")
                or (
                    ret_ref is not None
                    and (ret_ref.refined_base or "String") == "String"
                    and self._stmts_return_var(rest, v)
                )
            ):
                acc_rty = v_ty if exp_ref is not None else self.ret_type
                ctx2 = self._emit_assign(v, lean_v, '⟨"", rfl⟩', ctx2, let_lines, ty_ann=f" : {acc_rty}")
                env2[v] = lean_v
                env2[f"_ty_{v}"] = acc_rty
                env2[f"_ty_{lean_v}"] = acc_rty
                continue
            if rhs_expr.isdigit() and self._var_checked_null(v, rest):
                ctx2 = self._emit_assign(v, lean_v, f"some {rhs_expr}", ctx2, let_lines, ty_ann=" : Option Nat")
                env2[v] = lean_v
                env2[f"_ty_{v}"] = "Option Nat"
                env2[f"_ty_{lean_v}"] = "Option Nat"
                continue
            ty_ann = f" : {v_ty}" if v_ty and v_ty not in ("List", "") and rhs_expr in ("[]", "none", "StringLike.empty") else (" : Int" if force_int else "")
            ctx2 = self._emit_assign(v, lean_v, rhs_expr, ctx2, let_lines, ty_ann=ty_ann)
            env2[v] = lean_v
            if v_ty:
                env2[f"_ty_{v}"] = v_ty
                env2[f"_ty_{lean_v}"] = v_ty
        let_lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
        return let_lines

    @staticmethod
    def _stmts_return_var(stmts: list[Stmt], var_name: str) -> bool:
        for st in stmts:
            if st.kind == "return":
                et = st.data.get("expr") or []
                if len(et) == 1 and et[0].kind == "var" and et[0].val == var_name:
                    return True
            elif st.kind == "if" and (
                ImperativeCompiler._stmts_return_var(st.data["then"], var_name)
                or ImperativeCompiler._stmts_return_var(st.data["else"], var_name)
            ):
                return True
            elif st.kind in ("while", "foreach", "foreach_map") and ImperativeCompiler._stmts_return_var(st.data["body"], var_name):
                return True
        return False

    def _emit_alias_writeback(
        self,
        var_name: str,
        new_val_expr: str,
        env2: dict[str, str],
        lines: list[str],
        ctx: _PureCtx,
    ) -> _PureCtx:
        """If `var_name` aliases a struct field (`_alias_v = obj:fld[:.ctor]`) or another var (`_var_alias_v = orig`), write back."""
        # Shadowing `var_name` invalidates any direct parameter invariant hypothesis on its initial value;
        # keep `_inv_hyp_<v>` in `env2` so `_inv_proof()` can still derive the updated invariant from it.
        env2[f"_inv_stale_{sanitize_ident(var_name)}"] = "1"
        fld_alias = env2.get(f"_alias_{var_name}")
        if fld_alias and ":" in fld_alias:
            parts = fld_alias.split(":")
            obj_var, fld_name = parts[0], parts[1]
            ctor_wrap = parts[2] if len(parts) >= 3 else ""
            obj_e = env2.get(obj_var, sanitize_ident(obj_var))
            new_obj = sanitize_ident(obj_var)
            val_e = f"{ctor_wrap} {new_val_expr}" if ctor_wrap else new_val_expr
            ctx = self._emit_assign(obj_var, new_obj, f"{{ {obj_e} with {fld_name} := {val_e} }}", ctx, lines)
            env2[obj_var] = new_obj
            env2[f"_inv_stale_{sanitize_ident(obj_var)}"] = "1"
        var_alias = env2.get(f"_var_alias_{var_name}")
        if var_alias:
            alias_lv = sanitize_ident(var_alias)
            if ctx.in_do and alias_lv in ctx.active_muts:
                lines.append(f"{alias_lv} := {new_val_expr}")
                env2[var_alias] = alias_lv
            else:
                env2[var_alias] = new_val_expr
            env2[f"_inv_stale_{alias_lv}"] = "1"
        return ctx

    def _find_call_with_effect(self, toks: list[Tok], eff: str, line: int) -> Symbol | None:
        for t in toks:
            if t.kind == "ref":
                sym = self.reg.resolve_tok(t, line, required=False)
                if sym is not None and sym.effect == eff:
                    return sym
        return None

    def _find_primary_call_sym(self, toks: list[Tok], line: int) -> Symbol | None:
        """Find the primary called algorithm/member symbol in `toks`, if any."""
        clean = [t for t in toks if t.kind != "text" or t.val.strip(" .")]
        while clean and clean[0].kind == "text":
            c = re.sub(r"^(?:the|a|an)(?:\s+|$)", "", clean[0].val, flags=re.I).strip()
            if c != clean[0].val:
                clean = ([Tok("text", c)] if c else []) + clean[1:]
            else:
                break
        pos_call = self.expr._match_member_call_prefix(clean, line)
        if pos_call is not None:
            _, member_sym, _ = pos_call
            if member_sym.kind in ("algorithm", "predicate", "lookup-table", "alias"):
                return member_sym
            return None
        for idx, t in enumerate(clean):
            if t.kind == "ref":
                if any(x.kind != "text" for x in clean[:idx]):
                    break
                pre_c = " ".join(x.val.lower() for x in clean[:idx] if x.kind == "text").strip()
                if pre_c and not re.match(r"^(?:result\s+of(?:\s+running(?:\s+the)?)?|running(?:\s+the)?|value\s+of)$", pre_c):
                    break
                rs = self.reg.resolve_tok(t, line, required=False)
                if rs is not None and rs.kind in ("algorithm", "predicate", "lookup-table", "alias"):
                    return rs
                break
        return None

    def _var_is_live_after(
        self,
        var_name: str,
        rest: list[Stmt],
        env: dict[str, str],
        loop_state_vars: list[str] | None,
    ) -> bool:
        if _stmts_mention_var(rest, var_name):
            return True
        if loop_state_vars is not None and var_name in loop_state_vars:
            return True
        if self._is_mut_pos_var(var_name):
            return True
        if self._is_mut_self_var(var_name):
            return True
        if self.state_struct_var and var_name == self.state_struct_var:
            return True
        # Also live if `var_name` is a trailing slot of the enclosing function's product return type!
        ret_parts = split_product_type(self.ret_type) if self.ret_type else []
        if len(ret_parts) >= 2:
            v_ty = env.get(f"_ty_{var_name}", "").strip()
            if v_ty and any(
                v_ty == rp.strip() or v_ty.split(".")[-1] == rp.strip().split(".")[-1]
                for rp in ret_parts[1:]
            ):
                return True
        return False

    def _stmts_index_var(self, stmts: list[Stmt], var_name: str) -> bool:
        for st in stmts:
            for val in st.data.values():
                if isinstance(val, list):
                    for idx, item in enumerate(val):
                        if (
                            isinstance(item, Tok)
                            and item.kind == "var"
                            and item.val == var_name
                            and idx + 1 < len(val)
                            and isinstance(val[idx + 1], Tok)
                            and val[idx + 1].kind == "text"
                            and val[idx + 1].val.startswith("[")
                        ):
                            return True
                        if isinstance(item, Stmt) and self._stmts_index_var([item], var_name):
                            return True
        return False

    def _try_compile_tuple_unpack(
        self,
        call_sym: Symbol,
        expr_toks: list[Tok],
        bind_var: str | None,
        rest: list[Stmt],
        env: dict[str, str],
        line: int,
        *,
        ctx: _PureCtx,
    ) -> list[str] | None:
        """Unpack a tuple-returning call `R × T_1 × ... × T_k`, updating in-scope mutable vars matching `T_1..T_k`."""
        if call_sym.effect in ("mut-pos", "mut-queue", "state-machine", "parse"):
            return None
        ret_ty = (
            self.expr._infer_toks_type(expr_toks, env, line)
            or self._infer_expr_type(expr_toks, env, None)
            or call_sym.return_type
        )
        ret_parts = split_product_type(ret_ty) if ret_ty else []
        if len(ret_parts) < 2:
            return None
        if bind_var is not None and self._stmts_index_var(rest, bind_var):
            return None

        # Candidate mutable variables passed in `expr_toks` (plus active state struct if any)
        cand_vars: list[str] = []
        for t in expr_toks:
            if t.kind == "var" and t.val in env and t.val not in cand_vars:
                cand_vars.append(t.val)
        if self.state_struct_var and self.state_struct_var in env and self.state_struct_var not in cand_vars:
            cand_vars.append(self.state_struct_var)

        used_cands: set[str] = set()
        slot_matches: list[str | None] = []
        for slot_ty in ret_parts[1:]:
            st_clean = slot_ty.strip()
            hit: str | None = None
            for cv in cand_vars:
                if cv in used_cands:
                    continue
                cty = env.get(f"_ty_{cv}", "").strip()
                if not cty:
                    continue
                if cty == st_clean or cty.split(".")[-1] == st_clean.split(".")[-1]:
                    hit = cv
                    break
            if hit is not None:
                used_cands.add(hit)
            slot_matches.append(hit)

        # Require at least one matched mutable var (otherwise `bind_var` probably wants the raw tuple!)
        if not any(m is not None for m in slot_matches):
            return None

        call_e = self.expr.compile_expr(expr_toks, env, line)
        env2 = dict(env)
        slots: list[tuple[str | None, str]] = []
        used_names: set[str] = set()
        # Slot 0: primary return value
        if bind_var is not None and (
            ctx.is_subblock
            or ctx.in_for_loop
            or self._var_is_live_after(bind_var, rest, env, ctx.loop_state_vars)
        ):
            lv = sanitize_ident(bind_var)
            slots.append((bind_var, lv))
            used_names.add(lv)
            env2[bind_var] = lv
            env2[f"_ty_{bind_var}"] = ret_parts[0]
            env2[f"_ty_{lv}"] = ret_parts[0]
        else:
            slots.append((None, "_"))

        # Trailing slots: updated state / queue variables
        lines: list[str] = []
        writebacks: list[tuple[str, str]] = []
        for mv in slot_matches:
            mv_live = mv is not None and (
                (ctx.in_do and (ctx.is_subblock or ctx.in_for_loop) and sanitize_ident(mv) in ctx.active_muts)
                or self._var_is_live_after(mv, rest, env, ctx.loop_state_vars)
            )
            if mv is not None and mv_live:
                nv = sanitize_ident(mv)
                if nv in used_names:
                    nv = f"next{nv[0].upper()}{nv[1:]}"
                slots.append((mv, nv))
                used_names.add(nv)
                env2[mv] = nv
                if env.get(f"_ty_{mv}"):
                    env2[f"_ty_{nv}"] = env[f"_ty_{mv}"]
                writebacks.append((mv, nv))
            else:
                slots.append((None, "_"))

        ctx2 = self._emit_tuple_assign(slots, call_e, ctx, lines)
        for mv, nv in writebacks:
            ctx2 = self._emit_alias_writeback(mv, nv, env2, lines, ctx2)
        lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
        return lines

    def _compile_mut_pos_let(
        self,
        var_name: str,
        expr_toks: list[Tok],
        sym: Symbol,
        rest: list[Stmt],
        env: dict[str, str],
        line: int,
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        """Compile `Let <var> be the result of <mut-pos-call> ... given <pos>` updating `pos`."""
        vs = [t.val for t in expr_toks if t.kind == "var"]
        pos_var = vs[-1] if vs else "position"
        seq_var = vs[-2] if len(vs) >= 2 else "input"
        pred_expr = self._extract_inline_char_pred(expr_toks, env, line)
        fn = self.expr._fn_name_for(sym)
        seq_e = env.get(seq_var, sanitize_ident(seq_var))
        pos_e = env.get(pos_var, sanitize_ident(pos_var))

        res_v = sanitize_ident(var_name)
        pos_base = sanitize_ident(pos_var)
        is_cw = bool(sym.unit_meta and sym.unit_meta.get("collect_while"))
        cw_pred = pred_expr or (sym.unit_meta.get("fixed_pred") if sym.unit_meta else None)
        if is_cw and cw_pred and self._while_rec is not None:
            # Keep pre-call `pos_e` distinct from post-call `new_pos` so `progressLe`/`progressLt` can reference both.
            cand_pos = f"next{pos_base[0].upper()}{pos_base[1:]}"
            new_pos = f"after{pos_base[0].upper()}{pos_base[1:]}" if pos_e == cand_pos else cand_pos
        else:
            new_pos = pos_base
        env2 = dict(env)
        env2[var_name] = res_v
        env2[pos_var] = new_pos
        seq_ty = env.get(f"_ty_{seq_var}", "")
        if sym.return_type:
            exp_ps = explicit_params(sym.params)
            arg_tys = (["", seq_ty, "Nat"] if len(exp_ps) == 3 else [seq_ty, "Nat"]) if seq_ty else []
            res_ty = instantiate_sym_return_type(sym, arg_tys)
            env2[f"_ty_{var_name}"] = res_ty
            env2[f"_ty_{res_v}"] = res_ty

        if pred_expr is not None:
            call = f"{fn} ({pred_expr}) {seq_e} {pos_e}"
        else:
            call = f"{fn} {seq_e} {pos_e}"

        ctx2 = ctx
        if is_cw and cw_pred and self._while_rec is not None:
            seq_list_e = to_chars_expr(seq_e, seq_ty, env)
            lines = [f"let collected := {call}"]
            ctx2 = self._emit_assign(var_name, res_v, "collected.1", ctx, lines)
            lines.extend([
                f"let {new_pos} := collected.2",
                f"have : {pos_e} ≤ {new_pos} := Bikeshed2Lean.collectWhile_ge ({cw_pred}) {seq_list_e} {pos_e}",
            ])
            if self._while_skip_inv is not None:
                spred, sseq, spos, inv_name = self._while_skip_inv
                if pos_var == spos and cw_pred == f"fun char => !({spred} char)":
                    lines.append(
                        f"have : {pos_e} < {new_pos} := Bikeshed2Lean.collectWhile_gt_of_pred ({cw_pred}) {sseq} {pos_e} loopCondition (by simp [{inv_name} loopCondition])"
                    )
        else:
            pos_used = (
                (ctx.in_do and (ctx.is_subblock or ctx.in_for_loop) and pos_base in ctx.active_muts)
                or _stmts_mention_var(rest, pos_var)
                or (ctx.loop_state_vars is not None and pos_var in ctx.loop_state_vars)
                or (self.effect == "mut-pos" and pos_var == self.mut_pos_var)
            )
            lines = []
            ctx2 = self._emit_tuple_assign(
                [(var_name, res_v), (pos_var if pos_used else None, new_pos)],
                call,
                ctx,
                lines,
            )
        lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
        return lines

    def _extract_inline_char_pred(self, toks: list[Tok], env: dict[str, str], line: int) -> str | None:
        """Extract `that are [not] [equal to] <cp/var/set-ref>` into `fun char => ...`."""
        txt = " ".join(t.val.lower() for t in toks if t.kind == "text")
        if "that are" not in txt:
            return None
        after = self.expr._toks_after_re(toks, r"\bthat\s+are\b")
        # Stop at `from <var>` / `within <var>`
        before_from = self.expr._toks_before_re(after, r"\b(?:from|within)\b")
        neg = any(t.kind == "text" and re.search(r"\bnot\b", t.val, flags=re.I) for t in before_from)
        is_eq = any(
            t.kind in ("text", "ref") and re.search(r"\bequal\s+to\b|\bequal$", t.val, flags=re.I)
            for t in before_from
        )
        # Check for `<var>`, `<cp>`, or `<set-ref>`
        for t in before_from:
            if t.kind == "var":
                ve = env.get(t.val, sanitize_ident(t.val))
                if is_eq:
                    return f"fun char => char != {ve}" if neg else f"fun char => char == {ve}"
                return (
                    f"fun char => !(Bikeshed2Lean.isIdentical (char) ({ve}))"
                    if neg
                    else f"fun char => (Bikeshed2Lean.isIdentical (char) ({ve}))"
                )
            if t.kind == "cp":
                cp_v = int(t.meta["int"])
                if env_char_like_set(env):
                    if is_eq:
                        return f"fun char => CharLike.toNat char != 0x{cp_v:04X}" if neg else f"fun char => CharLike.toNat char == 0x{cp_v:04X}"
                    return (
                        f"fun char => !(Bikeshed2Lean.isIdentical (CharLike.toNat char) (0x{cp_v:04X}))"
                        if neg
                        else f"fun char => (Bikeshed2Lean.isIdentical (CharLike.toNat char) (0x{cp_v:04X}))"
                    )
                ce = lean_char(cp_v)
                if is_eq:
                    return f"fun char => char != {ce}" if neg else f"fun char => char == {ce}"
                return (
                    f"fun char => !(Bikeshed2Lean.isIdentical (char) ({ce}))"
                    if neg
                    else f"fun char => (Bikeshed2Lean.isIdentical (char) ({ce}))"
                )
            if t.kind == "ref":
                rsym = self.reg.resolve_tok(t, line, required=False)
                if rsym is not None and rsym.kind in ("set", "predicate"):
                    pfn = self.expr._fn_name_for(rsym)
                    return f"fun char => !({pfn} char)" if neg else pfn
        return None

    def _compile_mut_queue_let(
        self,
        var_name: str,
        expr_toks: list[Tok],
        sym: Symbol,
        rest: list[Stmt],
        env: dict[str, str],
        line: int,
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        """Compile a `QueueConsumer` (`effect=mut-queue`) step, binding output, optional error, remaining queue, and progress proof."""
        vs = [t.val for t in expr_toks if t.kind == "var"]
        if len(vs) < 3:
            raise CompileError(
                f"Expected 3 `<var>`s (queue, consumer, output) in mut-queue call: {tok_str(expr_toks)}",
                source=self.source,
                line=line,
            )
        q_var, cons_var, out_var = vs[0], vs[1], vs[2]
        q_e = env.get(q_var, sanitize_ident(q_var))
        cons_e = env.get(cons_var, sanitize_ident(cons_var))
        out_e = env.get(out_var, sanitize_ident(out_var))
        res_tmp = "queueResult"
        new_out = sanitize_ident(out_var)
        new_err = sanitize_ident(var_name)
        new_q = sanitize_ident(q_var)
        env2 = dict(env)
        env2[out_var] = new_out
        env2[var_name] = new_err
        env2[q_var] = new_q
        env2[f"_ty_{var_name}"] = "Option Nat"
        env2[f"_ty_{new_err}"] = "Option Nat"
        # Unpack both progress conjuncts anonymously BEFORE shadowing `q_e` so `decreasing_by` sees pre-step progress with zero unused-variable warnings.
        lines = [
            f"let {res_tmp} := ({cons_e}).run {q_e}",
            f"have := (({cons_e}).progress {q_e}).1",
            f"have := (({cons_e}).progress {q_e}).2",
        ]
        ctx2 = self._emit_assign(out_var, new_out, f"{out_e} ++ {res_tmp}.1", ctx, lines)
        ctx2 = self._emit_assign(var_name, new_err, f"{res_tmp}.2.1", ctx2, lines)
        ctx2 = self._emit_assign(q_var, new_q, f"{res_tmp}.2.2", ctx2, lines)
        lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
        return lines

    def _var_checked_null(self, var_name: str, stmts: list[Stmt]) -> bool:
        def _cond_checks_null(cond: Any) -> bool:
            if isinstance(cond, tuple) and len(cond) == 2:
                tag, val = cond
                if tag == "raw":
                    txt = " ".join(t.val.lower() for t in val if isinstance(t, Tok) and t.kind == "text")
                    if ("null" in txt or "non-null" in txt) and any(isinstance(t, Tok) and t.kind == "var" and t.val == var_name for t in val):
                        return True
                elif tag in ("and", "or"):
                    return any(_cond_checks_null(s) for s in val)
            return False

        for st in stmts:
            if st.kind == "while":
                if _cond_checks_null(st.data["cond"]) or self._var_checked_null(var_name, st.data["body"]):
                    return True
            elif st.kind == "if":
                if _cond_checks_null(st.data["cond"]) or self._var_checked_null(var_name, st.data["then"]) or self._var_checked_null(var_name, st.data["else"]):
                    return True
            elif st.kind in ("foreach", "foreach_map"):
                if self._var_checked_null(var_name, st.data["body"]):
                    return True
        return False

    def _vars_compared_below_zero(self, target_vars: set[str], stmts: list[Stmt]) -> bool:
        for st in stmts:
            if st.kind == "if":
                cond = st.data["cond"]
                if isinstance(cond, tuple) and cond[0] == "raw":
                    ctoks: list[Tok] = cond[1]
                    txt = " ".join(t.val.lower() for t in ctoks if t.kind == "text")
                    if "less than 0" in txt and any(t.kind == "var" and t.val in target_vars for t in ctoks):
                        return True
                if self._vars_compared_below_zero(target_vars, st.data["then"]) or self._vars_compared_below_zero(target_vars, st.data["else"]):
                    return True
            elif st.kind in ("while", "foreach", "foreach_map"):
                if self._vars_compared_below_zero(target_vars, st.data["body"]):
                    return True
        return False

    def _compile_pure_set(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        tgt_toks: list[Tok] = st.data["target"]
        expr_toks: list[Tok] = st.data["expr"]
        line = st.line

        # Check if RHS calls a `mut-queue` (`QueueConsumer`) function (e.g. `Set err to result of running consumer with q, enc, out`)
        mut_q_sym = self._find_call_with_effect(expr_toks, "mut-queue", line)
        if mut_q_sym is not None and len(tgt_toks) == 1 and tgt_toks[0].kind == "var":
            return self._compile_mut_queue_let(
                tgt_toks[0].val,
                expr_toks,
                mut_q_sym,
                rest,
                env,
                line,
                ctx=ctx,
            )

        rhs_e = self.expr.compile_expr(expr_toks, env, line)

        # Bare state-struct field assignment (`Set <a>state field</a> to <expr>`)
        if len(tgt_toks) == 1 and tgt_toks[0].kind == "ref":
            fsym = self.reg.resolve_tok(tgt_toks[0], line, required=False)
            st_var = env.get("_state_struct_var")
            st_ty = env.get("_state_struct_type", "")
            if (
                fsym is not None
                and fsym.field_name
                and st_var
                and fsym.member_of
                and fsym.member_of.split(".")[-1] == st_ty.split(".")[-1]
            ):
                st_e = env.get(st_var, sanitize_ident(st_var))
                fld_ty = fsym.type or fsym.return_type
                rhs_c = _coerce_rhs_to_type(rhs_e, expr_toks, fld_ty, env, self.expr, line)
                new_st = sanitize_ident(st_var)
                env2 = dict(env)
                env2[st_var] = new_st
                env2[f"_field_val_{new_st}_{fsym.field_name}"] = rhs_c
                lines: list[str] = []
                ctx2 = self._emit_assign(st_var, new_st, f"{{ {st_e} with {fsym.field_name} := {rhs_c} }}", ctx, lines)
                lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
                return lines

        # Normalize `<a>this</a>'s <slot-ref>[...]` into `[Tok("var", slot_var)] + tail`
        slot_hit = _resolve_this_slot(tgt_toks, self.reg, line)
        if slot_hit is not None:
            tgt_toks = [Tok("var", slot_hit[0])] + slot_hit[1]

        # Struct field assignment: `<obj>'s <field-ref>`
        if len(tgt_toks) >= 2 and tgt_toks[0].kind == "var" and tgt_toks[1].kind == "text" and tgt_toks[1].val.lstrip().startswith("'s"):
            obj_var = tgt_toks[0].val
            obj_e = env.get(obj_var, sanitize_ident(obj_var))
            fld_ref = next((t for t in tgt_toks[1:] if t.kind == "ref"), None)
            fld_name = None
            fld_ty = ""
            if fld_ref is not None:
                fsym = self.reg.resolve_tok(fld_ref, line, required=False)
                if fsym is not None and fsym.field_name:
                    fld_name = fsym.field_name
                    fld_ty = fsym.type or fsym.return_type
            if fld_name is None:
                raw_fld = " ".join(t.val for t in tgt_toks[1:] if t.kind in ("text", "ref")).replace("'s", "").strip()
                fld_name = sanitize_ident(raw_fld)
            rhs_c = _coerce_rhs_to_type(rhs_e, expr_toks, fld_ty, env, self.expr, line)
            new_v = sanitize_ident(obj_var)
            env2 = dict(env)
            env2[obj_var] = new_v
            env2[f"_field_val_{new_v}_{fld_name}"] = rhs_c
            lines = []
            ctx2 = self._emit_assign(obj_var, new_v, f"{{ {obj_e} with {fld_name} := {rhs_c} }}", ctx, lines)
            ctx2 = self._emit_alias_writeback(obj_var, new_v, env2, lines, ctx2)
            lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
            return lines

        # Map / indexed list assignment: `<map>[<key>]`
        if len(tgt_toks) >= 3 and tgt_toks[0].kind == "var" and tgt_toks[1].kind == "text" and "[" in tgt_toks[1].val:
            map_var = tgt_toks[0].val
            map_e = env.get(map_var, sanitize_ident(map_var))
            key_e = self.expr.compile_expr([tgt_toks[2]], env, line)
            new_v = sanitize_ident(map_var)
            env2 = dict(env)
            env2[map_var] = new_v
            lines = []
            ctx2 = self._emit_assign(
                map_var,
                new_v,
                f"if {map_e}.any (fun entry => entry.1 == {key_e}) then {map_e}.map (fun entry => if entry.1 == {key_e} then ({key_e}, {rhs_e}) else entry) else {map_e} ++ [({key_e}, {rhs_e})]",
                ctx,
                lines,
            )
            ctx2 = self._emit_alias_writeback(map_var, new_v, env2, lines, ctx2)
            lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
            return lines

        v = next((t.val for t in tgt_toks if t.kind == "var"), None)
        if v is None:
            raise CompileError(f"Expected `<var>` on LHS of Set: {tok_str(tgt_toks)}", source=self.source, line=line)
        tgt_ty = env.get(f"_ty_{v}", "")
        rhs_e = _coerce_rhs_to_type(rhs_e, expr_toks, tgt_ty, env, self.expr, line)
        new_v = sanitize_ident(v)
        env2 = dict(env)
        env2[v] = new_v
        if not tgt_ty:
            inf_ty = self.expr._infer_toks_type(expr_toks, env, line) or self._infer_expr_type(expr_toks, env, None)
            if inf_ty:
                env2[f"_ty_{v}"] = inf_ty
                env2[f"_ty_{new_v}"] = inf_ty
        lines = []
        ctx2 = self._emit_assign(v, new_v, rhs_e, ctx, lines)
        ctx2 = self._emit_alias_writeback(v, new_v, env2, lines, ctx2)
        lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
        return lines

    def _compile_pure_append(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
        is_prepend: bool = False,
    ) -> list[str]:
        expr_toks: list[Tok] = st.data["expr"]
        tgt_toks: list[Tok] = st.data["target"]
        sym: Symbol | None = st.data.get("sym")
        line = st.line

        tgt_var = next((t.val for t in tgt_toks if t.kind == "var"), None)
        if tgt_var is None:
            raise CompileError(f"Expected target `<var>` in Append/Prepend: {tok_str(tgt_toks)}", source=self.source, line=line)
        tgt_e = env.get(tgt_var, sanitize_ident(tgt_var))
        tgt_ty = env.get(f"_ty_{tgt_var}", "")
        val_e = self.expr.compile_expr(expr_toks, env, line)
        new_v = sanitize_ident(tgt_var)
        env2 = dict(env)
        env2[tgt_var] = new_v

        rhs = self._compile_append_rhs(tgt_e, tgt_ty, val_e, expr_toks, sym, env, line, is_prepend=is_prepend)
        lines: list[str] = []
        ctx2 = self._emit_assign(tgt_var, new_v, rhs, ctx, lines)
        ctx2 = self._emit_alias_writeback(tgt_var, new_v, env2, lines, ctx2)
        lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
        return lines

    def _compile_pure_inc_dec(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        is_inc: bool,
        ctx: _PureCtx,
    ) -> list[str]:
        tgt_toks: list[Tok] = st.data["target"]
        expr_toks: list[Tok] = st.data["expr"]
        line = st.line
        delta = self.expr.compile_expr(expr_toks, env, line)
        op = "+" if is_inc else "-"

        # Bare state-struct field inc/dec (`Increase <a>state field</a> by one`)
        if len(tgt_toks) == 1 and tgt_toks[0].kind == "ref":
            fsym = self.reg.resolve_tok(tgt_toks[0], line, required=False)
            st_var = env.get("_state_struct_var")
            st_ty = env.get("_state_struct_type", "")
            if (
                fsym is not None
                and fsym.field_name
                and st_var
                and fsym.member_of
                and fsym.member_of.split(".")[-1] == st_ty.split(".")[-1]
            ):
                st_e = env.get(st_var, sanitize_ident(st_var))
                new_st = sanitize_ident(st_var)
                env2 = dict(env)
                env2[st_var] = new_st
                lines: list[str] = []
                ctx2 = self._emit_assign(st_var, new_st, f"{{ {st_e} with {fsym.field_name} := {st_e}.{fsym.field_name} {op} {delta} }}", ctx, lines)
                lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
                return lines

        # Possessive struct field inc/dec (`Increase <obj>'s <field> by <delta>`)
        if len(tgt_toks) >= 2 and tgt_toks[0].kind == "var" and tgt_toks[1].kind == "text" and tgt_toks[1].val.lstrip().startswith("'s"):
            obj_var = tgt_toks[0].val
            obj_e = env.get(obj_var, sanitize_ident(obj_var))
            fld_ref = next((t for t in tgt_toks[1:] if t.kind == "ref"), None)
            fld_name = None
            if fld_ref is not None:
                fsym = self.reg.resolve_tok(fld_ref, line, required=False)
                if fsym is not None and fsym.field_name:
                    fld_name = fsym.field_name
            if fld_name is None:
                raw_fld = " ".join(t.val for t in tgt_toks[1:] if t.kind in ("text", "ref")).replace("'s", "").strip()
                fld_name = sanitize_ident(raw_fld)
            new_obj = sanitize_ident(obj_var)
            env2 = dict(env)
            env2[obj_var] = new_obj
            lines = []
            ctx2 = self._emit_assign(obj_var, new_obj, f"{{ {obj_e} with {fld_name} := {obj_e}.{fld_name} {op} {delta} }}", ctx, lines)
            ctx2 = self._emit_alias_writeback(obj_var, new_obj, env2, lines, ctx2)
            lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
            return lines

        v = next((t.val for t in tgt_toks if t.kind == "var"), None)
        if v is None:
            raise CompileError(f"Expected `<var>` in Increase/Decrease: {tok_str(tgt_toks)}", source=self.source, line=line)
        ve = env.get(v, sanitize_ident(v))
        new_v = sanitize_ident(v)
        env2 = dict(env)
        env2[v] = new_v
        lines = []
        ctx2 = self._emit_assign(v, new_v, f"{ve} {op} {delta}", ctx, lines)
        lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
        return lines

    def _compile_pure_mut_op(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        v, new_v, rhs = self._compile_mut_op_rhs(st, env)
        env2 = dict(env)
        env2[v] = new_v
        lines: list[str] = []
        ctx2 = self._emit_assign(v, new_v, rhs, ctx, lines)
        ctx2 = self._emit_alias_writeback(v, new_v, env2, lines, ctx2)
        lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
        return lines

    def _extract_bracket_index_expr(self, toks: list[Tok], env: dict[str, str], line: int) -> str:
        inner = [Tok(t.kind, t.val, dict(t.meta)) for t in toks[1:]]
        if inner and inner[0].kind == "text":
            inner[0].val = inner[0].val.lstrip().lstrip("[").strip()
        if inner and inner[-1].kind == "text":
            inner[-1].val = inner[-1].val.rstrip().rstrip("]").strip()
        inner = [t for t in inner if t.kind != "text" or t.val]
        idx_e = self.expr.compile_expr(inner, env, line)
        idx_ty = self.expr._infer_toks_type(inner, env, line)
        if idx_ty == "Option Nat":
            return f"({idx_e}.getD 0)"
        return idx_e

    def _compile_pure_call_stmt(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        sym: Symbol = st.data["sym"]
        toks: list[Tok] = st.data["toks"]
        line = st.line
        vs = [t.val for t in toks if t.kind == "var"]
        fn = self.expr._fn_name_for(sym)
        env2 = dict(env)

        if sym.effect == "mut-pos":
            # Void mut-pos call (e.g. `Skip filler within <input> given <position>` or `collect ... that are <pred> from <input> given <position>`)
            pos_var = vs[-1]
            seq_var = vs[-2] if len(vs) >= 2 else vs[0]
            seq_e = env.get(seq_var, sanitize_ident(seq_var))
            pos_e = env.get(pos_var, sanitize_ident(pos_var))
            pos_base = sanitize_ident(pos_var)
            skip_pred = sym.unit_meta.get("collect_while_skip") if sym.unit_meta else None
            if skip_pred:
                # Keep pre-skip `pos_e` distinct so `collectWhile_ge` and `collectWhile_stop` can reference both.
                cand_skip = f"{pos_base}AfterSkip"
                new_pos = f"next{pos_base[0].upper()}{pos_base[1:]}AfterSkip" if pos_e == cand_skip else cand_skip
            else:
                new_pos = pos_base
            env2[pos_var] = new_pos
            pred_expr = self._extract_inline_char_pred(toks, env, line)
            raw_call = f"{fn} ({pred_expr}) {seq_e} {pos_e}" if pred_expr is not None else f"{fn} {seq_e} {pos_e}"
            call_e = f"({raw_call}).2" if sym.return_type not in ("", "Unit") else raw_call
            lines: list[str] = []
            ctx2 = self._emit_assign(pos_var, new_pos, call_e, ctx, lines, force_let=bool(skip_pred))
            if skip_pred:
                seq_ty = env.get(f"_ty_{seq_var}", "")
                seq_list_e = to_chars_expr(seq_e, seq_ty, env)
                env2[f"_last_skip_pred_{pos_var}"] = str(skip_pred)
                env2[f"_last_skip_seq_{pos_var}"] = seq_list_e
                env2[f"_last_skip_prev_{pos_var}"] = pos_e
                if self._while_rec is not None:
                    lines.append(
                        f"have : {pos_e} ≤ {new_pos} := Bikeshed2Lean.collectWhile_ge ({skip_pred}) {seq_list_e} {pos_e}"
                    )
            lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
            return lines

        # State-machine call with named args: `<call> <input> with <e1> as <p1> and <e2> as <p2>`
        if sym.kind == "state-machine" or sym.effect == "state-machine":
            call_e, target_var = self._compile_named_state_machine_call(sym, toks, env, line)
            sm_tmp = "machineResult"
            env_fld = (sym.unit_meta or {}).get("primary_env_field") or (target_var or "record")
            lines = [f"let {sm_tmp} := {call_e}"]
            env2["_last_errors"] = f"{sm_tmp}.errors"
            ctx2 = ctx
            if target_var:
                new_t = sanitize_ident(target_var)
                ctx2 = self._emit_assign(target_var, new_t, f"{sm_tmp}.env.{env_fld}", ctx2, lines)
                env2[target_var] = new_t
                ctx2 = self._emit_alias_writeback(target_var, new_t, env2, lines, ctx2)
            elif self.non_ctx_params:
                p0 = self.non_ctx_params[0].name
                new_t = sanitize_ident(p0)
                ctx2 = self._emit_assign(p0, new_t, f"{sm_tmp}.env.{env_fld}", ctx2, lines)
                env2[p0] = new_t
            lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
            return lines

        # `<op-ref> <val_expr> to <tgt_var>` (e.g. `Push <expr> to <queue>`, `Restore <item> to <queue>`)
        to_split = _split_at_last_to(toks[1:])
        if to_split is not None:
            val_toks, tgt_toks = to_split
            tgt_vars = [t.val for t in tgt_toks if t.kind == "var"]
            if len(tgt_vars) == 1 and val_toks:
                tgt_var = tgt_vars[0]
                tgt_e = env.get(tgt_var, sanitize_ident(tgt_var))
                tgt_ty = env.get(f"_ty_{tgt_var}", "")
                val_e = self.expr.compile_expr(val_toks, env, line)
                if val_e == "none":
                    elem_ty = list_elem_type(tgt_ty, self.reg)
                    if not elem_ty and tgt_ty:
                        t_parts = tgt_ty.strip().split()
                        if len(t_parts) == 2:
                            elem_ty = t_parts[1]
                    if elem_ty:
                        elem_s = f"({elem_ty})" if " " in elem_ty else elem_ty
                        val_e = f"none : Option {elem_s}"
                exp_ps = [p for p in sym.params if not p.implicit and not p.instance and not is_proof_param(p)]
                if (
                    sym.effect != "mut-self"
                    and len(exp_ps) == 2
                    and tgt_ty
                    and exp_ps[1].type.strip().split(".")[-1] == tgt_ty.strip().split(".")[-1]
                    and exp_ps[0].type.strip().split(".")[-1] != tgt_ty.strip().split(".")[-1]
                ):
                    call_e = f"{fn} ({val_e}) {tgt_e}"
                else:
                    call_e = f"{fn} {tgt_e} ({val_e})"
                new_v = sanitize_ident(tgt_var)
                env2[tgt_var] = new_v
                lines = []
                ctx2 = self._emit_assign(tgt_var, new_v, call_e, ctx, lines)
                ctx2 = self._emit_alias_writeback(tgt_var, new_v, env2, lines, ctx2)
                lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
                return lines

        # Tuple-returning imperative call (e.g. `read N items from <queue>`, `process a queue with ...`)
        unpacked = self._try_compile_tuple_unpack(
            sym,
            toks,
            None,
            rest,
            env,
            line,
            ctx=ctx,
        )
        if unpacked is not None:
            return unpacked

        # `mut-self` call targeting `this's <slot>` or `<var>`
        if sym.effect == "mut-self":
            tgt_var = vs[0] if vs else None
            if tgt_var is None:
                for i_t in range(len(toks)):
                    sh = _resolve_this_slot(toks[i_t:], self.reg, line)
                    if sh is not None:
                        tgt_var = sh[0]
                        break
            if tgt_var is not None:
                call_e = self.expr.compile_expr(toks, env, line)
                new_v = sanitize_ident(tgt_var)
                env2[tgt_var] = new_v
                lines = []
                ctx2 = self._emit_assign(tgt_var, new_v, call_e, ctx, lines)
                ctx2 = self._emit_alias_writeback(tgt_var, new_v, env2, lines, ctx2)
                lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
                return lines

        if len(vs) >= 1:
            call_txt = " ".join(t.val.lower() for t in toks if t.kind == "text")
            if re.search(r"\bto\b", call_txt) and len(vs) >= 2:
                tgt_var = vs[-1]
                val_e = env.get(vs[0], sanitize_ident(vs[0]))
                tgt_e = env.get(tgt_var, sanitize_ident(tgt_var))
                call_e = f"{fn} {tgt_e} {val_e}"
            else:
                tgt_var = vs[0]
                call_e = self.expr.compile_expr(toks, env, line)
            new_v = sanitize_ident(tgt_var)
            env2[tgt_var] = new_v
            lines = []
            ctx2 = self._emit_assign(tgt_var, new_v, call_e, ctx, lines)
            ctx2 = self._emit_alias_writeback(tgt_var, new_v, env2, lines, ctx2)
            lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
            return lines

        raise CompileError(f"Unsupported call statement for '{sym.local_name}': {tok_str(toks)}", source=self.source, line=line)

    def _compile_named_state_machine_call(
        self,
        sym: Symbol,
        toks: list[Tok],
        env: dict[str, str],
        line: int,
    ) -> tuple[str, str | None]:
        """Compile `<sm-ref> <input_expr> with <v1> as <p1> and <v2> as <p2>` using `sym.params` defaults."""
        umeta = sym.unit_meta or {}
        has_inv = bool(umeta.get("has_inv_witness"))
        fn = str(umeta["inv_driver_name"]) if has_inv else self.expr._fn_name_for(sym)
        # Drop up through the `<sm-ref>` token
        sm_idx = next(
            (
                i
                for i, t in enumerate(toks)
                if t.kind == "ref"
                and (rs := self.reg.resolve_tok(t, line, required=False)) is not None
                and rs.id == sym.id
            ),
            0,
        )
        rest = list(toks[sm_idx + 1 :])
        if rest and rest[0].kind == "text":
            stripped_on = re.sub(r"^(?:on|with)(?:\s+|$)", "", rest[0].val.lstrip(), flags=re.I)
            if stripped_on != rest[0].val.lstrip():
                if stripped_on:
                    rest[0] = Tok("text", stripped_on)
                else:
                    rest.pop(0)
        # Split on `with` into `(input_toks, named_toks)`
        with_idx = next((i for i, t in enumerate(rest) if t.kind == "text" and re.search(r"\bwith\b", t.val, flags=re.I)), None)
        if with_idx is not None:
            m_w = re.search(r",?\s*\bwith\b(?:\s+|$)", rest[with_idx].val, flags=re.I)
            assert m_w is not None
            pre = rest[with_idx].val[: m_w.start()].strip().rstrip(",").strip()
            post = rest[with_idx].val[m_w.end() :].strip()
            in_toks = rest[:with_idx] + ([Tok("text", pre)] if pre else [])
            named_toks = ([Tok("text", post)] if post else []) + rest[with_idx + 1 :]
        else:
            in_toks = rest
            named_toks = []

        in_expr = self.expr.compile_expr(in_toks, env, line)
        # Parse `<val> as <param-ref-or-text>` pairs separated by `and` / `,`
        named_vals: dict[str, str] = {}
        named_raw_vars: dict[str, str] = {}
        target_var: str | None = None
        if named_toks:
            pairs: list[list[Tok]] = []
            cur: list[Tok] = []
            for t in named_toks:
                if t.kind == "text":
                    parts = re.split(r"(?:,\s*(?:and(?:\s+|$))?|(?:\s+|^)\band\b(?:\s+|$))", t.val, flags=re.I)
                    for pi, part in enumerate(parts):
                        if pi > 0 and cur:
                            pairs.append(cur)
                            cur = []
                        if part.strip():
                            cur.append(Tok("text", part.strip()))
                else:
                    cur.append(t)
            if cur:
                pairs.append(cur)
            for pair in pairs:
                val_toks = self.expr._toks_before_re(pair, r"\bas\b")
                p_toks = self.expr._toks_after_re(pair, r"\bas\b")
                if val_toks and p_toks:
                    p_raw = " ".join(x.val for x in p_toks if x.kind in ("text", "ref", "var")).strip()
                    p_key = sanitize_ident(p_raw).lower()
                    val_e = self.expr.compile_expr(val_toks, env, line)
                    named_vals[p_key] = val_e
                    sh = _resolve_this_slot(val_toks, self.reg, line)
                    if sh is not None and not sh[1]:
                        target_var = sh[0]
                        named_raw_vars[p_key] = sh[0]
                    elif len(val_toks) == 1 and val_toks[0].kind == "var":
                        target_var = val_toks[0].val
                        named_raw_vars[p_key] = val_toks[0].val

        # Assemble arguments in `sym.params` order: [inj_expr] [ctx_params] [invariants] [input] [named optional params] [named non-default proof params]
        ctx_names = {cp.name for cp in sym.context_params}
        args: list[str] = []
        if has_inv:
            inj_expr = umeta.get("inv_default_inj_expr")
            if inj_expr:
                args.append(str(inj_expr))
        for cp in sym.context_params:
            if cp.name in env:
                args.append(env[cp.name])
        if has_inv:
            args.append(env.get("_inv_w_var", "invariants"))
        exp_ps = [p for p in sym.params if not p.implicit and not p.instance and not is_proof_param(p) and p.name not in ctx_names]
        param_map: dict[str, str] = {}
        ty_map: dict[str, str] = {}
        opt_param_vals: dict[str, str] = {}
        use_named_opt = sym.manual is None and any(p.default is not None for p in exp_ps[1:])
        for pi, p in enumerate(exp_ps):
            if pi == 0:
                args.append(in_expr)
                param_map[p.name] = in_expr
                ty_map[p.name] = p.type
                opt_param_vals[p.name] = in_expr
                continue
            pk = p.name.lower()
            if pk in named_vals:
                ve_raw = named_vals[pk]
                if p.type.startswith("Option ") and not ve_raw.startswith("some ") and not ve_raw.startswith("(some ") and ve_raw != "none":
                    ve_opt = f"some {ve_raw}" if re.match(r"^[A-Za-z_][A-Za-z0-9_.']*$", ve_raw) else f"some ({ve_raw})"
                    ve_pos = f"(some ({ve_raw}))"
                else:
                    ve_opt = ve_raw
                    ve_pos = ve_raw
                param_map[p.name] = ve_pos
                ty_map[p.name] = p.type
                opt_param_vals[p.name] = ve_opt
                is_def = p.default is not None and ve_opt.strip() == p.default.strip()
                if use_named_opt:
                    if not is_def:
                        args.append(f"({p.name} := {ve_opt})")
                else:
                    args.append(ve_pos)
            elif p.default is not None:
                param_map[p.name] = p.default
                ty_map[p.name] = p.type
                opt_param_vals[p.name] = p.default
                if not use_named_opt:
                    args.append(p.default)
            elif p.type.startswith("Option "):
                param_map[p.name] = "none"
                ty_map[p.name] = p.type
                opt_param_vals[p.name] = "none"
                args.append(f"({p.name} := none)" if use_named_opt else "none")
            else:
                param_map[p.name] = "default"
                ty_map[p.name] = p.type
                opt_param_vals[p.name] = "default"
                args.append(f"({p.name} := default)" if use_named_opt else "default")
        if has_inv:
            pre_ps: list[ParamSpec] = list(umeta.get("inv_pre_params") or [])
            sa_simp_defs: list[str] = list(umeta.get("inv_sa_simp_defs") or [])
            inv_sa_fn: str = str(umeta.get("inv_sa_fn") or (sa_simp_defs[0] if sa_simp_defs else ""))
            inv_sa_states: set[str] = set(umeta.get("inv_sa_states") or [])
            inv_sa_state_props: dict[str, str] = dict(umeta.get("inv_sa_state_props") or {})
            inv_opt_state_param: str = str(umeta.get("inv_opt_state_param") or "")
            inv_struct_preds: list[str] = list(umeta.get("inv_struct_preds") or [])
            inv_struct_fn: str = str(umeta.get("inv_struct_fn") or "")
            inv_direct_preds: list[str] = list(umeta.get("inv_direct_preds") or [])
            inv_struct_deps: list[str] = list(umeta.get("inv_struct_deps") or [])
            inv_hyps: list[str] = [v for k, v in env.items() if k.startswith("_inv_hyp_")]
            use_named_proofs = use_named_opt or any(pp.default is not None for pp in pre_ps)

            def _emit_proof(pp: ParamSpec, proof_expr: str) -> None:
                if use_named_proofs:
                    cleaned = proof_expr[1:-1] if (proof_expr.startswith("(by ") and proof_expr.endswith(")")) else proof_expr
                    args.append(f"({pp.name} := {cleaned})")
                else:
                    args.append(proof_expr)

            def _extract_state_ctor(val: str) -> str | None:
                s = val.strip()
                while s.startswith("(") and s.endswith(")"):
                    s = s[1:-1].strip()
                m_c = re.match(r"^some\s+\(?(?:[A-Za-z_][A-Za-z0-9_']*\.)?\.?([A-Za-z_][A-Za-z0-9_']*)\)?$", s)
                return m_c.group(1) if m_c else None

            def _is_concrete_simp_arg(val: str) -> bool:
                s = val.strip()
                while s.startswith("(") and s.endswith(")"):
                    s = s[1:-1].strip()
                return s == "none" or s.startswith("some ") or s in ("true", "false")

            def _entry_auto_trivial() -> bool:
                if not inv_opt_state_param:
                    return False
                st_val = opt_param_vals.get(inv_opt_state_param, "")
                if st_val.strip() == "none":
                    return True
                ctor = _extract_state_ctor(st_val)
                if ctor is None:
                    return False
                if ctor not in inv_sa_states:
                    return True
                sa_prop = inv_sa_state_props.get(ctor, "")
                m_eq = re.match(
                    r"^([A-Za-z_][A-Za-z0-9_.']*)\s+env\.([A-Za-z_][A-Za-z0-9_']*)\s*=\s*(true|false)$",
                    sa_prop.strip(),
                )
                if m_eq:
                    pred_nm, env_fld, _ = m_eq.groups()
                    psym = self.reg.by_local_name.get(pred_nm) or self.reg.by_lean_name.get(pred_nm)
                    sf = (psym.unit_meta or {}).get("single_field_pred") if psym is not None else None
                    if sf:
                        passed_val = opt_param_vals.get(env_fld, "")
                        m_var = re.match(r"^some\s+\(?([A-Za-z_][A-Za-z0-9_']*)\)?$", passed_val.strip())
                        vnm = (
                            m_var.group(1)
                            if m_var
                            else (passed_val.strip() if re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", passed_val.strip()) else "")
                        )
                        if vnm and env.get(f"_field_val_{vnm}_{sf}", "").startswith("."):
                            return True
                return False

            def _entry_proof() -> str:
                e_arms: list[str] = []
                if inv_sa_fn:
                    e_arms.append(f"(simp_all +zetaDelta [{inv_sa_fn}]; done)")
                    if inv_struct_preds:
                        e_arms.append(f"(simp_all +zetaDelta [{inv_sa_fn}, {', '.join(inv_struct_preds)}]; done)")
                if sa_simp_defs and sa_simp_defs != [inv_sa_fn]:
                    e_arms.append(f"(simp_all +zetaDelta [{', '.join(sa_simp_defs)}]; done)")
                e_arms.append("decide")
                return f"(by first | {' | '.join(e_arms)})"

            def _inv_proof() -> str:
                anchor = "".join(f"have := {h}; " for h in inv_hyps)
                i_arms: list[str] = ["(simp_all +zetaDelta; done)"]
                if inv_struct_fn:
                    i_arms.append(f"(simp_all +zetaDelta [{inv_struct_fn}]; done)")
                    if inv_direct_preds:
                        direct_list = [inv_struct_fn] + [d for d in inv_direct_preds if d != inv_struct_fn]
                        i_arms.append(f"(simp_all +zetaDelta [{', '.join(direct_list)}]; done)")
                if inv_struct_deps and inv_struct_deps != [inv_struct_fn]:
                    i_arms.append(f"(simp_all +zetaDelta [{', '.join(inv_struct_deps)}]; done)")
                return f"(by {anchor}first | {' | '.join(i_arms)})"

            for pp in pre_ps:
                goal = pp.type
                for pnm, aexpr in param_map.items():
                    goal = re.sub(rf"\b{re.escape(pnm)}\b", aexpr, goal)
                if goal.startswith("Option.elim none "):
                    if pp.default != "by trivial":
                        _emit_proof(pp, "trivial")
                    continue
                if pp.default == "by simp":
                    referenced = [pnm for pnm in opt_param_vals if re.search(rf"\b{re.escape(pnm)}\b", pp.type)]
                    if referenced and all(_is_concrete_simp_arg(opt_param_vals[pnm]) for pnm in referenced):
                        continue
                if pp.name == "entryStateValid":
                    if pp.default == "by trivial" and _entry_auto_trivial():
                        continue
                    if inv_sa_fn or sa_simp_defs:
                        _emit_proof(pp, _entry_proof())
                        continue
                if goal.startswith("Option.elim (some ("):
                    m_sv = re.match(r"^Option\.elim\s+\(some\s+\(([A-Za-z_][A-Za-z0-9_']*)\)\)", goal)
                    if m_sv and f"_inv_hyp_{m_sv.group(1)}" in env and f"_inv_stale_{m_sv.group(1)}" not in env:
                        _emit_proof(pp, env[f"_inv_hyp_{m_sv.group(1)}"])
                    elif inv_struct_fn and inv_struct_fn in pp.type:
                        _emit_proof(pp, _inv_proof())
                    else:
                        _emit_proof(pp, self.expr.synthesize_call_proof_arg(pp.type, param_map, ty_map, env))
                elif inv_struct_fn and inv_struct_fn in pp.type:
                    _emit_proof(pp, _inv_proof())
                else:
                    _emit_proof(pp, self.expr.synthesize_call_proof_arg(pp.type, param_map, ty_map, env))
        return f"({fn} {' '.join(args)})", target_var

    def _try_compile_option_none_if(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str] | None:
        """Unwrap `Option T` via `match v with | none => <then> | some v' => <rest>` when `If <v> is <none-const>, <exit>`."""
        cond = st.data["cond"]
        then_body: list[Stmt] = st.data["then"]
        else_body: list[Stmt] = st.data["else"]
        if else_body or not rest or not then_body:
            return None
        if then_body[-1].kind not in ("return", "return_failure", "throw", "break", "continue"):
            return None
        if not (isinstance(cond, tuple) and len(cond) == 2 and cond[0] == "raw"):
            return None
        ctoks: list[Tok] = cond[1]
        # Must be a single `<var> is <none-ref-or-null>` clause (no `and`/`or`)
        if any(t.kind == "text" and re.search(r"\b(?:and|or)\b", t.val, flags=re.I) for t in ctoks):
            return None
        if not (len(ctoks) >= 2 and ctoks[0].kind == "var" and ctoks[1].kind == "text" and re.match(r"^\s*is\b", ctoks[1].val, flags=re.I)):
            return None
        if re.match(r"^\s*is\s+not\b", ctoks[1].val, flags=re.I):
            return None
        v = ctoks[0].val
        v_ty = env.get(f"_ty_{v}", "")
        if not v_ty.startswith("Option "):
            return None
        rhs_toks = ExprCompiler._toks_after_re(ctoks, r"\bis\b")
        rhs_refs = [t for t in rhs_toks if t.kind == "ref"]
        rhs_txt = " ".join(t.val.lower() for t in rhs_toks if t.kind == "text").strip(" .")
        is_none = False
        if rhs_txt in ("null", "nothing") and not rhs_refs:
            is_none = True
        elif len(rhs_refs) == 1 and not any(t.kind in ("var", "code", "cp", "byte") for t in rhs_toks):
            rs = self.reg.resolve_tok(rhs_refs[0], st.line, required=False)
            if rs is not None and rs.manual == "none":
                is_none = True
        if not is_none:
            return None

        ve = env.get(v, sanitize_ident(v))
        inner_ty = v_ty[len("Option ") :].strip()
        none_lines = self._compile_pure_seq(then_body, dict(env), ctx=ctx)
        some_env = dict(env)
        some_ctx = ctx
        pre_mut: list[str] = []
        if _stmts_mention_var(rest, v) or (ctx.loop_state_vars is not None and v in ctx.loop_state_vars):
            unwrapped = sanitize_ident(v)
            if ctx.in_do and unwrapped in ctx.active_muts:
                unwrapped = f"unwrapped{unwrapped[0].upper()}{unwrapped[1:]}"
            some_env[v] = unwrapped
            some_env[f"_ty_{v}"] = inner_ty
            some_env[f"_ty_{unwrapped}"] = inner_ty
            some_pat = unwrapped
            if ctx.in_do:
                loc_muts = self._find_do_mut_vars(
                    rest,
                    some_env,
                    exclude_vars=ctx.term_vars,
                    falls_through_end=(ctx.is_subblock or ctx.in_for_loop or self.effect in ("mut-self", "mut-pos")),
                )
                sub_scope = ctx.scope_muts | frozenset(loc_muts)
                sub_active = set(ctx.active_muts)
                if unwrapped in loc_muts and unwrapped not in sub_active:
                    pre_mut.append(f"let mut {unwrapped} := {unwrapped}")
                    sub_active.add(unwrapped)
                some_ctx = replace(ctx, scope_muts=sub_scope, active_muts=frozenset(sub_active))
        else:
            some_pat = "_"
        some_lines = pre_mut + self._compile_pure_seq(rest, some_env, ctx=some_ctx)
        out = [f"match {ve} with", "| none =>"]
        out.extend("  " + ln for ln in (none_lines or ["pure ()"]))
        out.append(f"| some {some_pat} =>")
        out.extend("  " + ln for ln in (some_lines or ["pure ()"]))
        return out

    @staticmethod
    def _stmts_use_payload(stmts: list[Stmt]) -> bool:
        """Return True if `stmts` contains any possessive `'s` access (potentially reading a matched variant's payload)."""
        for st in stmts:
            for val in st.data.values():
                if isinstance(val, list):
                    for item in val:
                        if isinstance(item, Tok) and item.kind == "text" and "'s" in item.val:
                            return True
                        if isinstance(item, Stmt) and ImperativeCompiler._stmts_use_payload([item]):
                            return True
                        if isinstance(item, dict) and "body" in item and ImperativeCompiler._stmts_use_payload(item["body"]):
                            return True
        return False

    def _try_compile_variant_if(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str] | None:
        """Emit `match <var> with | .<ctor> [<payload>] => ... | _ => ...` for inductive/variant constructor guards."""
        cond = st.data["cond"]
        then_body: list[Stmt] = st.data["then"]
        else_body: list[Stmt] = st.data["else"]
        if not (isinstance(cond, tuple) and len(cond) == 2 and cond[0] == "raw"):
            return None
        ctoks: list[Tok] = cond[1]
        # Exclude compound `and` conditions (`or` is allowed inside `one or more`)
        if any(t.kind == "text" and re.search(r"\band\b", t.val, flags=re.I) for t in ctoks):
            return None
        if not (len(ctoks) >= 2 and ctoks[0].kind == "var" and ctoks[1].kind == "text" and re.match(r"^\s*is(?:\s+not)?\b", ctoks[1].val, flags=re.I)):
            return None
        neg = bool(re.match(r"^\s*is\s+not\b", ctoks[1].val, flags=re.I))
        v = ctoks[0].val
        ve = env.get(v, sanitize_ident(v))
        v_ty = env.get(f"_ty_{v}", "")
        if not v_ty or v_ty.startswith("Option ") or v_ty.startswith("List "):
            return None

        rhs_toks = ExprCompiler._toks_after_re(ctoks, r"\bis(?:\s+not)?\b")
        rhs_refs = [t for t in rhs_toks if t.kind == "ref"]
        rhs_full = " ".join(t.val.lower() for t in rhs_toks if t.kind in ("text", "ref")).strip(" .")

        ctor_name: str | None = None
        payload_mode: str = "none"  # none | payload | rebind
        payload_ty: str = ""

        # Case 1: `<var> is [not] one or more <noun>` (list-payload variant of a non-List inductive)
        if re.match(r"^one\s+or\s+more\b", rhs_full):
            sum_sym = self.reg.find_sum_type(v_ty)
            if sum_sym is not None and sum_sym.ctors:
                list_c = next((c for c in sum_sym.ctors if c.is_list), None)
                if list_c is not None:
                    ctor_name = list_c.ctor
                    payload_ty = list_c.payload_type or ""
                    payload_mode = "rebind"
            if ctor_name is None:
                noun = re.sub(r"^one\s+or\s+more\s+", "", rhs_full).strip()
                ctor_name = sanitize_ident(noun.split()[0]) if noun else "items"
                ty_parts = v_ty.split()
                payload_ty = f"List {ty_parts[1]}" if len(ty_parts) >= 2 else ""
                payload_mode = "rebind"
        # Case 2: `<var> is [not] [a|an] <ctor-ref>`
        elif len(rhs_refs) == 1 and not any(t.kind in ("var", "code", "cp", "byte") for t in rhs_toks):
            rs = self.reg.resolve_tok(rhs_refs[0], st.line, required=False)
            if rs is not None and rs.ctor:
                is_param_inductive = (" " in v_ty) or (rs.value_type is not None)
                if is_param_inductive:
                    ctor_name = rs.ctor
                    if rs.value_type:
                        payload_mode = "payload"
                        payload_ty = rs.value_type

        if ctor_name is None:
            return None

        then_exits = self._always_exits(then_body)
        muts_in = {
            sanitize_ident(v)
            for v in _split_top_vars(
                then_body + else_body,
                self.reg,
                state_struct_var=self.state_struct_var,
                state_struct_type=self.state_struct_type,
            )
        }
        # In `Id.run do`, compile non-tail variant `if` flat so subsequent statements are never duplicated or staircased,
        # except inside `while` when a branch mutates a `termination_by` var (which must stay CPS).
        flat_do = (
            ctx.in_do
            and bool(rest)
            and not (self._while_rec is not None and bool(muts_in & ctx.term_vars))
            and not (not else_body and then_exits and len(rest) == 1 and rest[0].kind in ("return", "return_failure", "throw"))
        )
        if flat_do:
            t_stmts = then_body
            e_stmts = else_body
        else:
            t_stmts = then_body if (not rest or then_exits) else (then_body + rest)
            e_stmts = else_body if not rest else (else_body + rest)

        t_env = dict(env)
        e_env = dict(env)
        pat_str = f".{ctor_name}"
        if not neg:
            if payload_mode == "payload":
                if self._stmts_use_payload(t_stmts):
                    pv = "payload"
                    pat_str = f".{ctor_name} {pv}"
                    t_env[f"_payload_{ve}"] = pv
                    t_env[f"_payload_ty_{ve}"] = payload_ty
                    t_env["_last_matched_payload"] = pv
                    t_env["_last_matched_payload_ty"] = payload_ty
                    t_env["_last_matched_var"] = v
                    t_env["_last_matched_variant"] = ctor_name
                else:
                    pat_str = f".{ctor_name} _"
            elif payload_mode == "rebind":
                if _stmts_mention_var(t_stmts, v):
                    rv = sanitize_ident(v)
                    active_vals = {val for k, val in env.items() if not k.startswith("_")} | set(ctx.active_muts)
                    if rv == ve or rv in ctx.active_muts:
                        # Avoid shadowing the matched scrutinee or an active `let mut` var.
                        cand = sanitize_ident(ctor_name) if ctor_name else ""
                        if cand and cand != ve and cand not in active_vals:
                            rv = cand
                        elif cand:
                            rv = f"matched{cand[0].upper() + cand[1:]}"
                        else:
                            rv = "matchedPayload"
                    pat_str = f".{ctor_name} {rv}"
                    t_env[v] = rv
                    if payload_ty:
                        t_env[f"_ty_{v}"] = payload_ty
                        t_env[f"_ty_{rv}"] = payload_ty
                else:
                    pat_str = f".{ctor_name} _"
        else:
            if payload_mode in ("payload", "rebind"):
                pat_str = f".{ctor_name} _"

        if flat_do:
            t_loc = self._find_do_mut_vars(t_stmts, t_env, exclude_vars=ctx.term_vars, falls_through_end=True)
            e_loc = self._find_do_mut_vars(e_stmts, e_env, exclude_vars=ctx.term_vars, falls_through_end=True)
            t_lines = self._compile_pure_seq(t_stmts, t_env, ctx=replace(ctx, is_subblock=True, scope_muts=ctx.scope_muts | frozenset(t_loc)))
            e_lines = self._compile_pure_seq(e_stmts, e_env, ctx=replace(ctx, is_subblock=True, scope_muts=ctx.scope_muts | frozenset(e_loc)))
        else:
            t_lines = self._compile_pure_seq(t_stmts, t_env, ctx=ctx)
            e_lines = self._compile_pure_seq(e_stmts, e_env, ctx=ctx)
        if ctx.in_do:
            if not t_lines:
                t_lines = ["pure ()"]
            if not e_lines:
                e_lines = ["pure ()"]
        if neg:
            out = [f"match {ve} with", f"| {pat_str} =>"]
            out.extend("  " + ln for ln in e_lines)
            out.append("| _ =>")
            out.extend("  " + ln for ln in t_lines)
        else:
            out = [f"match {ve} with", f"| {pat_str} =>"]
            out.extend("  " + ln for ln in t_lines)
            if len(e_lines) == 1 and e_lines[0] == "pure ()":
                out.append("| _ => pure ()")
            else:
                out.append("| _ =>")
                out.extend("  " + ln for ln in e_lines)
        if flat_do:
            out.extend(self._compile_pure_seq(rest, self._invalidate_mutated_env(env, muts_in), ctx=ctx))
        return out

    def _compile_pure_if(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        opt_m = self._try_compile_option_none_if(st, rest, env, ctx=ctx)
        if opt_m is not None:
            return opt_m
        var_m = self._try_compile_variant_if(st, rest, env, ctx=ctx)
        if var_m is not None:
            return var_m
        cond_e = self.expr.compile_cond(st.data["cond"], env, st.line)
        then_body: list[Stmt] = st.data["then"]
        else_body: list[Stmt] = st.data["else"]
        use_dite, dite_info = _extract_dite_refinements(st.data["cond"], env, self.expr, self.reg, st.line)
        has_branch_assert = any(s.kind == "assert" for s in then_body) or any(s.kind == "assert" for s in else_body)
        t_env = dict(env)
        e_env = dict(env)
        h_if = self._pick_branch_cond_name(env) if (use_dite or has_branch_assert) else ""
        if dite_info:
            self._apply_dite_branches(dite_info, h_if, t_env, e_env)

        def mk_hdr(lns: list[str]) -> str:
            return f"if {h_if} : ({cond_e}) then" if (h_if and self._branches_need_cond_proof(h_if, lns)) else f"if {cond_e} then"

        if ctx.in_do:
            def sub_ctx_for(sub_stmts: list[Stmt], sub_env: dict[str, str], sub_flag: bool) -> _PureCtx:
                loc = self._find_do_mut_vars(
                    sub_stmts,
                    sub_env,
                    exclude_vars=ctx.term_vars,
                    falls_through_end=sub_flag or ctx.in_for_loop or self.effect in ("mut-self", "mut-pos"),
                )
                return replace(ctx, is_subblock=sub_flag, scope_muts=ctx.scope_muts | frozenset(loc))

            branch_muts = {
                sanitize_ident(v)
                for v in _split_top_vars(
                    then_body + else_body,
                    self.reg,
                    state_struct_var=self.state_struct_var,
                    state_struct_type=self.state_struct_type,
                )
            }
            # Inside a `while` `let rec loop`, keep CPS branching whenever a branch mutates a `termination_by` var
            # so `decreasing_by` retains exact branch equations rather than an opaque `let mut` join point.
            if self._while_rec is not None and (branch_muts & ctx.term_vars):
                t_s = then_body if (not rest or self._always_exits(then_body)) else (then_body + rest)
                e_s = else_body if not rest else (else_body + rest)
                t_lines = self._compile_pure_seq(t_s, t_env, ctx=sub_ctx_for(t_s, t_env, ctx.is_subblock))
                e_lines = self._compile_pure_seq(e_s, e_env, ctx=sub_ctx_for(e_s, e_env, ctx.is_subblock))
                is_elif = not rest and len(else_body) == 1 and else_body[0].kind == "if"
                return self._emit_if_else_lines(mk_hdr(t_lines + e_lines), t_lines, e_lines, is_else_if_stmt=is_elif)

            # Dependent `if` guard whose `branchCondition` proof is referenced by `rest`:
            # Lean 4 `do` only binds `h : ¬c` inside an explicit `else`, not after a one-armed `if`.
            if rest and not else_body and self._always_exits(then_body) and h_if:
                e_lines_chk = self._compile_pure_seq(rest, e_env, ctx=sub_ctx_for(rest, e_env, ctx.is_subblock))
                if self._branches_need_cond_proof(h_if, e_lines_chk):
                    t_lines = self._compile_pure_seq(then_body, t_env, ctx=sub_ctx_for(then_body, t_env, False))
                    return self._emit_if_else_lines(f"if {h_if} : ({cond_e}) then", t_lines, e_lines_chk)

            # Non-tail `if` in `Id.run do`: emit branches inline (updating `let mut` vars) and continue to `rest` once!
            if rest:
                if self._always_exits(then_body) and self._always_exits(else_body):
                    t_lines = self._compile_pure_seq(then_body, t_env, ctx=sub_ctx_for(then_body, t_env, False))
                    e_lines = self._compile_pure_seq(else_body, e_env, ctx=sub_ctx_for(else_body, e_env, False))
                    return self._emit_if_else_lines(
                        mk_hdr(t_lines + e_lines), t_lines, e_lines, is_else_if_stmt=(len(else_body) == 1 and else_body[0].kind == "if")
                    )
                t_lines = self._compile_pure_seq(then_body, t_env, ctx=sub_ctx_for(then_body, t_env, True))
                e_lines_opt: list[str] | None = (
                    self._compile_pure_seq(else_body, e_env, ctx=sub_ctx_for(else_body, e_env, True)) if else_body else None
                )
                is_elif = bool(else_body) and len(else_body) == 1 and else_body[0].kind == "if"
                out = self._emit_if_else_lines(mk_hdr(t_lines + (e_lines_opt or [])), t_lines, e_lines_opt, is_else_if_stmt=is_elif)
                rest_env = self._invalidate_mutated_env(env, branch_muts)
                if not else_body and self._always_exits(then_body):
                    for k_e, v_e in e_env.items():
                        if k_e.startswith("_narrowed_vt_"):
                            rest_env[k_e] = v_e
                out.extend(self._compile_pure_seq(rest, rest_env, ctx=ctx))
                return out

            # Tail `if` in `Id.run do`:
            if not else_body and (ctx.is_subblock or ctx.in_for_loop or not self._always_exits(then_body)):
                t_lines = self._compile_pure_seq(then_body, t_env, ctx=sub_ctx_for(then_body, t_env, True))
                out = self._emit_if_else_lines(mk_hdr(t_lines), t_lines, None)
                if not (ctx.is_subblock or ctx.in_for_loop):
                    out.extend(self._compile_pure_seq([], self._invalidate_mutated_env(env, branch_muts), ctx=ctx))
                return out
            t_lines = self._compile_pure_seq(then_body, t_env, ctx=sub_ctx_for(then_body, t_env, ctx.is_subblock))
            e_lines = self._compile_pure_seq(else_body, e_env, ctx=sub_ctx_for(else_body, e_env, ctx.is_subblock))
            return self._emit_if_else_lines(
                mk_hdr(t_lines + e_lines), t_lines, e_lines, is_else_if_stmt=(len(else_body) == 1 and else_body[0].kind == "if")
            )

        # Plain expression mode (`in_do=False`, e.g. simple single-`if` functions or `forEachSkipLoop` callbacks)
        if not rest:
            t_lines = self._compile_pure_seq(then_body, t_env, ctx=ctx)
            e_lines = self._compile_pure_seq(else_body, e_env, ctx=ctx)
        elif not else_body and then_body and then_body[-1].kind in ("return", "return_failure", "throw", "break", "continue"):
            t_lines = self._compile_pure_seq(then_body, t_env, ctx=ctx)
            e_lines = self._compile_pure_seq(rest, e_env, ctx=ctx)
        else:
            t_lines = self._compile_pure_seq(then_body + rest, t_env, ctx=ctx)
            e_lines = self._compile_pure_seq(else_body + rest, e_env, ctx=ctx)

        is_elif = (not rest and len(else_body) == 1 and else_body[0].kind == "if") or (
            bool(rest) and not else_body and len(rest) == 1 and rest[0].kind == "if"
        )
        return self._emit_if_else_lines(mk_hdr(t_lines + e_lines), t_lines, e_lines, is_else_if_stmt=is_elif)

    def _compile_switch_dt_cond(
        self,
        target_e: str | None,
        target_toks: list[Tok] | None,
        target_ty: str,
        dt_spec: dict[str, Any],
        env: dict[str, str],
        line: int,
    ) -> str:
        dk = dt_spec["kind"]
        if dk == "range":
            assert target_e is not None and target_toks is not None
            lo_t: list[Tok] = dt_spec["lo"]
            hi_t: list[Tok] = dt_spec["hi"]
            if len(lo_t) == 1 and len(hi_t) == 1 and lo_t[0].kind == "cp" and hi_t[0].kind == "cp":
                lo_v, hi_v = int(lo_t[0].meta["int"]), int(hi_t[0].meta["int"])
                tn = char_to_nat_expr(target_e, target_ty, env)
                return f"(0x{lo_v:04X} ≤ {tn} && {tn} ≤ 0x{hi_v:04X})"
            if len(lo_t) == 1 and len(hi_t) == 1 and lo_t[0].kind == "byte" and hi_t[0].kind == "byte":
                lo_v, hi_v = int(lo_t[0].meta["int"]), int(hi_t[0].meta["int"])
                if target_ty == "UInt8":
                    return f"(0x{lo_v:02X} ≤ {target_e} && {target_e} ≤ 0x{hi_v:02X})"
                tn = self.expr._coerce_nat_arith_operand(target_e, target_toks, env, line)
                return f"(0x{lo_v:02X} ≤ {tn} && {tn} ≤ 0x{hi_v:02X})"
            lo_e = self.expr.compile_expr(lo_t, env, line)
            hi_e = self.expr.compile_expr(hi_t, env, line)
            return f"({lo_e} ≤ {target_e} && {target_e} ≤ {hi_e})"
        dt_toks: list[Tok] = dt_spec["toks"]
        if target_e is None or target_toks is None:
            return self.expr.compile_cond(("raw", dt_toks), env, line)
        if len(dt_toks) == 1 and dt_toks[0].kind == "code":
            if target_ty in ("String", "") or self.reg.find_refined_type(target_ty) is not None:
                lhs = f"{target_e}.val" if self.reg.find_refined_type(target_ty) is not None else target_e
                return f"(Bikeshed2Lean.isIdentical ({lhs}) ({lean_str(dt_toks[0].val)}))"
            return f"(Bikeshed2Lean.isIdentical ({target_e}) (.{sanitize_ident(dt_toks[0].val.lower())}))"
        return self.expr._compile_single_is(target_e, target_toks, "is", dt_toks, env, line)

    def _compile_pure_switch_assign(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        assign_vars: list[str] = st.data["vars"]
        target_toks: list[Tok] | None = st.data["target"]
        arms: list[dict[str, Any]] = st.data["arms"]
        line = st.line
        target_e = self.expr.compile_expr(target_toks, env, line) if target_toks else None
        target_ty = self.expr._infer_toks_type(target_toks, env, line) if target_toks else ""

        def fmt_arm_vals(vals: list[list[Tok]], arm_line: int) -> str:
            es: list[str] = []
            for vt in vals:
                if len(vt) == 1 and vt[0].kind == "byte":
                    es.append(f"({vt[0].val} : Nat)")
                else:
                    es.append(self.expr.compile_expr(vt, env, arm_line))
            return es[0] if len(es) == 1 else "(" + ", ".join(es) + ")"

        # Build nested if-then-else expression (final arm becomes `else` if no explicit `otherwise`)
        otherwise_arm = next((a for a in arms if any(d["kind"] == "otherwise" for d in a["dts"])), None)
        cond_arms = [a for a in arms if a is not otherwise_arm]
        if otherwise_arm is not None:
            rhs_expr = fmt_arm_vals(otherwise_arm["vals"], otherwise_arm["line"])
        else:
            last_arm = cond_arms.pop()
            rhs_expr = fmt_arm_vals(last_arm["vals"], last_arm["line"])

        for arm in reversed(cond_arms):
            conds = [
                self._compile_switch_dt_cond(target_e, target_toks, target_ty, d, env, arm["line"])
                for d in arm["dts"]
            ]
            cond_s = " || ".join(conds)
            val_s = fmt_arm_vals(arm["vals"], arm["line"])
            rhs_expr = f"if {cond_s} then {val_s} else {rhs_expr}"

        env2 = dict(env)
        slots: list[tuple[str | None, str]] = []
        first_vals = arms[0]["vals"]
        for i, v in enumerate(assign_vars):
            fv = sanitize_ident(v)
            slots.append((v, fv))
            env2[v] = fv
            vt = first_vals[i]
            vty = "Nat" if (len(vt) == 1 and vt[0].kind == "byte") else (self.expr._infer_toks_type(vt, env, line) or "Nat")
            env2[f"_ty_{v}"] = vty
            env2[f"_ty_{fv}"] = vty
        lines: list[str] = []
        if len(slots) == 1:
            raw0, fv0 = slots[0]
            assert raw0 is not None
            ctx2 = self._emit_assign(raw0, fv0, rhs_expr, ctx, lines)
        else:
            ctx2 = self._emit_tuple_assign(slots, rhs_expr, ctx, lines)
        lines.extend(self._compile_pure_seq(rest, env2, ctx=ctx2))
        return lines

    def _compile_pure_switch(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        target_toks: list[Tok] = st.data["target"]
        arms: list[dict[str, Any]] = st.data["arms"]
        line = st.line
        target_e = self.expr.compile_expr(target_toks, env, line)
        target_ty = self.expr._infer_toks_type(target_toks, env, line)

        all_arm_stmts = [s for arm in arms for s in arm["body"]]
        arm_muts = {
            sanitize_ident(v)
            for v in _split_top_vars(
                all_arm_stmts,
                self.reg,
                state_struct_var=self.state_struct_var,
                state_struct_type=self.state_struct_type,
            )
        }
        flat_do = ctx.in_do and bool(rest) and not (self._while_rec is not None and bool(arm_muts & ctx.term_vars))

        def compile_arm_body(arm_body: list[Stmt]) -> list[str]:
            if flat_do:
                loc = self._find_do_mut_vars(
                    arm_body,
                    env,
                    exclude_vars=ctx.term_vars,
                    falls_through_end=True,
                )
                b_lns = self._compile_pure_seq(
                    arm_body,
                    dict(env),
                    ctx=replace(ctx, is_subblock=True, scope_muts=ctx.scope_muts | frozenset(loc)),
                )
                return b_lns or ["pure ()"]
            if self._always_exits(arm_body):
                return self._compile_pure_seq(arm_body, dict(env), ctx=ctx)
            return self._compile_pure_seq(arm_body + rest, dict(env), ctx=ctx)

        # Clean Lean `match` when switching on a non-String enum by constructor literal names (`"replacement"`, `"html"`, `"fatal"`)
        is_enum_match = (
            bool(target_ty)
            and target_ty not in ("String", "Char", "Nat", "Int")
            and uint_bound(target_ty) is None
            and self.reg.find_refined_type(target_ty) is None
            and all(
                all(
                    d["kind"] == "otherwise"
                    or (d["kind"] == "val" and len(d["toks"]) == 1 and d["toks"][0].kind == "code")
                    for d in arm["dts"]
                )
                for arm in arms
            )
        )
        if is_enum_match:
            out = [f"match {target_e} with"]
            for arm in arms:
                pats: list[str] = []
                for d in arm["dts"]:
                    if d["kind"] == "otherwise":
                        pats.append("_")
                    else:
                        pats.append(f".{sanitize_ident(d['toks'][0].val.lower())}")
                b_lines = compile_arm_body(arm["body"])
                out.append(f"| {' | '.join(pats)} =>")
                out.extend("  " + ln for ln in b_lines)
            if flat_do:
                out.extend(self._compile_pure_seq(rest, self._invalidate_mutated_env(env, arm_muts), ctx=ctx))
            return out

        # General `if ... then ... else if ... else ...` chain
        otherwise_arm = next((a for a in arms if any(d["kind"] == "otherwise" for d in a["dts"])), None)
        cond_arms = [a for a in arms if a is not otherwise_arm]
        if otherwise_arm is not None:
            cur_lines: list[str] | None = compile_arm_body(otherwise_arm["body"])
        elif flat_do or (ctx.in_do and (ctx.is_subblock or ctx.in_for_loop)):
            cur_lines = None
        else:
            cur_lines = self._compile_pure_seq(rest, dict(env), ctx=ctx)
        for idx_a in range(len(cond_arms) - 1, -1, -1):
            arm = cond_arms[idx_a]
            conds = [
                self._compile_switch_dt_cond(target_e, target_toks, target_ty, d, env, arm["line"])
                for d in arm["dts"]
            ]
            cond_s = " || ".join(conds)
            t_lines = compile_arm_body(arm["body"])
            cur_lines = self._emit_if_else_lines(
                f"if {cond_s} then",
                t_lines,
                cur_lines,
                is_else_if_stmt=(idx_a < len(cond_arms) - 1),
            )
        out = cur_lines or []
        if flat_do:
            out.extend(self._compile_pure_seq(rest, self._invalidate_mutated_env(env, arm_muts), ctx=ctx))
        return out

    @staticmethod
    def _state_tuple(vars_: list[str], env: dict[str, str]) -> str:
        if not vars_:
            return "()"
        if len(vars_) == 1:
            return env.get(vars_[0], sanitize_ident(vars_[0]))
        return "(" + ", ".join(env.get(v, sanitize_ident(v)) for v in vars_) + ")"

    def _compile_for_do_loop(
        self,
        iter_pat: str,
        seq_expr: str,
        body: list[Stmt],
        body_env: dict[str, str],
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        """Compile a native Lean 4 `for <pat> in <seq> do` loop inside `Id.run do`."""
        inner_muts = self._find_do_mut_vars(body, body_env, exclude_vars=ctx.term_vars, falls_through_end=True)
        body_ctx = replace(
            ctx,
            in_for_loop=True,
            is_subblock=True,
            scope_muts=ctx.scope_muts | frozenset(inner_muts),
        )
        body_lines = self._compile_pure_seq(body, body_env, ctx=body_ctx)
        out = [f"for {iter_pat} in {seq_expr} do"]
        out.extend("  " + ln for ln in (body_lines or ["pure ()"]))
        loop_muts = _split_top_vars(
            body,
            self.reg,
            state_struct_var=self.state_struct_var,
            state_struct_type=self.state_struct_type,
        )
        out.extend(self._compile_pure_seq(rest, self._invalidate_mutated_env(env, loop_muts), ctx=ctx))
        return out

    def _prep_foreach_state(
        self,
        body: list[Stmt],
        env: dict[str, str],
        exclude_vars: set[str],
    ) -> tuple[list[str], str, dict[str, str]]:
        """Collect mutated outer vars and build `(mut_vars, state_binder, body_env)` for callback-style loops."""
        excl_san = {sanitize_ident(v) for v in exclude_vars}
        mut_vars = sorted(
            v
            for v in _split_top_vars(
                body,
                self.reg,
                state_struct_var=self.state_struct_var,
                state_struct_type=self.state_struct_type,
            )
            if (v in env or sanitize_ident(v) in env) and v not in exclude_vars and sanitize_ident(v) not in excl_san
        )
        state_binder = (
            "_"
            if not mut_vars
            else (
                sanitize_ident(mut_vars[0])
                if len(mut_vars) == 1
                else "(" + ", ".join(sanitize_ident(v) for v in mut_vars) + ")"
            )
        )
        body_env = dict(env)
        for v in mut_vars:
            body_env[v] = sanitize_ident(v)
        return mut_vars, state_binder, body_env

    def _compile_pure_foreach_callback(
        self,
        iter_pat: str,
        seq_expr: str,
        body: list[Stmt],
        iter_bindings: dict[str, str],
        iter_types: dict[str, str],
        exclude_vars: set[str],
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        """Lower a non-skip `foreach`/`foreach_map` via `Bikeshed2Lean.forEachLoop` (used outside `Id.run do` or when mutating `term_vars`)."""
        mut_vars, state_binder, cb_env = self._prep_foreach_state(body, env, exclude_vars)
        cb_env.update(iter_bindings)
        cb_env.update(iter_types)
        cb_env.pop("_skip_loop", None)
        cb_env.pop("_skip_n", None)
        ret_ty = ctx.in_loop_ret or self._full_ret_type()
        prev_while = self._while_rec
        self._while_rec = None
        try:
            cb_ctx = _PureCtx(in_do=False, in_loop_ret=ret_ty, loop_state_vars=mut_vars)
            body_lines = self._compile_pure_seq(body, cb_env, ctx=cb_ctx)
        finally:
            self._while_rec = prev_while
        out = [f"let loopResult := Bikeshed2Lean.forEachLoop ({seq_expr}) (fun {iter_pat} {state_binder} =>"]
        out.extend("  " + ln for ln in body_lines)
        out.append(f") {self._state_tuple(mut_vars, env)}")
        return self._emit_loop_outcome_match(out, "loopResult", mut_vars, rest, env, ctx=ctx)

    def _prep_while_params(
        self,
        mut_vars: list[str],
        env: dict[str, str],
        *,
        wrap_spaces: bool = False,
        refresh_ptr: bool = False,
    ) -> tuple[list[str], list[str], str, dict[str, str]]:
        """Build `let rec loop` parameter binders, types, state product type, and initial body env."""
        param_binders: list[str] = []
        param_types: list[str] = []
        body_env = dict(env)
        for v in mut_vars:
            pv = sanitize_ident(v)
            pty = env.get(f"_ty_{v}", "")
            if pty and not is_bare_type_ctor(pty, self.reg):
                param_binders.append(f"({pv} : {pty})")
                param_types.append(pty)
            else:
                param_binders.append(pv)
                param_types.append("_")
            body_env[v] = pv
            if pty:
                body_env[f"_ty_{pv}"] = pty
            if refresh_ptr and v == "pointer":
                self._refresh_local_ptr(body_env, pv)
        if len(param_types) > 1:
            parts = [f"({pt})" if (wrap_spaces and " " in pt) else pt for pt in param_types]
            state_ty = " × ".join(parts)
        else:
            state_ty = param_types[0]
        return param_binders, param_types, state_ty, body_env

    def _compile_pure_foreach(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        loop_var: str = st.data["var"]
        seq_toks: list[Tok] = st.data["seq"]
        body: list[Stmt] = st.data["body"]
        line = st.line

        seq_iter_e, elem_ty = self._compile_seq_iter_info(seq_toks, env, line)
        lv = sanitize_ident(loop_var)
        use_skip = _has_skip_or_lookahead(body)

        if not use_skip:
            body_muts_san = {
                sanitize_ident(v)
                for v in _split_top_vars(
                    body,
                    self.reg,
                    state_struct_var=self.state_struct_var,
                    state_struct_type=self.state_struct_type,
                )
            }
            if ctx.in_do and not (self._while_rec is not None and bool(body_muts_san & ctx.term_vars)):
                if lv in ctx.active_muts:
                    lv = f"iter{lv[0].upper()}{lv[1:]}"
                body_env = dict(env)
                body_env[loop_var] = lv
                if elem_ty:
                    body_env[f"_ty_{loop_var}"] = elem_ty
                    body_env[f"_ty_{lv}"] = elem_ty
                return self._compile_for_do_loop(lv, seq_iter_e, body, body_env, rest, env, ctx=ctx)
            iter_tys = {f"_ty_{loop_var}": elem_ty, f"_ty_{lv}": elem_ty} if elem_ty else {}
            return self._compile_pure_foreach_callback(
                lv, seq_iter_e, body, {loop_var: lv}, iter_tys, {loop_var}, rest, env, ctx=ctx
            )

        # Skip-count / lookahead loops use `Bikeshed2Lean.forEachSkipLoop` with a pure `LoopStep` callback.
        mut_vars, state_binder, body_env = self._prep_foreach_state(body, env, {loop_var})
        body_env[loop_var] = lv
        if elem_ty:
            body_env[f"_ty_{loop_var}"] = elem_ty
            body_env[f"_ty_{lv}"] = elem_ty
        body_env["_idx"] = "idx"
        body_env["_skip_loop"] = "1"
        body_env["_skip_n"] = "0"
        ret_ty = ctx.in_loop_ret or self._full_ret_type()
        prev_while = self._while_rec
        self._while_rec = None
        try:
            cb_ctx = _PureCtx(in_do=False, in_loop_ret=ret_ty, loop_state_vars=mut_vars)
            body_lines = self._compile_pure_seq(body, body_env, ctx=cb_ctx)
        finally:
            self._while_rec = prev_while
        idx_b = "idx" if any(re.search(r"\bidx\b", ln) for ln in body_lines) else "_idx"
        out = [f"let loopResult := Bikeshed2Lean.forEachSkipLoop ({seq_iter_e}) (fun {idx_b} {lv} {state_binder} =>"]
        out.extend("  " + ln for ln in body_lines)
        out.append(f") {self._state_tuple(mut_vars, env)}")
        return self._emit_loop_outcome_match(out, "loopResult", mut_vars, rest, env, ctx=ctx)

    def _compile_pure_foreach_map(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        k_raw: str = st.data["key_var"]
        v_raw: str = st.data["val_var"]
        body: list[Stmt] = st.data["body"]
        kv = sanitize_ident(k_raw)
        vv = sanitize_ident(v_raw)
        seq_e = self.expr.compile_expr(st.data["seq"], env, st.line)
        body_muts_san = {
            sanitize_ident(v)
            for v in _split_top_vars(
                body,
                self.reg,
                state_struct_var=self.state_struct_var,
                state_struct_type=self.state_struct_type,
            )
        }
        if ctx.in_do and not (self._while_rec is not None and bool(body_muts_san & ctx.term_vars)):
            if kv in ctx.active_muts:
                kv = f"iter{kv[0].upper()}{kv[1:]}"
            if vv in ctx.active_muts:
                vv = f"iter{vv[0].upper()}{vv[1:]}"
            body_env = dict(env)
            body_env[k_raw] = kv
            body_env[v_raw] = vv
            return self._compile_for_do_loop(f"({kv}, {vv})", seq_e, body, body_env, rest, env, ctx=ctx)
        return self._compile_pure_foreach_callback(
            f"({kv}, {vv})", seq_e, body, {k_raw: kv, v_raw: vv}, {}, {k_raw, v_raw}, rest, env, ctx=ctx
        )

    def _emit_loop_outcome_match(
        self,
        out: list[str],
        scrutinee: str,
        mut_vars: list[str],
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        """Match a `LoopOutcome` from `forEachSkipLoop` or `let rec loop`, writing back any outer `let mut` vars."""
        env2 = dict(env)
        post_assigns: list[tuple[str, str]] = []
        loop_state_san = {sanitize_ident(x) for x in ctx.loop_state_vars} if ctx.loop_state_vars is not None else set()
        if not mut_vars:
            ok_pat = "_"
        else:
            pats: list[str] = []
            for v in mut_vars:
                nv = sanitize_ident(v)
                used = (
                    ((ctx.is_subblock or ctx.in_for_loop) and nv in ctx.active_muts)
                    or _stmts_mention_var(rest, v)
                    or nv in loop_state_san
                    or self._is_mut_pos_var(v)
                    or self._is_mut_self_var(v)
                )
                if not used:
                    pats.append("_")
                elif nv in ctx.active_muts:
                    tmp = f"after{nv[0].upper()}{nv[1:]}"
                    pats.append(tmp)
                    post_assigns.append((nv, tmp))
                    env2[v] = nv
                else:
                    pats.append(nv)
                    env2[v] = nv
            ok_pat = pats[0] if len(pats) == 1 else "(" + ", ".join(pats) + ")"

        ret_kw = "return " if ctx.in_do else ""
        out.append(f"match {scrutinee} with")
        if self._while_rec is not None:
            _, _, outer_direct, _ = self._while_rec
            er_e = "value" if outer_direct else "Bikeshed2Lean.LoopOutcome.earlyReturn value"
            out.append(f"| .earlyReturn value => {ret_kw}{er_e}")
        elif ctx.in_loop_ret is not None and not ctx.in_do:
            out.append("| .earlyReturn value => Bikeshed2Lean.LoopStep.ret value")
        else:
            out.append(f"| .earlyReturn value => {ret_kw}value")
        rest_lines = [f"{lv} := {tmp}" for lv, tmp in post_assigns] + self._compile_pure_seq(rest, env2, ctx=ctx)
        if not rest_lines:
            out.append(f"| .completed {ok_pat} => pure ()")
        elif len(rest_lines) == 1:
            out.append(f"| .completed {ok_pat} => {rest_lines[0]}")
        else:
            out.append(f"| .completed {ok_pat} =>")
            out.extend("  " + ln for ln in rest_lines)
        return out

    def _compile_pure_while(
        self,
        st: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        ctx: _PureCtx,
    ) -> list[str]:
        term: dict[str, Any] | None = st.data.get("termination")
        line = st.line
        if term is None:
            raise CompileError(
                '`While` loop is missing a termination measure; add a `Note: Termination: ...` or `<p class="note">Termination: ...</p>` note.',
                source=self.source,
                line=line,
            )

        body: list[Stmt] = st.data["body"]
        mut_vars = sorted(
            v
            for v in _split_top_vars(
                body,
                self.reg,
                state_struct_var=self.state_struct_var,
                state_struct_type=self.state_struct_type,
            )
            if v in env
        )
        if not mut_vars:
            raise CompileError("`While` loop mutates no state variables.", source=self.source, line=line)

        loop_fn = self._alloc_loop_name()
        param_binders, _, state_ty, body_env = self._prep_while_params(mut_vars, env)
        body_env.pop("_skip_loop", None)
        body_env.pop("_skip_n", None)
        ret_ty = ctx.in_loop_ret or self._full_ret_type()
        cond_e = self.expr.compile_cond(st.data["cond"], body_env, line)
        direct_ret = (
            (cond_e == "true")
            and (not _has_break(body))
            and (not rest)
            and (self._while_rec is None)
            and (ctx.in_loop_ret is None)
            and (not ctx.is_subblock)
            and (not ctx.in_for_loop)
        )
        indexed_elem = _extract_indexed_elem_from_cond(st.data["cond"], body_env, self.expr, line)
        if indexed_elem is not None:
            body_env["_that_elem"], body_env["_ty__that_elem"] = indexed_elem

        # Check if this `While` loop is preceded AND ended by the same `collect_while_skip` call (invariant threading)
        skip_inv: tuple[str, str, str, str] | None = None
        init_skip_proof: str | None = None
        last_skip = _last_mut_pos_skip_in_stmts(body, self.reg)
        if last_skip is not None and term.get("kind") == "remaining_cps":
            l_pred, l_seq, l_pos = last_skip
            if env.get(f"_last_skip_pred_{l_pos}") == l_pred and l_pos in body_env:
                s_list = env.get(f"_last_skip_seq_{l_pos}", to_chars_expr(l_seq, env.get(f"_ty_{l_seq}", ""), env))
                pre_pos_e = env.get(f"_last_skip_prev_{l_pos}", "0")
                inv_name = "skipInvariant"
                pos_l_name = body_env[l_pos]
                param_binders.append(
                    f"({inv_name} : ∀ inBounds : {pos_l_name} < {s_list}.length, ({l_pred}) ({s_list}[{pos_l_name}]) = false)"
                )
                skip_inv = (l_pred, s_list, l_pos, inv_name)
                init_skip_proof = f"(fun inBounds => Bikeshed2Lean.collectWhile_stop ({l_pred}) {s_list} {pre_pos_e} inBounds)"

        term_expr, dec_tactic = self._format_termination(
            term,
            body_env,
            line,
            uses_mut_pos=_stmts_call_mut_pos(body, self.reg),
        )
        term_vars = frozenset(
            sanitize_ident(v) for v in mut_vars if re.search(rf"\b{re.escape(sanitize_ident(v))}\b", term_expr)
        )
        loop_in_do = self._should_use_id_run_do(body, falls_through_end=True, term_vars=term_vars)

        prev_while = self._while_rec
        prev_skip_inv = self._while_skip_inv
        self._while_rec = (loop_fn, mut_vars, direct_ret, ret_ty)
        self._while_skip_inv = skip_inv
        self._while_depth += 1
        inner_init_muts: list[str] = []
        try:
            if loop_in_do:
                inner_muts = frozenset(self._find_do_mut_vars(body, body_env, exclude_vars=term_vars, falls_through_end=True))
                inner_active: set[str] = set()
                for v in mut_vars:
                    if sanitize_ident(v) in inner_muts:
                        pv = body_env[v]
                        if pv not in inner_active:
                            inner_init_muts.append(f"let mut {pv} := {pv}")
                            inner_active.add(pv)
                body_ctx = _PureCtx(
                    in_do=True,
                    scope_muts=inner_muts,
                    active_muts=frozenset(inner_active),
                    term_vars=term_vars,
                    in_loop_ret=ret_ty,
                    loop_state_vars=mut_vars,
                )
            else:
                body_ctx = _PureCtx(
                    in_do=False,
                    term_vars=term_vars,
                    in_loop_ret=ret_ty,
                    loop_state_vars=mut_vars,
                )
            body_lines = self._compile_pure_seq(body, body_env, ctx=body_ctx)
        finally:
            self._while_depth -= 1
            for dk in [k for k in self._while_counts if k > self._while_depth]:
                self._while_counts.pop(dk, None)
            self._while_rec = prev_while
            self._while_skip_inv = prev_skip_inv

        if direct_ret:
            ret_sig = f" : {ret_ty}"
        elif "_" not in state_ty:
            ret_sig = f" : Bikeshed2Lean.LoopOutcome ({state_ty}) ({ret_ty})"
        else:
            ret_sig = f" : Bikeshed2Lean.LoopOutcome _ ({ret_ty})"
        loop_hdr_rhs = " := Id.run do" if loop_in_do else " :="
        out: list[str] = [f"let rec {loop_fn} {' '.join(param_binders)}{ret_sig}{loop_hdr_rhs}"]
        if cond_e == "true":
            out.extend("  " + ln for ln in inner_init_muts + body_lines)
        else:
            out.append(f"  if loopCondition : {cond_e} then" if skip_inv is not None else f"  if {cond_e} then")
            out.extend("    " + ln for ln in inner_init_muts + body_lines)
            out.append("  else")
            comp_e = f"Bikeshed2Lean.LoopOutcome.completed {self._state_tuple(mut_vars, body_env)}"
            out.append(f"    {'return ' if loop_in_do else ''}{comp_e}")
        out.append(f"termination_by {term_expr}")
        out.append(f"decreasing_by {dec_tactic}")

        init_args = " ".join(env.get(v, sanitize_ident(v)) for v in mut_vars)
        if init_skip_proof is not None:
            init_args += " " + init_skip_proof
        if direct_ret:
            out.append(f"{'return ' if ctx.in_do else ''}{loop_fn} {init_args}")
            return out
        return self._emit_loop_outcome_match(out, f"{loop_fn} {init_args}", mut_vars, rest, env, ctx=ctx)

    @staticmethod
    def _indent_expr(lines: list[str], pad: str) -> str:
        if len(lines) == 1:
            return lines[0]
        return "\n" + "\n".join(pad + ln for ln in lines)

    def _format_termination(
        self,
        term: dict[str, Any],
        env: dict[str, str],
        line: int,
        *,
        uses_mut_pos: bool = False,
    ) -> tuple[str, str]:
        tk = term["kind"]
        tactic = "all_goals (try simp_all; try omega)"
        if tk in ("remaining_bytes", "remaining_items"):
            seq = env.get(term["seq"], sanitize_ident(term["seq"]))
            # Find index variable in env (`i`, `position`, `idx`, `pointer`)
            idx_v = next((env[k] for k in ("position", "i", "idx", "pointer") if k in env), "i")
            return f"{seq}.length - {idx_v}", tactic
        if tk == "remaining_cps":
            seq = env.get(term["seq"], sanitize_ident(term["seq"]))
            seq_ty = env.get(f"_ty_{term['seq']}", "")
            len_e = (
                f"{to_chars_expr(seq, seq_ty, env)}.length"
                if (seq_ty == "String" or is_string_like_type(seq_ty, env))
                else f"{seq}.length"
            )
            idx_v = next((env[k] for k in ("position", "i", "idx", "pointer") if k in env), "position")
            cw_tactic = "all_goals (try dsimp +zetaDelta at *; try omega)" if uses_mut_pos else tactic
            return f"{len_e} - {idx_v}", cw_tactic
        if tk == "remaining_cus":
            seq = env.get(term["seq"], sanitize_ident(term["seq"]))
            seq_ty = env.get(f"_ty_{term['seq']}", "")
            len_e = f"(Bikeshed2Lean.utf16CodeUnits {seq}).length" if seq_ty == "String" else f"{seq}.length"
            idx_v = next((env[k] for k in ("i", "position", "idx") if k in env), "i")
            return f"{len_e} - {idx_v}", tactic
        if tk == "sub":
            v = env.get(term["var"], sanitize_ident(term["var"]))
            return f"{term['bound']} - {v}", tactic
        if tk == "len_sub":
            seq = env.get(term["seq"], sanitize_ident(term["seq"]))
            seq_ty = env.get(f"_ty_{term['seq']}", "")
            v = env.get(term["var"], sanitize_ident(term["var"]))
            extra = f" + {term['extra']}" if term.get("extra") else ""
            len_ref = term.get("len_ref")
            if isinstance(len_ref, Tok):
                len_sym = self.reg.resolve_tok(len_ref, line, required=False)
                if len_sym is not None and len_sym.kind in ("algorithm", "alias", "lookup-table"):
                    fn_name = self.expr._fn_name_for(len_sym)
                    return f"({fn_name} {seq}{extra}) - {v}", tactic
            len_e = f"(Bikeshed2Lean.utf16CodeUnits {seq}).length" if seq_ty == "String" else f"{seq}.length"
            return f"{len_e}{extra} - {v}", tactic
        if tk == "consumer":
            q = env.get(term["queue"], sanitize_ident(term["queue"]))
            opt = env.get(term["opt"], sanitize_ident(term["opt"])) if term.get("opt") and term["opt"] in env else None
            meas = f"{q}.length + (if {opt}.isSome then 1 else 0)" if opt else f"{q}.length"
            return (
                meas,
                "all_goals (try simp_all +zetaDelta [Option.isSome_iff_ne_none]; try (split <;> simp_all); try omega)",
            )
        if tk == "var":
            v = env.get(term["var"], sanitize_ident(term["var"]))
            if env.get(f"_ty_{term['var']}") == "Int" or env.get(f"_ty_{v}") == "Int":
                return f"{v}.toNat", tactic
            return v, tactic
        raise CompileError(f"Unsupported termination measure kind {tk!r}", source=self.source, line=line)

    # --- Monadic `ParseM` Compilation ---

    @staticmethod
    def _always_exits(stmts: list[Stmt]) -> bool:
        if not stmts:
            return False
        for st in stmts:
            if st.kind in ("return", "return_failure", "throw", "break", "continue"):
                return True
            if st.kind == "if" and ImperativeCompiler._always_exits(st.data["then"]) and ImperativeCompiler._always_exits(st.data["else"]):
                return True
        return False

    @staticmethod
    def _has_loop_ctrl_or_return(stmts: list[Stmt]) -> bool:
        for st in stmts:
            if st.kind in ("return", "break", "continue"):
                return True
            if st.kind == "if" and (
                ImperativeCompiler._has_loop_ctrl_or_return(st.data["then"])
                or ImperativeCompiler._has_loop_ctrl_or_return(st.data["else"])
            ):
                return True
        return False

    @staticmethod
    def _refresh_local_ptr(env: dict[str, str], ptr_expr: str) -> None:
        if "_local_ptr_cs" in env:
            cs = env["_local_ptr_cs"]
            env["pointer"] = ptr_expr
            env["_ty_pointer"] = "Int"
            env["_c"] = f"(if {ptr_expr} < 0 then none else {cs}[{ptr_expr}.toNat]?)"
            env["_ty_c"] = "Option Char"
            env["_rem"] = f"(if {ptr_expr} < 0 then {cs} else {cs}.drop ({ptr_expr}.toNat + 1))"
            env["_ty__rem"] = "List Char"

    @staticmethod
    def _has_return_stmt(stmts: list[Stmt]) -> bool:
        for st in stmts:
            if st.kind == "return":
                return True
            if st.kind == "if" and (
                ImperativeCompiler._has_return_stmt(st.data["then"])
                or ImperativeCompiler._has_return_stmt(st.data["else"])
            ):
                return True
            if st.kind in ("while", "foreach", "foreach_map") and ImperativeCompiler._has_return_stmt(st.data["body"]):
                return True
        return False

    @staticmethod
    def _find_bound_var_in_stmts(stmts: list[Stmt]) -> dict[str, int]:
        found: dict[str, int] = {}
        for st in stmts:
            if st.kind == "while":
                t = st.data.get("termination")
                if t and t.get("kind") == "sub" and t.get("var") and t["var"] not in found:
                    found[t["var"]] = int(t["bound"])
            elif st.kind == "if":
                for sub in (st.data["then"], st.data["else"]):
                    for k, v in ImperativeCompiler._find_bound_var_in_stmts(sub).items():
                        found.setdefault(k, v)
        return found

    @staticmethod
    def _stmt_checks_var_with_fail(st: Stmt, var_name: str) -> bool:
        if st.kind != "if":
            return False
        if _cond_mentions_var(st.data["cond"], var_name):
            # Check if any branch contains `return_failure` (directly or nested in `if`)
            def has_fail(ss: list[Stmt]) -> bool:
                for x in ss:
                    if x.kind == "return_failure":
                        return True
                    if x.kind == "if" and (has_fail(x.data["then"]) or has_fail(x.data["else"])):
                        return True
                return False

            return has_fail(st.data["then"]) or has_fail(st.data["else"])
        return False

    def _compile_parse_seq(
        self,
        stmts: list[Stmt],
        env: dict[str, str],
        *,
        pctx: _ParseCtx = _ParseCtx(),
    ) -> list[str]:
        if not stmts:
            if pctx.end_return_vars is not None:
                tup = self._state_tuple(pctx.end_return_vars, env)
                if pctx.end_subtype_proof:
                    return [f"pure ⟨{tup}, by (try simp_all +zetaDelta); try omega⟩"]
                return [f"pure {tup}"]
            if self._while_rec is not None:
                lfn, mvars, _, _ = self._while_rec
                args_s = " ".join(env.get(v, sanitize_ident(v)) for v in mvars)
                if self._while_bound_inv is not None:
                    args_s += " (by (try simp_all +zetaDelta); try omega)"
                return [f"{lfn} {args_s}"]
            if pctx.in_loop_ret is not None and pctx.loop_state_vars is not None:
                return [f"pure (Bikeshed2Lean.LoopStep.continue_ {self._state_tuple(pctx.loop_state_vars, env)})"]
            return ["pure ()"]

        st = stmts[0]
        rest = stmts[1:]
        k = st.kind
        line = st.line

        if k == "assert":
            a_lines, env2 = self._emit_mid_assert(st, env)
            return a_lines + self._compile_parse_seq(rest, env2, pctx=pctx)

        if k == "record_error":
            return [f"Bikeshed2Lean.MonadParse.recordError .{st.data['ctor']}"] + self._compile_parse_seq(rest, env, pctx=pctx)

        if k in ("return_failure", "throw"):
            return ["Bikeshed2Lean.MonadParse.fail"]

        if k == "return":
            expr_toks = st.data.get("expr")
            if expr_toks is None:
                val_e = "()"
            else:
                # Check if returning the result of a `parse`-effect sub-parser (propagates errors & failure)
                p_sym = self._find_call_with_effect(expr_toks, "parse", line)
                if p_sym is not None:
                    p_call = self.expr.compile_expr(expr_toks, env, line)
                    pr_tmp = "parseResult"
                    ret_v = "value"
                    if self._while_rec is not None:
                        _, _, direct_ret, _ = self._while_rec
                        ok_ret = f"pure {ret_v}" if direct_ret else f"pure (Bikeshed2Lean.LoopOutcome.earlyReturn {ret_v})"
                    elif pctx.in_loop_ret is not None:
                        ok_ret = f"pure (Bikeshed2Lean.LoopStep.ret {ret_v})"
                    else:
                        ok_ret = f"pure {ret_v}"
                    return [
                        f"let {pr_tmp} := {p_call}",
                        f"Bikeshed2Lean.recordErrors {pr_tmp}.errors",
                        f"match {pr_tmp}.value with",
                        "| none => Bikeshed2Lean.MonadParse.fail",
                        f"| some {ret_v} => {ok_ret}",
                    ]
                val_e = self.expr.compile_expr(expr_toks, env, line)
                if self.ret_type and self.ret_type not in ("Unit", ""):
                    val_e = _coerce_rhs_to_type(val_e, expr_toks, self.ret_type, env, self.expr, line)
            if self._while_rec is not None:
                _, _, direct_ret, _ = self._while_rec
                return [f"pure ({val_e})" if direct_ret else f"pure (Bikeshed2Lean.LoopOutcome.earlyReturn ({val_e}))"]
            if pctx.in_loop_ret is not None:
                return [f"pure (Bikeshed2Lean.LoopStep.ret ({val_e}))"]
            return [f"pure ({val_e})"]

        if k == "continue":
            if self._while_rec is not None:
                lfn, mvars, _, _ = self._while_rec
                args_s = " ".join(env.get(v, sanitize_ident(v)) for v in mvars)
                if self._while_bound_inv is not None:
                    args_s += " (by (try simp_all +zetaDelta); try omega)"
                return [f"{lfn} {args_s}"]
            if pctx.loop_state_vars is None:
                raise CompileError("`continue` outside loop in ParseM.", source=self.source, line=line)
            return [f"pure (Bikeshed2Lean.LoopStep.continue_ {self._state_tuple(pctx.loop_state_vars, env)})"]

        if k == "break":
            if self._while_rec is not None:
                _, mvars, direct_ret, rty = self._while_rec
                if direct_ret:
                    return [f"pure {self._state_tuple(mvars, env)}"]
                return [f"pure (Bikeshed2Lean.LoopOutcome.completed {self._state_tuple(mvars, env)} : Bikeshed2Lean.LoopOutcome _ ({rty}))"]
            if pctx.loop_state_vars is None:
                raise CompileError("`break` outside loop in ParseM.", source=self.source, line=line)
            return [f"pure (Bikeshed2Lean.LoopStep.stop {self._state_tuple(pctx.loop_state_vars, env)})"]

        if k == "let":
            return self._compile_parse_let(st, rest, env, pctx=pctx)

        if k == "set":
            return self._compile_parse_set(st, rest, env, pctx=pctx)

        if k in ("inc", "dec"):
            tgt_toks: list[Tok] = st.data["target"]
            delta = self.expr.compile_expr(st.data["expr"], env, line)
            op = "+" if k == "inc" else "-"
            v = next((t.val for t in tgt_toks if t.kind == "var"), "")
            if not v:
                raise CompileError(f"Expected `<var>` in ParseM Inc/Dec: {tok_str(tgt_toks)}", source=self.source, line=line)
            ve = env.get(v, sanitize_ident(v))
            new_v = sanitize_ident(v)
            env2 = dict(env)
            env2[v] = new_v
            if v == "pointer" and "_local_ptr_cs" in env2:
                lines = [f"let {new_v} : Int := {ve} {op} ({delta} : Int)"]
                self._refresh_local_ptr(env2, new_v)
            else:
                lines = [f"let {new_v} := {ve} {op} {delta}"]
            return lines + self._compile_parse_seq(rest, env2, pctx=pctx)

        if k in ("append", "prepend"):
            expr_toks = st.data["expr"]
            tgt_toks = st.data["target"]
            tgt_var = next((t.val for t in tgt_toks if t.kind == "var"), None)
            if tgt_var is None:
                raise CompileError(f"Expected `<var>` in ParseM Append/Prepend: {tok_str(tgt_toks)}", source=self.source, line=line)
            tgt_e = env.get(tgt_var, sanitize_ident(tgt_var))
            tgt_ty = env.get(f"_ty_{tgt_var}", "")
            val_e = self.expr.compile_expr(expr_toks, env, line)
            new_v = sanitize_ident(tgt_var)
            env2 = dict(env)
            env2[tgt_var] = new_v
            rhs = self._compile_append_rhs(tgt_e, tgt_ty, val_e, expr_toks, st.data.get("sym"), env, line, is_prepend=(k == "prepend"))
            return [f"let {new_v} := {rhs}"] + self._compile_parse_seq(rest, env2, pctx=pctx)

        if k in ("remove_last", "remove_first", "remove_trim", "remove_all", "empty_list", "replace_at", "swap"):
            v, new_v, rhs = self._compile_mut_op_rhs(st, env)
            env2 = dict(env)
            env2[v] = new_v
            return [f"let {new_v} := {rhs}"] + self._compile_parse_seq(rest, env2, pctx=pctx)

        if k == "if":
            return self._compile_parse_if(st, rest, env, pctx=pctx)

        if k == "foreach":
            return self._compile_parse_foreach(st, rest, env, pctx=pctx)

        if k == "while":
            return self._compile_parse_while(st, rest, env, pctx=pctx)

        raise CompileError(f"Unsupported ParseM statement kind '{k}'", source=self.source, line=line)

    def _compile_parse_let(self, st: Stmt, rest: list[Stmt], env: dict[str, str], *, pctx: _ParseCtx) -> list[str]:
        vars_: list[str] = st.data["vars"]
        var_types: dict[str, str] = st.data.get("var_types", {})
        expr_toks: list[Tok] = st.data["expr"]
        line = st.line
        env2 = dict(env)
        full_txt = " ".join(t.val.lower() for t in expr_toks if t.kind in ("text", "ref"))

        # Local pointer declaration: `Let pointer be a pointer for <seq>`
        if len(vars_) == 1 and vars_[0] == "pointer" and "pointer for" in full_txt:
            seq_v = next((t.val for t in expr_toks if t.kind == "var"), "input")
            seq_e = env.get(seq_v, sanitize_ident(seq_v))
            seq_ty = env.get(f"_ty_{seq_v}", "String")
            cs_v = "inputChars"
            cs_expr = f"{seq_e}.toList" if seq_ty == "String" else seq_e
            cs_ty = "List Char" if seq_ty == "String" else (seq_ty if seq_ty else "")
            cs_ann = f" : {cs_ty}" if cs_ty else ""
            ptr_v = "pointer"
            env2["_local_ptr_cs"] = cs_v
            env2["_local_ptr_cs_expr"] = cs_expr
            self._refresh_local_ptr(env2, ptr_v)
            return [f"let {cs_v}{cs_ann} := {cs_expr}", f"let {ptr_v} : Int := 0"] + self._compile_parse_seq(rest, env2, pctx=pctx)

        # Sub-parser call (`effect == "parse"`)
        p_sym = self._find_call_with_effect(expr_toks, "parse", line)
        if p_sym is not None and len(vars_) == 1:
            p_call = self.expr.compile_expr(expr_toks, env, line)
            pr_tmp = "parseResult"
            lv = sanitize_ident(vars_[0])
            lines = [f"let {pr_tmp} := {p_call}", f"Bikeshed2Lean.recordErrors {pr_tmp}.errors"]
            if (
                rest
                and rest[0].kind == "if"
                and not rest[0].data["else"]
                and self._always_exits(rest[0].data["then"])
                and _cond_mentions_var(rest[0].data["cond"], vars_[0])
                and any(s.kind == "return_failure" for s in rest[0].data["then"])
            ):
                fail_lines = self._compile_parse_seq(rest[0].data["then"], dict(env2), pctx=pctx)
                env2[vars_[0]] = lv
                if p_sym.return_type:
                    env2[f"_ty_{vars_[0]}"] = p_sym.return_type
                    env2[f"_ty_{lv}"] = p_sym.return_type
                lines.append(f"match {pr_tmp}.value with")
                lines.append("| none => do")
                lines.extend("  " + ln for ln in fail_lines)
                lines.append(f"| some {lv} => do")
                lines.extend("  " + ln for ln in self._compile_parse_seq(rest[1:], env2, pctx=pctx))
                return lines
            env2[vars_[0]] = lv
            if p_sym.return_type:
                env2[f"_ty_{vars_[0]}"] = f"Option {p_sym.return_type}"
                env2[f"_ty_{lv}"] = f"Option {p_sym.return_type}"
            lines.append(f"let {lv} := {pr_tmp}.value")
            return lines + self._compile_parse_seq(rest, env2, pctx=pctx)

        # Option-returning call followed immediately by `If <v> is [not] failure, ...`
        opt_sym = self._find_call_with_effect(expr_toks, "option", line)
        if opt_sym is not None and len(vars_) == 1:
            call_e = self.expr.compile_expr(expr_toks, env, line)
            lv = sanitize_ident(vars_[0])
            opt_ret_ty = self._infer_expr_type(expr_toks, env, None) or opt_sym.return_type
            if opt_ret_ty.startswith("Option "):
                opt_ret_ty = opt_ret_ty[len("Option ") :].strip()
            if (
                rest
                and rest[0].kind == "if"
                and not rest[0].data["else"]
                and self._always_exits(rest[0].data["then"])
                and _cond_mentions_var(rest[0].data["cond"], vars_[0])
            ):
                cond_is_not_fail = _cond_has_text(rest[0].data["cond"], "not")
                if cond_is_not_fail:
                    env_some = dict(env2)
                    env_some[vars_[0]] = lv
                    if opt_ret_ty:
                        env_some[f"_ty_{vars_[0]}"] = opt_ret_ty
                        env_some[f"_ty_{lv}"] = opt_ret_ty
                    some_lines = self._compile_parse_seq(rest[0].data["then"], env_some, pctx=pctx)
                    none_lines = self._compile_parse_seq(rest[1:], dict(env2), pctx=pctx)
                    lines = [f"match {call_e} with", f"| some {lv} => do"]
                    lines.extend("  " + ln for ln in some_lines)
                    lines.append("| none => do")
                    lines.extend("  " + ln for ln in none_lines)
                    return lines
                if any(s.kind == "return_failure" for s in rest[0].data["then"]):
                    fail_lines = self._compile_parse_seq(rest[0].data["then"], dict(env2), pctx=pctx)
                    env2[vars_[0]] = lv
                    if opt_ret_ty:
                        env2[f"_ty_{vars_[0]}"] = opt_ret_ty
                        env2[f"_ty_{lv}"] = opt_ret_ty
                    lines = [f"match {call_e} with", "| none => do"]
                    lines.extend("  " + ln for ln in fail_lines)
                    lines.append(f"| some {lv} => do")
                    lines.extend("  " + ln for ln in self._compile_parse_seq(rest[1:], env2, pctx=pctx))
                    return lines
            env2[vars_[0]] = lv
            if opt_ret_ty:
                env2[f"_ty_{vars_[0]}"] = f"Option {opt_ret_ty}"
                env2[f"_ty_{lv}"] = f"Option {opt_ret_ty}"
            return [f"let {lv} := {call_e}"] + self._compile_parse_seq(rest, env2, pctx=pctx)

        rhs_e = self.expr.compile_expr(expr_toks, env, line)
        lines = []
        for v in vars_:
            lv = sanitize_ident(v)
            v_ty = (
                var_types.get(v)
                or self._infer_expr_type(expr_toks, env, None)
                or self.expr._infer_toks_type(expr_toks, env, line)
            )
            # Infer type for `let x := none` from subsequent assignments in `rest`.
            # If the next `if`/`else` unconditionally assigns `x` before any read on both branches,
            # give `x` the unwrapped inner type `T` (so `let x := none` drops cleanly as dead).
            skip_dead_none = False
            if rhs_e == "none" and not v_ty:
                inferred_opt = self._infer_null_var_type(v, rest, env2, line)
                if inferred_opt:
                    if (
                        len(vars_) == 1
                        and rest
                        and rest[0].kind == "if"
                        and rest[0].data["then"]
                        and rest[0].data["else"]
                        and not _cond_mentions_var(rest[0].data["cond"], v)
                        and self._branch_sets_var_first(rest[0].data["then"], v)
                        and self._branch_sets_var_first(rest[0].data["else"], v)
                    ):
                        v_ty = inferred_opt
                        skip_dead_none = True
                    else:
                        v_ty = f"Option {inferred_opt}"
            # Infer `List T` for `let xs := []` from subsequent `append`s in `rest`
            if rhs_e == "[]" and v_ty in ("", "List"):
                inferred_elem = self._infer_empty_list_elem_type(v, rest, env2, line)
                if inferred_elem:
                    v_ty = f"List {inferred_elem}"
            if not skip_dead_none:
                ty_ann = f" : {v_ty}" if v_ty and v_ty not in ("List", "") and rhs_e in ("[]", "none") else ""
                lines.append(f"let {lv}{ty_ann} := {rhs_e}")
            env2[v] = lv
            if v_ty:
                env2[f"_ty_{v}"] = v_ty
                env2[f"_ty_{lv}"] = v_ty
        sub = self._compile_parse_seq(rest, env2, pctx=pctx)
        # Drop dead `let x := none` initializers when every subsequent path overwrites `x` before reading it
        if len(vars_) == 1 and rhs_e == "none":
            lv0 = env2[vars_[0]]
            if not any(re.search(rf"\b{re.escape(lv0)}\b", ln) for ln in sub):
                return sub
        return lines + sub

    @staticmethod
    def _branch_sets_var_first(stmts: list[Stmt], var_name: str) -> bool:
        """Return True if `stmts` assigns `var_name` via `set` before reading it."""
        for st in stmts:
            if st.kind == "set":
                tgt = st.data.get("target", [])
                if len(tgt) == 1 and tgt[0].kind == "var" and tgt[0].val == var_name:
                    return not any(t.kind == "var" and t.val == var_name for t in st.data.get("expr", []))
            if _stmts_mention_var([st], var_name):
                return False
        return False

    def _infer_null_var_type(self, var_name: str, stmts: list[Stmt], env: dict[str, str], line: int) -> str:
        cur_env = dict(env)
        for st in stmts:
            if st.kind == "let":
                var_types = st.data.get("var_types", {})
                etoks = st.data.get("expr", [])
                inferred = self._infer_expr_type(etoks, cur_env, None) or self.expr._infer_toks_type(etoks, cur_env, line)
                for v in st.data.get("vars", []):
                    vt = var_types.get(v) or inferred
                    if vt:
                        cur_env[f"_ty_{v}"] = vt
            elif st.kind == "set":
                tgt = st.data.get("target", [])
                if len(tgt) == 1 and tgt[0].kind == "var" and tgt[0].val == var_name:
                    etoks = st.data.get("expr", [])
                    ety = self.expr._infer_toks_type(etoks, cur_env, line) or self._infer_expr_type(etoks, cur_env, None)
                    if ety:
                        if ety.startswith("Option "):
                            inner = ety[len("Option ") :].strip()
                            if inner and inner != "_":
                                return inner
                        else:
                            return ety
            elif st.kind == "if":
                t_env = dict(cur_env)
                e_env = dict(cur_env)
                dite_ok, dite_info = _extract_dite_refinements(st.data["cond"], cur_env, self.expr, self.reg, st.line)
                if dite_ok or dite_info:
                    self._apply_dite_branches(dite_info, "_h_infer", t_env, e_env)
                r = self._infer_null_var_type(var_name, st.data["then"], t_env, line) or self._infer_null_var_type(var_name, st.data["else"], e_env, line)
                if r:
                    return r
            elif st.kind in ("while", "foreach", "foreach_map"):
                r = self._infer_null_var_type(var_name, st.data["body"], cur_env, line)
                if r:
                    return r
        return ""

    def _infer_empty_list_elem_type(self, var_name: str, stmts: list[Stmt], env: dict[str, str], line: int) -> str:
        for st in stmts:
            if st.kind in ("append", "prepend"):
                tgt = st.data.get("target", [])
                if any(isinstance(t, Tok) and t.kind == "var" and t.val == var_name for t in tgt):
                    etoks = st.data.get("expr", [])
                    ety = self.expr._infer_toks_type(etoks, env, line)
                    if ety:
                        return ety
                    # Check `<var>[0]` where `<var>` is assigned from an option-tuple parser in the same block
                    if len(etoks) >= 2 and etoks[0].kind == "var" and etoks[1].kind == "text" and etoks[1].val.strip() == "[0]":
                        return "Nat"
            elif st.kind == "if":
                r = self._infer_empty_list_elem_type(var_name, st.data["then"], env, line) or self._infer_empty_list_elem_type(var_name, st.data["else"], env, line)
                if r:
                    return r
            elif st.kind in ("while", "foreach", "foreach_map"):
                r = self._infer_empty_list_elem_type(var_name, st.data["body"], env, line)
                if r:
                    return r
        return ""

    def _compile_parse_set(self, st: Stmt, rest: list[Stmt], env: dict[str, str], *, pctx: _ParseCtx) -> list[str]:
        tgt_toks: list[Tok] = st.data["target"]
        expr_toks: list[Tok] = st.data["expr"]
        line = st.line
        env2 = dict(env)

        # Indexed list assignment: `<arr>[<idx>]` (e.g. `address[pieceIndex]`)
        if len(tgt_toks) >= 2 and tgt_toks[0].kind == "var" and tgt_toks[1].kind == "text" and tgt_toks[1].val.startswith("["):
            arr_var = tgt_toks[0].val
            arr_e = env.get(arr_var, sanitize_ident(arr_var))
            arr_ty = env.get(f"_ty_{arr_var}", "")
            idx_e = self._extract_bracket_index_expr(tgt_toks, env, line)
            rhs_e = self.expr.compile_expr(expr_toks, env, line)
            elem_ty = arr_ty[5:].strip() if arr_ty.startswith("List ") else ""
            if elem_ty:
                rhs_e = _coerce_rhs_to_type(rhs_e, expr_toks, elem_ty, env, self.expr, line)
            new_v = sanitize_ident(arr_var)
            env2[arr_var] = new_v
            return [f"let {new_v} := {arr_e}.set ({idx_e}) ({rhs_e})"] + self._compile_parse_seq(rest, env2, pctx=pctx)

        v = next((t.val for t in tgt_toks if t.kind == "var"), None)
        if v is None:
            raise CompileError(f"Expected `<var>` in ParseM Set: {tok_str(tgt_toks)}", source=self.source, line=line)
        tgt_ty = env.get(f"_ty_{v}", "")
        rhs_e = self.expr.compile_expr(expr_toks, env, line)
        rhs_ty = self.expr._infer_toks_type(expr_toks, env, line)
        # Fuse `set v := opt_expr; if v is failure/null then <exit>` into `match opt_expr with | none => <exit> | some v => ...`
        if (
            rhs_ty.startswith("Option ")
            and rest
            and rest[0].kind == "if"
            and not rest[0].data["else"]
            and self._always_exits(rest[0].data["then"])
            and _cond_mentions_var(rest[0].data["cond"], v)
        ):
            chk_env = dict(env2)
            chk_env[v] = "__chk__"
            chk_cond = self.expr.compile_cond(rest[0].data["cond"], chk_env, rest[0].line)
            if chk_cond.strip() in ("(__chk__.isNone)", "__chk__.isNone"):
                new_v = sanitize_ident(v)
                inner_ty = rhs_ty[len("Option ") :].strip()
                eff_inner = tgt_ty if (tgt_ty and not tgt_ty.startswith("Option ")) else inner_ty
                fail_lines = self._compile_parse_seq(rest[0].data["then"], dict(env2), pctx=pctx)
                env2[v] = new_v
                if eff_inner:
                    env2[f"_ty_{v}"] = eff_inner
                    env2[f"_ty_{new_v}"] = eff_inner
                sub = self._compile_parse_seq(rest[1:], env2, pctx=pctx)
                some_pat = f"({new_v} : {eff_inner})" if (eff_inner and inner_ty != eff_inner and "if " in inner_ty) else new_v
                out_m = [f"match {rhs_e} with", "| none => do"]
                out_m.extend("  " + ln for ln in fail_lines)
                out_m.append(f"| some {some_pat} => do")
                out_m.extend("  " + ln for ln in sub)
                return out_m
        rhs_e = _coerce_rhs_to_type(rhs_e, expr_toks, tgt_ty, env, self.expr, line)
        new_v = sanitize_ident(v)
        env2[v] = new_v
        if tgt_ty:
            env2[f"_ty_{new_v}"] = tgt_ty
        return [f"let {new_v} := {rhs_e}"] + self._compile_parse_seq(rest, env2, pctx=pctx)

    def _compile_parse_if(self, st: Stmt, rest: list[Stmt], env: dict[str, str], *, pctx: _ParseCtx) -> list[str]:
        cond_e = self.expr.compile_cond(st.data["cond"], env, st.line)
        then_body: list[Stmt] = st.data["then"]
        else_body: list[Stmt] = st.data["else"]
        dite_ref, dite_info = _extract_dite_refinements(st.data["cond"], env, self.expr, self.reg, st.line)
        use_dite = self._while_rec is not None or pctx.end_subtype_proof or dite_ref
        t_env = dict(env)
        e_env = dict(env)
        h_if = self._pick_branch_cond_name(env) if use_dite else ""
        if dite_info:
            self._apply_dite_branches(dite_info, h_if, t_env, e_env)

        def _fmt_if_hdr(t_lns: list[str], e_lns: list[str], *, force_dite: bool = False) -> str:
            if h_if and (force_dite or self._while_rec is not None or pctx.end_subtype_proof or self._branches_need_cond_proof(h_if, t_lns + e_lns)):
                return f"if {h_if} : ({cond_e}) then do"
            return f"if {cond_e} then do"

        # Case 1: Tail position or both branches exit
        if not rest or (self._always_exits(then_body) and self._always_exits(else_body)):
            t_lines = self._compile_parse_seq(then_body, t_env, pctx=pctx)
            e_lines = self._compile_parse_seq(else_body, e_env, pctx=pctx)
            return self._emit_if_else_lines(_fmt_if_hdr(t_lines, e_lines), t_lines, e_lines, do_kw=" do")

        # Case 2: `then` unconditionally exits & `else` is empty -> put `rest` in `else` (keeps `branchCondition` in scope!)
        if not else_body and self._always_exits(then_body):
            # If testing `<optVar>.isNone`, unwrap via `match` so `some` branch never needs `.getD default`!
            m_none = re.match(r"^\(?([A-Za-z_][A-Za-z0-9_']*)\.isNone\)?$", cond_e.strip())
            if m_none:
                opt_expr = m_none.group(1)
                opt_var = next(
                    (
                        k
                        for k, val in env.items()
                        if not k.startswith("_") and val == opt_expr and env.get(f"_ty_{k}", "").startswith("Option ")
                    ),
                    None,
                )
                if opt_var is not None:
                    inner_ty = env[f"_ty_{opt_var}"][len("Option ") :].strip()
                    uv = sanitize_ident(opt_var)
                    e_env[opt_var] = uv
                    e_env[f"_ty_{opt_var}"] = inner_ty
                    e_env[f"_ty_{uv}"] = inner_ty
                    t_lines = self._compile_parse_seq(then_body, t_env, pctx=pctx)
                    e_lines = self._compile_parse_seq(rest, e_env, pctx=pctx)
                    out = [f"match {opt_expr} with", "| none => do"]
                    out.extend("  " + ln for ln in t_lines)
                    out.append(f"| some {uv} => do")
                    out.extend("  " + ln for ln in e_lines)
                    return out
            t_lines = self._compile_parse_seq(then_body, t_env, pctx=pctx)
            e_lines = self._compile_parse_seq(rest, e_env, pctx=pctx)
            return self._emit_if_else_lines(_fmt_if_hdr(t_lines, e_lines), t_lines, e_lines, do_kw=" do")

        # Case 3: Neither branch has `return`/`break`/`continue` -> thread mutated vars cleanly with ZERO duplication!
        if not self._has_loop_ctrl_or_return(then_body) and not self._has_loop_ctrl_or_return(else_body):
            if_muts = sorted(v for v in _split_top_vars(then_body + else_body, self.reg) if v in env)
            if not if_muts:
                t_lines = self._compile_parse_seq(then_body, t_env, pctx=_ParseCtx(end_return_vars=[]))
                e_lines = self._compile_parse_seq(else_body, e_env, pctx=_ParseCtx(end_return_vars=[]))
                return self._emit_if_else_lines(_fmt_if_hdr(t_lines, e_lines), t_lines, e_lines, do_kw=" do") + self._compile_parse_seq(rest, env, pctx=pctx)

            # Determine whether to refine the merged `let` result with a subtype proof for `N - v` termination!
            sub_prop: str | None = None
            future_bounds = self._find_bound_var_in_stmts(rest)
            for idx_m, mv in enumerate(if_muts):
                if mv in future_bounds:
                    n_m = len(if_muts)
                    proj = "nextState" if n_m == 1 else "nextState" + (".2" * idx_m) + (".1" if idx_m < n_m - 1 else "")
                    sub_prop = f"{proj} ≤ {future_bounds[mv]}"
                    break
            if sub_prop is None and self._while_bound_inv is not None:
                bv, b_val, _ = self._while_bound_inv
                if self._stmt_checks_var_with_fail(st, bv):
                    bv_e = env.get(bv, sanitize_ident(bv))
                    sub_prop = f"{bv_e} < {b_val}"

            need_sub = sub_prop is not None
            branch_pctx = _ParseCtx(end_return_vars=if_muts, end_subtype_proof=need_sub)
            t_lines = self._compile_parse_seq(then_body, t_env, pctx=branch_pctx)
            e_lines = self._compile_parse_seq(else_body, e_env, pctx=branch_pctx)
            env2 = dict(env)
            new_names = [sanitize_ident(v) for v in if_muts]
            for v, nv in zip(if_muts, new_names):
                env2[v] = nv
                if v == "pointer":
                    self._refresh_local_ptr(env2, nv)
            pat = new_names[0] if len(new_names) == 1 else "(" + ", ".join(new_names) + ")"
            if_hdr = _fmt_if_hdr(t_lines, e_lines, force_dite=need_sub)
            if need_sub:
                h_sub = "boundProof"
                mut_tys = [env.get(f"_ty_{v}", "") for v in if_muts]
                if all(mt and not is_bare_type_ctor(mt, self.reg) for mt in mut_tys):
                    tup_ty = " × ".join(f"({mt})" if " " in mt else mt for mt in mut_tys)
                    sub_ty = f"{{ nextState : {tup_ty} // {sub_prop} }}"
                else:
                    sub_ty = f"{{ nextState // {sub_prop} }}"
                hdr_bind = f"let ⟨{pat}, {h_sub}⟩ : {sub_ty} ← {if_hdr}"
            else:
                hdr_bind = f"let {pat} ← {if_hdr}"
            return self._emit_if_else_lines(hdr_bind, t_lines, e_lines, do_kw=" do") + self._compile_parse_seq(rest, env2, pctx=pctx)

        # Case 4: `then` exits (e.g. `break`/`continue`/`return`) and `else` falls through -> inline `rest` only in `else`
        if self._always_exits(then_body):
            t_lines = self._compile_parse_seq(then_body, dict(env), pctx=pctx)
            e_lines = self._compile_parse_seq(else_body + rest, dict(env), pctx=pctx)
            return self._emit_if_else_lines(_fmt_if_hdr(t_lines, e_lines), t_lines, e_lines, do_kw=" do")

        # General fallback
        t_lines = self._compile_parse_seq(then_body + rest, dict(env), pctx=pctx)
        e_lines = self._compile_parse_seq(else_body + rest, dict(env), pctx=pctx)
        return self._emit_if_else_lines(_fmt_if_hdr(t_lines, e_lines), t_lines, e_lines, do_kw=" do")

    def _build_parse_loop_ok_pat(
        self,
        mut_vars: list[str],
        rest: list[Stmt],
        env: dict[str, str],
        *,
        pctx: _ParseCtx,
        refresh_ptr: bool = False,
    ) -> tuple[str, dict[str, str]]:
        """Build the post-loop `.completed` binder pattern and updated env for `ParseM` loops."""
        env2 = dict(env)
        if not mut_vars:
            return "_", env2
        pats: list[str] = []
        for v in mut_vars:
            nv = sanitize_ident(v)
            used = (
                _stmts_mention_var(rest, v)
                or (pctx.loop_state_vars is not None and v in pctx.loop_state_vars)
                or (pctx.end_return_vars is not None and v in pctx.end_return_vars)
            )
            pats.append(nv if used else "_")
            env2[v] = nv
            if refresh_ptr and v == "pointer" and used:
                self._refresh_local_ptr(env2, nv)
        ok_pat = pats[0] if len(pats) == 1 else "(" + ", ".join(pats) + ")"
        return ok_pat, env2

    def _emit_parse_loop_outcome_match(
        self,
        out: list[str],
        res_v: str,
        ok_pat: str,
        rest: list[Stmt],
        env2: dict[str, str],
        *,
        pctx: _ParseCtx,
    ) -> list[str]:
        """Emit `match loopResult with` continuation for `ParseM` `forEachLoopM` / `while`."""
        out.append(f"match {res_v} with")
        if self._while_rec is not None:
            _, _, outer_direct, _ = self._while_rec
            out.append("| .earlyReturn value => pure value" if outer_direct else "| .earlyReturn value => pure (Bikeshed2Lean.LoopOutcome.earlyReturn value)")
        elif pctx.in_loop_ret is not None:
            out.append("| .earlyReturn value => pure (Bikeshed2Lean.LoopStep.ret value)")
        else:
            out.append("| .earlyReturn value => pure value")
        out.append(f"| .completed {ok_pat} => do")
        out.extend("  " + ln for ln in self._compile_parse_seq(rest, env2, pctx=pctx))
        return out

    def _compile_parse_foreach(self, st: Stmt, rest: list[Stmt], env: dict[str, str], *, pctx: _ParseCtx) -> list[str]:
        loop_var: str = st.data["var"]
        seq_toks: list[Tok] = st.data["seq"]
        body: list[Stmt] = st.data["body"]
        line = st.line
        seq_iter_p, elem_ty = self._compile_seq_iter_info(seq_toks, env, line)
        lv = sanitize_ident(loop_var)
        mut_vars, state_binder, body_env = self._prep_foreach_state(body, env, {loop_var})
        body_env[loop_var] = lv
        if elem_ty:
            body_env[f"_ty_{loop_var}"] = elem_ty
            body_env[f"_ty_{lv}"] = elem_ty
        ret_ty = pctx.in_loop_ret or self.ret_type
        prev_while = self._while_rec
        self._while_rec = None
        try:
            body_lines = self._compile_parse_seq(body, body_env, pctx=_ParseCtx(in_loop_ret=ret_ty, loop_state_vars=mut_vars))
        finally:
            self._while_rec = prev_while
        out = [f"let loopResult ← Bikeshed2Lean.forEachLoopM ({seq_iter_p}) (fun {lv} {state_binder} => do"]
        out.extend("  " + ln for ln in body_lines)
        out.append(f") {self._state_tuple(mut_vars, env)}")
        ok_pat, env2 = self._build_parse_loop_ok_pat(mut_vars, rest, env, pctx=pctx)
        return self._emit_parse_loop_outcome_match(out, "loopResult", ok_pat, rest, env2, pctx=pctx)

    def _compile_parse_while(self, st: Stmt, rest: list[Stmt], env: dict[str, str], *, pctx: _ParseCtx) -> list[str]:
        term: dict[str, Any] | None = st.data.get("termination")
        line = st.line
        if term is None:
            raise CompileError(
                '`While` loop in ParseM is missing a termination measure; add a `Note: Termination: ...` or `<p class="note">Termination: ...</p>` note.',
                source=self.source,
                line=line,
            )
        body: list[Stmt] = st.data["body"]
        mut_vars = sorted(
            v
            for v in _split_top_vars(
                body,
                self.reg,
                state_struct_var=self.state_struct_var,
                state_struct_type=self.state_struct_type,
            )
            if v in env
        )
        if not mut_vars:
            raise CompileError("`While` loop in ParseM mutates no state variables.", source=self.source, line=line)

        loop_fn = self._alloc_loop_name()
        param_binders, _, state_ty, body_env = self._prep_while_params(mut_vars, env, wrap_spaces=True, refresh_ptr=True)
        ret_ty = pctx.in_loop_ret or self.ret_type
        err_ty = self.error_type or "Unit"
        cond_e = self.expr.compile_cond(st.data["cond"], body_env, line)

        # For `N - v` termination, thread an upper-bound invariant `(boundProof : v ≤ N)` ONLY when `v < N` isn't already in `cond_e`!
        bound_inv: tuple[str, int, str] | None = None
        if term["kind"] == "sub" and term["var"] in body_env:
            bv_name = body_env[term["var"]]
            b_val = int(term["bound"])
            if f"{bv_name} < {b_val}" not in cond_e:
                hyp_nm = "boundProof"
                param_binders.append(f"({hyp_nm} : {bv_name} ≤ {b_val})")
                bound_inv = (term["var"], b_val, hyp_nm)

        # For `remaining_cps` with local `Int` pointer, compute `((inputChars.length : Int) - pointer).toNat` and guard bounds
        local_ptr_guard: str | None = None
        if term["kind"] == "remaining_cps" and "_local_ptr_cs" in body_env and "pointer" in body_env:
            cs_len_target = body_env.get("_local_ptr_cs_expr") or body_env["_local_ptr_cs"]
            ptr_l = body_env["pointer"]
            term_expr = f"((List.length {cs_len_target} : Int) - {ptr_l}).toNat"
            dec_tactic = "all_goals ((try simp_all +zetaDelta); try omega)"
            local_ptr_guard = f"0 ≤ {ptr_l} ∧ {ptr_l} < (List.length {cs_len_target} : Int)"
        else:
            term_expr, _ = self._format_termination(term, body_env, line)
            dec_tactic = "all_goals ((try simp_all +zetaDelta); try omega)"

        use_outcome = self._has_return_stmt(body)
        prev_while = self._while_rec
        prev_bound = self._while_bound_inv
        self._while_rec = (loop_fn, mut_vars, not use_outcome, ret_ty)
        self._while_bound_inv = bound_inv
        self._while_depth += 1
        try:
            body_lines = self._compile_parse_seq(body, body_env, pctx=_ParseCtx(in_loop_ret=ret_ty, loop_state_vars=mut_vars))
        finally:
            self._while_depth -= 1
            for dk in [k for k in self._while_counts if k > self._while_depth]:
                self._while_counts.pop(dk, None)
            self._while_rec = prev_while
            self._while_bound_inv = prev_bound

        if use_outcome:
            ret_sig = f" : Bikeshed2Lean.ParseM {err_ty} (Bikeshed2Lean.LoopOutcome ({state_ty}) ({ret_ty}))" if "_" not in state_ty else f" : Bikeshed2Lean.ParseM {err_ty} (Bikeshed2Lean.LoopOutcome _ ({ret_ty}))"
            base_ret = f"pure (Bikeshed2Lean.LoopOutcome.completed {self._state_tuple(mut_vars, body_env)})"
        else:
            ret_sig = f" : Bikeshed2Lean.ParseM {err_ty} ({state_ty})" if "_" not in state_ty else f" : Bikeshed2Lean.ParseM {err_ty} _"
            base_ret = f"pure {self._state_tuple(mut_vars, body_env)}"

        out: list[str] = [f"let rec {loop_fn} {' '.join(param_binders)}{ret_sig} := do"]
        if local_ptr_guard is not None:
            out.append(f"  if pointerProof : ({local_ptr_guard}) then do")
            out.append(f"    if loopCondition : ({cond_e}) then do")
            out.extend("      " + ln for ln in body_lines)
            out.append("    else")
            out.append(f"      {base_ret}")
            out.append("  else")
            out.append(f"    {base_ret}")
        else:
            out.append(f"  if loopCondition : ({cond_e}) then do")
            out.extend("    " + ln for ln in body_lines)
            out.append("  else")
            out.append(f"    {base_ret}")
        out.append(f"termination_by {term_expr}")
        out.append(f"decreasing_by {dec_tactic}")

        init_args = " ".join(env.get(v, sanitize_ident(v)) for v in mut_vars)
        if bound_inv is not None:
            init_args += " (by (try simp_all +zetaDelta); try omega)"

        ok_pat, env2 = self._build_parse_loop_ok_pat(mut_vars, rest, env, pctx=pctx, refresh_ptr=True)
        if not use_outcome:
            out.append(f"let {ok_pat} ← {loop_fn} {init_args}")
            return out + self._compile_parse_seq(rest, env2, pctx=pctx)

        out.append(f"let loopResult ← {loop_fn} {init_args}")
        return self._emit_parse_loop_outcome_match(out, "loopResult", ok_pat, rest, env2, pctx=pctx)

    # --- Monadic `StepM` (State-Machine) Compilation ---

    def _step_end_stmt(self) -> str:
        return "pure (Bikeshed2Lean.LoopStep.continue_ ())" if self._in_step_foreach else "pure ()"

    def _stmts_mutate_env(self, stmts: list[Stmt]) -> bool:
        for st in stmts:
            if st.kind in ("set", "append", "prepend", "replace_at", "call_stmt", "inc", "dec", "foreach"):
                return True
            if st.kind == "if" and (self._stmts_mutate_env(st.data["then"]) or self._stmts_mutate_env(st.data["else"])):
                return True
        return False

    def _step_mutated_env_fields(self, stmts: list[Stmt]) -> set[str]:
        """Collect which `Env` field names are mutated inside `stmts`."""
        muts: set[str] = set()
        for st in stmts:
            k = st.kind
            if k in ("set", "append", "prepend", "inc", "dec"):
                tgt = st.data.get("target") or []
                if isinstance(tgt, list) and tgt:
                    v0 = next((t.val for t in tgt if isinstance(t, Tok) and t.kind == "var"), None)
                    if v0:
                        fld = sanitize_ident(v0)
                        if fld in self.env_field_names:
                            muts.add(fld)
            elif k == "replace_at":
                v = st.data.get("target")
                if isinstance(v, str):
                    fld = sanitize_ident(v)
                    if fld in self.env_field_names:
                        muts.add(fld)
            elif k == "call_stmt":
                vs = [t.val for t in st.data.get("toks", []) if isinstance(t, Tok) and t.kind == "var"]
                if vs:
                    fld = sanitize_ident(vs[0])
                    if fld in self.env_field_names:
                        muts.add(fld)
            elif k == "foreach":
                muts |= self._step_mutated_env_fields(st.data["body"])
            elif k == "if":
                muts |= self._step_mutated_env_fields(st.data["then"])
                muts |= self._step_mutated_env_fields(st.data["else"])
        return muts

    def _advance_ssa_env(
        self,
        env: dict[str, str],
        new_e: str,
        mutated_field: str | None,
        *,
        const_str_lit: bool = False,
    ) -> dict[str, str]:
        """Advance SSA `env` pointer to `new_e`, invalidating facts on `mutated_field` while preserving unmodified fields."""
        old_e = env.get("_cur_env", "env")
        env2 = dict(env)
        env2["_cur_env"] = new_e
        for f in self.env_field_names:
            env2[f] = f"{new_e}.{f}"
            for orig_k, orig_v in env.items():
                if not orig_k.startswith("_") and orig_v == f"{old_e}.{f}":
                    env2[orig_k] = f"{new_e}.{f}"
        # With lexical shadowing (`new_e == old_e == "env"`), pop invalidated proofs on `mutated_field` (or all fields if `None`),
        # while propagating unmodified field-level proofs (`{ env with g := ... }.f = env.f` definitionally).
        pfxs = ("_refined_hyp_", "_refined_ty_", "_sum_variant_", "_sum_pred_hyp_", "_sum_pred_fn_")
        saved_const_ty: str | None = None
        for k_h, v_h in list(env.items()):
            for pfx in pfxs:
                if k_h.startswith(f"{pfx}{old_e}."):
                    tail = k_h[len(f"{pfx}{old_e}.") :]
                    head_fld = tail.split(".", 1)[0]
                    if mutated_field is None or head_fld == mutated_field:
                        if const_str_lit and pfx == "_refined_ty_" and "." not in tail and head_fld == mutated_field:
                            saved_const_ty = v_h
                        env2.pop(k_h, None)
                    elif new_e != old_e:
                        env2[f"{pfx}{new_e}.{tail}"] = v_h
        if saved_const_ty is not None and mutated_field is not None:
            env2[f"_refined_ty_{new_e}.{mutated_field}"] = saved_const_ty
            env2[f"_refined_hyp_{new_e}.{mutated_field}"] = "rfl"
        return env2

    def _step_return_env_stmt(
        self,
        env: dict[str, str],
        clauses: list[tuple[str, str, str, Any]] | None,
        *,
        is_then_branch: bool = False,
        dite_hyp: str | None = None,
    ) -> str:
        cur_e = env.get("_cur_env", "env")
        if not clauses:
            return f"pure {cur_e}"
        prfs: list[str] = []
        for _, ckind, cfld, cmeta in clauses:
            if ckind == "eq":
                prfs.append("rfl")
            elif ckind == "refined":
                prfs.append(env.get(f"_refined_hyp_{cur_e}.{cfld}", "(by simp_all +zetaDelta)"))
            elif ckind == "guard_set":
                if is_then_branch:
                    prfs.append("Or.inl rfl")
                elif dite_hyp:
                    prfs.append(f"Or.inr {dite_hyp}")
                else:
                    prfs.append("(by simp_all +zetaDelta)")
            elif ckind == "sum_pred":
                hyp = env.get(f"_sum_pred_hyp_{cur_e}.{cfld}")
                if hyp:
                    prfs.append(hyp)
                else:
                    pfn_s = cmeta[0] if isinstance(cmeta, tuple) and cmeta else ""
                    if pfn_s:
                        prfs.append(
                            f"(by first | (simp_all +zetaDelta; done) "
                            f"| (simp_all +zetaDelta [{pfn_s}]; done) "
                            f"| (dsimp only [{cur_e}, {pfn_s}]; (try clear {cur_e}); "
                            f"split <;> (first | (simp_all; done) | (exfalso; simp_all; done) | (exfalso; simp_all [{pfn_s}]; done) | (simp_all [{pfn_s}]; done) | (simp_all +zetaDelta [{pfn_s}]; done))))"
                        )
                    else:
                        prfs.append("(by simp_all +zetaDelta)")
            else:
                prfs.append("(by simp_all +zetaDelta)")
        if len(prfs) == 1:
            return f"pure ⟨{cur_e}, {prfs[0]}⟩"
        return f"pure ⟨{cur_e}, ⟨{', '.join(prfs)}⟩⟩"

    def _compile_step_seq(
        self,
        stmts: list[Stmt],
        env: dict[str, str],
        *,
        env_dirty: bool = False,
        end_return_env: bool = False,
        end_env_clauses: list[tuple[str, str, str, Any]] | None = None,
        branch_is_then: bool = False,
        branch_dite_hyp: str | None = None,
    ) -> list[str]:
        ssa = self.use_ssa_env and not self._in_step_foreach
        cur_e = env.get("_cur_env", "env")

        if not stmts:
            if end_return_env:
                return [
                    self._step_return_env_stmt(
                        env,
                        end_env_clauses,
                        is_then_branch=branch_is_then,
                        dite_hyp=branch_dite_hyp,
                    )
                ]
            return [self._step_end_stmt()]

        st = stmts[0]
        rest = stmts[1:]
        k = st.kind
        line = st.line
        prefix: list[str] = []

        def finish_tail(next_env: dict[str, str], next_dirty: bool) -> list[str]:
            if rest:
                return self._compile_step_seq(
                    rest,
                    next_env,
                    env_dirty=next_dirty,
                    end_return_env=end_return_env,
                    end_env_clauses=end_env_clauses,
                    branch_is_then=branch_is_then,
                    branch_dite_hyp=branch_dite_hyp,
                )
            if end_return_env:
                return [
                    self._step_return_env_stmt(
                        next_env,
                        end_env_clauses,
                        is_then_branch=branch_is_then,
                        dite_hyp=branch_dite_hyp,
                    )
                ]
            if self._in_step_foreach:
                return [self._step_end_stmt()]
            return []

        # Lazily emit `let env ← Bikeshed2Lean.getEnv` ONLY in non-SSA mode when `env_dirty`.
        def ensure_fresh_env(used_expr: str) -> bool:
            if not ssa and env_dirty and self.env_field_names and re.search(r"\benv\.", used_expr):
                prefix.append("let env ← Bikeshed2Lean.getEnv")
                return False
            return env_dirty

        if k == "assert":
            a_lines, env2 = self._emit_mid_assert(st, env)
            return a_lines + finish_tail(env2, env_dirty)

        if k == "record_error":
            lines = [f"Bikeshed2Lean.MonadParse.recordError .{st.data['ctor']}"]
            lines.extend(finish_tail(env, env_dirty))
            return lines

        if k in ("return_failure", "throw"):
            return ["Bikeshed2Lean.MonadParse.fail"]

        if k == "return":
            return ["Bikeshed2Lean.finish"]

        if k == "continue":
            if self._in_step_foreach:
                return ["pure (Bikeshed2Lean.LoopStep.continue_ ())"]
            if end_return_env:
                return [self._step_return_env_stmt(env, end_env_clauses, is_then_branch=branch_is_then, dite_hyp=branch_dite_hyp)]
            return ["pure ()"]

        if k == "break":
            if self._in_step_foreach:
                return ["pure (Bikeshed2Lean.LoopStep.stop ())"]
            if end_return_env:
                return [self._step_return_env_stmt(env, end_env_clauses, is_then_branch=branch_is_then, dite_hyp=branch_dite_hyp)]
            return ["pure ()"]

        if k == "start_over":
            lines = ["Bikeshed2Lean.startOver"]
            lines.extend(finish_tail(env, env_dirty))
            return lines

        if k in ("inc", "dec"):
            tgt_toks: list[Tok] = st.data["target"]
            delta = self.expr.compile_expr(st.data["expr"], env, line)
            op = "+" if k == "inc" else "-"
            env2 = env
            cur_dirty = env_dirty
            if len(tgt_toks) >= 2 and tgt_toks[0].kind == "var" and tgt_toks[1].kind == "text" and tgt_toks[1].val.lstrip().startswith("'s"):
                obj_var = sanitize_ident(tgt_toks[0].val)
                fld_name, _ = self._resolve_struct_field(tgt_toks[1:], line)
                if ssa:
                    new_e = "env"
                    lines = [
                        f"let {new_e} := {{ {cur_e} with {obj_var} := {{ {cur_e}.{obj_var} with {fld_name} := {cur_e}.{obj_var}.{fld_name} {op} {delta} }} }}",
                        f"Bikeshed2Lean.setEnv {new_e}",
                    ]
                    env2 = self._advance_ssa_env(env, new_e, obj_var)
                else:
                    lines = [
                        f"Bikeshed2Lean.modifyEnv fun env => {{ env with {obj_var} := {{ env.{obj_var} with {fld_name} := env.{obj_var}.{fld_name} {op} {delta} }} }}"
                    ]
                    cur_dirty = True
            else:
                v = next((t.val for t in tgt_toks if t.kind == "var"), "")
                if v == "pointer":
                    cur_dirty = ensure_fresh_env(delta)
                    fn_p = "increasePointer" if k == "inc" else "decreasePointer"
                    lines = list(prefix) + [f"Bikeshed2Lean.{fn_p} ({delta})"]
                else:
                    fld = sanitize_ident(v)
                    if ssa:
                        new_e = "env"
                        lines = [
                            f"let {new_e} := {{ {cur_e} with {fld} := {cur_e}.{fld} {op} {delta} }}",
                            f"Bikeshed2Lean.setEnv {new_e}",
                        ]
                        env2 = self._advance_ssa_env(env, new_e, fld)
                    else:
                        lines = [f"Bikeshed2Lean.modifyEnv fun env => {{ env with {fld} := env.{fld} {op} {delta} }}"]
                        cur_dirty = True
            lines.extend(finish_tail(env2, cur_dirty))
            return lines

        if k == "set":
            tgt_toks = st.data["target"]
            expr_toks = st.data["expr"]
            rhs_e = self.expr.compile_expr(expr_toks, env, line)
            state_var = env.get("_state_var", "state")
            env2 = env
            cur_dirty = env_dirty
            if len(tgt_toks) == 1 and tgt_toks[0].kind == "var" and tgt_toks[0].val == state_var:
                cur_dirty = ensure_fresh_env(rhs_e)
                lines = list(prefix) + [f"Bikeshed2Lean.setState {rhs_e}"]
            elif len(tgt_toks) >= 2 and tgt_toks[0].kind == "var" and tgt_toks[1].kind == "text" and tgt_toks[1].val.lstrip().startswith("'s"):
                obj_var = sanitize_ident(tgt_toks[0].val)
                fld_name, fld_ty = self._resolve_struct_field(tgt_toks[1:], line)
                rhs_c = _coerce_rhs_to_type(rhs_e, expr_toks, fld_ty, env, self.expr, line)
                if ssa:
                    new_e = "env"
                    lines = [
                        f"let {new_e} := {{ {cur_e} with {obj_var} := {{ {cur_e}.{obj_var} with {fld_name} := {rhs_c} }} }}",
                        f"Bikeshed2Lean.setEnv {new_e}",
                    ]
                    env2 = self._advance_ssa_env(env, new_e, obj_var)
                    # Propagate sum-variant knowledge if setting a sum field or non-sum field of `obj_var`
                    sum_sym = self.reg.find_sum_type(fld_ty)
                    if sum_sym is not None and sum_sym.ctors:
                        for c in sum_sym.ctors:
                            if f".{c.ctor}" in rhs_c:
                                env2[f"_sum_variant_{new_e}.{obj_var}.{fld_name}"] = c.ctor
                                break
                    else:
                        # Non-sum sub-field modified: preserve sum-variant & sum-pred facts on sibling subfields!
                        for k_h, v_h in list(env.items()):
                            if k_h.startswith(f"_sum_variant_{cur_e}.{obj_var}.") and not k_h.endswith(f".{fld_name}"):
                                tail = k_h[len(f"_sum_variant_{cur_e}.") :]
                                env2[f"_sum_variant_{new_e}.{tail}"] = v_h
                else:
                    lines = [
                        f"Bikeshed2Lean.modifyEnv fun env => {{ env with {obj_var} := {{ env.{obj_var} with {fld_name} := {rhs_c} }} }}"
                    ]
                    cur_dirty = True
            else:
                v = next((t.val for t in tgt_toks if t.kind == "var"), None)
                if v is None:
                    raise CompileError(f"Expected `<var>` in StepM Set: {tok_str(tgt_toks)}", source=self.source, line=line)
                fld = sanitize_ident(v)
                if fld in self.env_field_names or v in self.env_field_names:
                    ft = self.env_field_types.get(fld) or env.get(f"_ty_{v}", "")
                    rhs_c = _coerce_rhs_to_type(rhs_e, expr_toks, ft, env, self.expr, line)
                    if ssa:
                        new_e = "env"
                        lines = [
                            f"let {new_e} := {{ {cur_e} with {fld} := {rhs_c} }}",
                            f"Bikeshed2Lean.setEnv {new_e}",
                        ]
                        is_const_lit = rhs_c.startswith('"') and rhs_c.endswith('"')
                        env2 = self._advance_ssa_env(env, new_e, fld, const_str_lit=is_const_lit)
                        if f"_refined_hyp_{rhs_c}" in env:
                            env2[f"_refined_hyp_{new_e}.{fld}"] = env[f"_refined_hyp_{rhs_c}"]
                            env2[f"_refined_ty_{new_e}.{fld}"] = env.get(f"_refined_ty_{rhs_c}", "")
                    else:
                        lines = [f"Bikeshed2Lean.modifyEnv fun env => {{ env with {fld} := {rhs_c} }}"]
                        cur_dirty = True
                else:
                    lt = env.get(f"_ty_{v}", "")
                    rhs_c = f"({rhs_e} : {lt})" if lt and rhs_e == '""' and lt != "String" else _coerce_rhs_to_type(rhs_e, expr_toks, lt, env, self.expr, line)
                    cur_dirty = ensure_fresh_env(rhs_c)
                    nv = fld
                    env2 = dict(env)
                    env2[v] = nv
                    lines = list(prefix) + ([f"let {nv} := {rhs_c}"] if ssa else [f"let {nv} ← pure ({rhs_c})"])
            lines.extend(finish_tail(env2, cur_dirty))
            return lines

        if k == "let":
            vars_: list[str] = st.data["vars"]
            expr_toks = st.data["expr"]
            p_sym = self._find_call_with_effect(expr_toks, "parse", line)
            if p_sym is not None and len(vars_) == 1:
                p_call = self.expr.compile_expr(expr_toks, env, line)
                cur_dirty = ensure_fresh_env(p_call)
                lines = list(prefix)
                pr_tmp = "parseResult"
                lv = sanitize_ident(vars_[0])
                lines.append(f"let {pr_tmp} ← pure ({p_call})")
                lines.append(f"Bikeshed2Lean.recordErrors {pr_tmp}.errors")
                env2 = dict(env)
                env2[vars_[0]] = lv
                if p_sym.return_type:
                    env2[f"_ty_{vars_[0]}"] = p_sym.return_type
                    env2[f"_ty_{lv}"] = p_sym.return_type
                next_rest = rest
                if (
                    rest
                    and rest[0].kind == "if"
                    and not rest[0].data["else"]
                    and len(rest[0].data["then"]) == 1
                    and rest[0].data["then"][0].kind == "return_failure"
                    and _cond_mentions_var(rest[0].data["cond"], vars_[0])
                ):
                    next_rest = rest[1:]
                lines.append(f"match {pr_tmp}.value with")
                lines.append("| none => Bikeshed2Lean.MonadParse.fail")
                lines.append(f"| some {lv} => do")
                sub = self._compile_step_seq(
                    next_rest,
                    env2,
                    env_dirty=cur_dirty,
                    end_return_env=end_return_env,
                    end_env_clauses=end_env_clauses,
                    branch_is_then=branch_is_then,
                    branch_dite_hyp=branch_dite_hyp,
                )
                lines.extend("  " + ln for ln in sub)
                return lines

            rhs_e = self.expr.compile_expr(expr_toks, env, line)
            cur_dirty = ensure_fresh_env(rhs_e)
            lines = list(prefix)
            env2 = dict(env)
            for v in vars_:
                lv = sanitize_ident(v)
                v_ty = self._infer_expr_type(expr_toks, env, st.data.get("var_types", {}).get(v)) or self.expr._infer_toks_type(expr_toks, env, line)
                if ssa:
                    # Plain `let` preserves definitional equality for downstream `Assert:` proof synthesis
                    lines.append(f"let {lv} := {rhs_e}")
                else:
                    lines.append(f"let {lv} ← pure ({rhs_e})")
                env2[v] = lv
                if v_ty:
                    env2[f"_ty_{v}"] = v_ty
                    env2[f"_ty_{lv}"] = v_ty
            lines.extend(finish_tail(env2, cur_dirty))
            return lines

        if k in ("append", "prepend"):
            expr_toks = st.data["expr"]
            tgt_toks = st.data["target"]
            append_sym: Symbol | None = st.data.get("sym")
            val_e = self.expr.compile_expr(expr_toks, env, line)
            val_ty = self.expr._infer_toks_type(expr_toks, env, line) or self._infer_expr_type(expr_toks, env, None)
            if val_ty == "Option Char":
                val_e = f"({val_e}.getD '\\x00')"
                val_ty = "Char"
            is_prepend = k == "prepend"
            lines = []
            env2 = env
            cur_dirty = env_dirty
            if len(tgt_toks) >= 2 and tgt_toks[0].kind == "var" and tgt_toks[1].kind == "text" and tgt_toks[1].val.lstrip().startswith("'s"):
                obj_var = sanitize_ident(tgt_toks[0].val)
                fld_name, fld_ty = self._resolve_struct_field(tgt_toks[1:], line)
                env_ref = cur_e if ssa else "env"
                cur_fld = f"{env_ref}.{obj_var}.{fld_name}"
                sum_sym = self.reg.find_sum_type(fld_ty)
                fld_ref = self.reg.find_refined_type(fld_ty)
                if fld_ty == "Option String":
                    upd = f"Bikeshed2Lean.appendOptionChar {cur_fld} ({val_e})" if val_ty == "Char" else f"Bikeshed2Lean.appendOptionStr {cur_fld} ({val_e})"
                elif fld_ty.startswith("Option "):
                    inner_ty = fld_ty[len("Option ") :].strip()
                    inner_ref = self.reg.find_refined_type(inner_ty)
                    if inner_ref is not None and (inner_ref.refined_base or "String") == "String":
                        if val_ty == "Char" and val_e.startswith("'"):
                            val_c = f"⟨String.singleton {val_e}, rfl⟩"
                        else:
                            val_c = _coerce_rhs_to_type(val_e, expr_toks, inner_ty, env, self.expr, line)
                        upd = f"Bikeshed2Lean.appendOption {cur_fld} ({val_c})"
                    else:
                        upd = f"Bikeshed2Lean.appendOption {cur_fld} ({val_e})"
                elif sum_sym is not None and sum_sym.ctors and len(sum_sym.ctors) == 2:
                    list_c = next((c for c in sum_sym.ctors if c.is_list), None)
                    other_c = next((c for c in sum_sym.ctors if not c.is_list), None)
                    assert list_c is not None and other_c is not None
                    active_var = env.get(f"_sum_variant_{cur_fld}", "")
                    if not active_var:
                        active_var = other_c.ctor if val_ty == "Char" else list_c.ctor
                    h_s = "caseProof"
                    imp_prf = self.expr.impossible_sum_branch_proof(sum_sym, cur_fld, env)
                    if active_var == list_c.ctor:
                        list_pay = list_c.payload_type or ""
                        elem_ty = list_pay[5:].strip() if list_pay.startswith("List ") else ""
                        val_c = _coerce_rhs_to_type(val_e, expr_toks, elem_ty, env, self.expr, line) if elem_ty else val_e
                        list_fn = self._resolve_list_append_fn(append_sym, list_pay, env)
                        if list_fn is not None:
                            list_upd = f"({list_fn} items ({val_c}))"
                        else:
                            list_upd = f"({val_c} :: items)" if is_prepend else f"(items ++ [{val_c}])"
                        other_pat = f".{other_c.ctor} _" if other_c.payload_type else f".{other_c.ctor}"
                        upd = f"(match {h_s} : {cur_fld} with | .{list_c.ctor} items => .{list_c.ctor} {list_upd} | {other_pat} => {imp_prf})"
                    else:
                        pay_ty = other_c.payload_type or "String"
                        pay_ref = self.reg.find_refined_type(pay_ty)
                        if pay_ref is not None and (pay_ref.refined_base or "String") == "String":
                            s_upd = self._compile_refined_append("strVal", val_e, expr_toks, pay_ref, env, line, is_prepend=is_prepend)
                        elif val_ty == "Char":
                            s_upd = f"(String.singleton ({val_e}) ++ strVal)" if is_prepend else f"(strVal.push ({val_e}))"
                        else:
                            s_upd = f"(({val_e}) ++ strVal)" if is_prepend else f"(strVal ++ ({val_e}))"
                        upd = f"(match {h_s} : {cur_fld} with | .{other_c.ctor} strVal => .{other_c.ctor} ({s_upd}) | .{list_c.ctor} _ => {imp_prf})"
                elif fld_ref is not None and (fld_ref.refined_base or "String") == "String":
                    upd = self._compile_refined_append(cur_fld, val_e, expr_toks, fld_ref, env, line, is_prepend=is_prepend)
                elif fld_ty == "String":
                    if val_ty == "Char":
                        upd = f"(String.singleton ({val_e}) ++ {cur_fld})" if is_prepend else f"({cur_fld}.push ({val_e}))"
                    else:
                        upd = f"(({val_e}) ++ {cur_fld})" if is_prepend else f"({cur_fld} ++ ({val_e}))"
                elif fld_ty.startswith("List "):
                    elem_ty = fld_ty[5:].strip()
                    val_c = _coerce_rhs_to_type(val_e, expr_toks, elem_ty, env, self.expr, line)
                    list_fn = self._resolve_list_append_fn(append_sym, fld_ty, env)
                    if list_fn is not None:
                        upd = f"({list_fn} {cur_fld} ({val_c}))"
                    else:
                        upd = f"(({val_c}) :: {cur_fld})" if is_prepend else f"({cur_fld} ++ [{val_c}])"
                else:
                    upd = f"({cur_fld} ++ ({val_e}))"
                if ssa:
                    new_e = "env"
                    lines.append(f"let {new_e} := {{ {cur_e} with {obj_var} := {{ {cur_e}.{obj_var} with {fld_name} := {upd} }} }}")
                    lines.append(f"Bikeshed2Lean.setEnv {new_e}")
                    env2 = self._advance_ssa_env(env, new_e, obj_var)
                    if sum_sym is not None and f"_sum_variant_{cur_fld}" in env:
                        env2[f"_sum_variant_{new_e}.{obj_var}.{fld_name}"] = env[f"_sum_variant_{cur_fld}"]
                else:
                    lines.append(f"Bikeshed2Lean.modifyEnv fun env => {{ env with {obj_var} := {{ env.{obj_var} with {fld_name} := {upd} }} }}")
                    cur_dirty = True
            else:
                tgt_var = next((t.val for t in tgt_toks if t.kind == "var"), None)
                if tgt_var is None:
                    raise CompileError(f"Expected target `<var>` in StepM Append/Prepend: {tok_str(tgt_toks)}", source=self.source, line=line)
                fld = sanitize_ident(tgt_var)
                ft = self.env_field_types.get(fld) or env.get(f"_ty_{tgt_var}", "")
                env_ref = cur_e if ssa else "env"
                cur_fld = f"{env_ref}.{fld}"
                ft_ref = self.reg.find_refined_type(ft)
                if ft_ref is not None and (ft_ref.refined_base or "String") == "String":
                    upd = self._compile_refined_append(cur_fld, val_e, expr_toks, ft_ref, env, line, is_prepend=is_prepend)
                elif ft == "String":
                    if val_ty == "Char":
                        upd = f"(String.singleton ({val_e}) ++ {cur_fld})" if is_prepend else f"({cur_fld}.push ({val_e}))"
                    else:
                        upd = f"(({val_e}) ++ {cur_fld})" if is_prepend else f"({cur_fld} ++ ({val_e}))"
                else:
                    list_fn = self._resolve_list_append_fn(append_sym, ft, env)
                    if list_fn is not None:
                        upd = f"({list_fn} {cur_fld} ({val_e}))"
                    else:
                        upd = f"(({val_e}) :: {cur_fld})" if is_prepend else f"({cur_fld} ++ [{val_e}])"
                if ssa:
                    new_e = "env"
                    lines.append(f"let {new_e} := {{ {cur_e} with {fld} := {upd} }}")
                    lines.append(f"Bikeshed2Lean.setEnv {new_e}")
                    env2 = self._advance_ssa_env(env, new_e, fld)
                else:
                    lines.append(f"Bikeshed2Lean.modifyEnv fun env => {{ env with {fld} := {upd} }}")
                    cur_dirty = True
            lines.extend(finish_tail(env2, cur_dirty))
            return lines

        if k == "replace_at":
            v = st.data["target"]
            fld = sanitize_ident(v)
            idx_val = int(st.data["index"])
            val_e = self.expr.compile_expr(st.data["val"], env, line)
            ft = self.env_field_types.get(fld) or env.get(f"_ty_{v}", "")
            env_ref = cur_e if ssa else "env"
            upd = f"String.ofList (Bikeshed2Lean.replaceAt {env_ref}.{fld}.toList {idx_val} {val_e})" if ft == "String" else f"Bikeshed2Lean.replaceAt {env_ref}.{fld} {idx_val} {val_e}"
            env2 = env
            cur_dirty = env_dirty
            if ssa:
                new_e = "env"
                lines = [
                    f"let {new_e} := {{ {cur_e} with {fld} := {upd} }}",
                    f"Bikeshed2Lean.setEnv {new_e}",
                ]
                env2 = self._advance_ssa_env(env, new_e, fld)
                old_h = env.get(f"_refined_hyp_{cur_e}.{fld}")
                rty = env.get(f"_refined_ty_{cur_e}.{fld}", "")
                rsym = self.reg.find_refined_type(rty) if rty else None
                if old_h and rsym is not None and ft == "String":
                    outer_s, _ = _refinement_simp_items(self.reg, [self.reg.ref_for_lean(rsym)])
                    h_new = f"{fld}Valid"
                    pfn = self.reg.ref_for_lean(rsym)
                    lines.extend(
                        [
                            f"have {h_new} : {pfn} {new_e}.{fld} = true := by",
                            f"  have prevValid := {old_h}",
                            f"  dsimp only [{new_e}]",
                            f"  simp only [{', '.join(outer_s)}, String.toList_ofList, List.all_eq_true] at prevValid ⊢",
                            "  intro char charMem",
                            "  rcases Bikeshed2Lean.mem_replaceAt _ _ _ charMem with inOrig | rfl",
                            "  · exact prevValid char inOrig",
                            "  · decide",
                        ]
                    )
                    env2[f"_refined_hyp_{new_e}.{fld}"] = h_new
                    env2[f"_refined_ty_{new_e}.{fld}"] = rty
            else:
                lines = [f"Bikeshed2Lean.modifyEnv fun env => {{ env with {fld} := {upd} }}"]
                cur_dirty = True
            lines.extend(finish_tail(env2, cur_dirty))
            return lines

        if k == "call_stmt":
            sym: Symbol = st.data["sym"]
            toks = st.data["toks"]
            if sym.effect == "mut-self":
                vs = [t.val for t in toks if t.kind == "var"]
                if vs:
                    fld = sanitize_ident(vs[0])
                    fld_ty = self.env_field_types.get(fld, "")
                    ctx_names_c = {cp.name for cp in sym.context_params}
                    val_ps = [
                        p
                        for p in sym.params
                        if not p.implicit and not p.instance and not is_proof_param(p) and p.name not in ctx_names_c
                    ]
                    proof_ps = [p for p in sym.params if not p.implicit and not p.instance and is_proof_param(p)]
                    direct_mut_args: list[str] | None = None
                    pre_proof_lines: list[str] = []
                    if (
                        ssa
                        and len(val_ps) == 1
                        and fld_ty
                        and fld_ty.split(".")[-1] == val_ps[0].type.split(".")[-1]
                    ):
                        # Pass the struct receiver `{cur_e}.{fld}` directly (prose like `Shorten u's path` still targets `u`).
                        # Bind proof arguments BEFORE `let {new_e}` so `preserves_lemma` reuses them without duplicating proofs.
                        recv = f"{cur_e}.{fld}"
                        direct_mut_args = [env[cp.name] for cp in sym.context_params if cp.name in env]
                        direct_mut_args.append(recv)
                        for idx_pp, pp in enumerate(proof_ps):
                            prf_e = self.expr.synthesize_call_proof_arg(
                                pp.type,
                                {val_ps[0].name: recv},
                                {val_ps[0].name: fld_ty},
                                env,
                            )
                            pp_goal = re.sub(rf"\b{re.escape(val_ps[0].name)}\b", recv, pp.type)
                            h_arg = "argProof" if len(proof_ps) == 1 else f"argProof{idx_pp + 1}"
                            pre_proof_lines.append(f"have {h_arg} : {pp_goal} := {prf_e}")
                            direct_mut_args.append(h_arg)
                        call_e = f"({self.expr._fn_name_for(sym)} {' '.join(direct_mut_args)})"
                    else:
                        call_e = self.expr.compile_expr(toks, env, line)
                    env2 = env
                    cur_dirty = env_dirty
                    if ssa:
                        new_e = "env"
                        pres = (sym.unit_meta or {}).get("preserves_lemma")
                        h_pres: str | None = None
                        pres_stmt: str | None = None
                        pres_anon: str | None = None
                        env2 = self._advance_ssa_env(env, new_e, fld)
                        if pres:
                            lem_nm, pfn, want_val = pres
                            h_pres = f"{fld}Preserved"
                            if direct_mut_args is not None:
                                prf_rhs = f"{lem_nm} {' '.join(direct_mut_args)}"
                            else:
                                prf_rhs = f"{lem_nm} {cur_e}.{fld} (by first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [{pfn}]; done))"
                            pres_stmt = f"have {h_pres} : {pfn} {call_e} = {want_val} := {prf_rhs}"
                            pres_anon = f"have : {pfn} {call_e} = {want_val} := {prf_rhs}"
                            env2[f"_sum_pred_hyp_{new_e}.{fld}"] = h_pres
                            env2[f"_sum_pred_fn_{new_e}.{fld}"] = f"{pfn}={want_val}"
                        for k_h, v_h in list(env.items()):
                            if k_h.startswith(f"_sum_variant_{cur_e}.{fld}."):
                                tail = k_h[len(f"_sum_variant_{cur_e}.") :]
                                env2[f"_sum_variant_{new_e}.{tail}"] = v_h
                        tail_lines = finish_tail(env2, cur_dirty)
                        tail_text = "\n".join(tail_lines)
                        lines = list(pre_proof_lines)
                        # Emit preservation proof BEFORE shadowing `env`, only if the tail uses it (explicitly or via a tactic).
                        if pres_stmt is not None and h_pres is not None:
                            if re.search(rf"\b{re.escape(h_pres)}\b", tail_text):
                                lines.append(pres_stmt)
                            elif pres_anon is not None and re.search(r"\b(?:by|simp_all|omega|decide|False\.elim)\b", tail_text):
                                lines.append(pres_anon)
                        lines.append(f"let {new_e} := {{ {cur_e} with {fld} := {call_e} }}")
                        lines.append(f"Bikeshed2Lean.setEnv {new_e}")
                        lines.extend(tail_lines)
                        return lines
                    else:
                        fn = self.expr._fn_name_for(sym)
                        lines = [f"Bikeshed2Lean.modifyEnv fun env => {{ env with {fld} := {fn} env.{fld} }}"]
                        cur_dirty = True
                    lines.extend(finish_tail(env2, cur_dirty))
                    return lines
            raise CompileError(f"Unsupported StepM call_stmt for '{sym.local_name}': {tok_str(toks)}", source=self.source, line=line)

        if k == "foreach":
            loop_var: str = st.data["var"]
            seq_toks: list[Tok] = st.data["seq"]
            body: list[Stmt] = st.data["body"]
            seq_e = self.expr.compile_expr(seq_toks, env, line)
            cur_dirty = ensure_fresh_env(seq_e)
            seq_ty = self.expr._infer_toks_type(seq_toks, env, line)
            if seq_ty == "String":
                seq_e = f"{seq_e}.toList"
            lv = sanitize_ident(loop_var)
            body_env = dict(env)
            body_env[loop_var] = lv
            for f in self.env_field_names:
                body_env[f] = f"env.{f}"
            if seq_ty == "String":
                body_env[f"_ty_{loop_var}"] = "Char"
                body_env[f"_ty_{lv}"] = "Char"
            prev_fe = self._in_step_foreach
            self._in_step_foreach = True
            try:
                body_lines = self._compile_step_seq(body, body_env, env_dirty=True)
            finally:
                self._in_step_foreach = prev_fe
            lines = list(prefix) + [f"Bikeshed2Lean.forEachStepM ({seq_e}) (fun {lv} => do"]
            lines.extend("  " + ln for ln in body_lines)
            lines.append(")")
            env2 = env
            if ssa and (rest or end_return_env):
                new_e = "env"
                lines.append(f"let {new_e} ← Bikeshed2Lean.getEnv")
                env2 = self._advance_ssa_env(env, new_e, None)
            lines.extend(finish_tail(env2, True))
            return lines

        if k == "if":
            cond_e = self.expr.compile_cond(st.data["cond"], env, line)
            cur_dirty = ensure_fresh_env(cond_e)
            then_body: list[Stmt] = st.data["then"]
            else_body: list[Stmt] = st.data["else"]
            lines = list(prefix)

            dite_ref, dite_info = _extract_dite_refinements(st.data["cond"], env, self.expr, self.reg, line)

            # Check for local-var-only mutation inside `if` (e.g. `If x is "abc", set x to ""`)
            local_muts = sorted(
                v
                for v in _split_top_vars(then_body + else_body, self.reg)
                if v in env and sanitize_ident(v) not in self.env_field_names and v not in self.env_field_names and v != env.get("_state_var", "state") and v != "pointer"
            )
            if (
                local_muts
                and len(local_muts) == 1
                and len(then_body) == 1
                and then_body[0].kind == "set"
                and not else_body
            ):
                lv_orig = local_muts[0]
                lt = env.get(f"_ty_{lv_orig}", "")
                rhs_e = self.expr.compile_expr(then_body[0].data["expr"], env, then_body[0].line)
                rhs_c = f"({rhs_e} : {lt})" if lt and rhs_e == '""' and lt != "String" else _coerce_rhs_to_type(rhs_e, then_body[0].data["expr"], lt, env, self.expr, then_body[0].line)
                nv = sanitize_ident(lv_orig)
                env2 = dict(env)
                env2[lv_orig] = nv
                lines.append(f"let {nv} ← if {cond_e} then pure ({rhs_c}) else pure {env[lv_orig]}")
                lines.extend(finish_tail(env2, cur_dirty))
                return lines

            # Inside `forEachStepM`, if `then` ends with `continue` and `else` is empty, place `rest` in `else`!
            if self._in_step_foreach and rest and not else_body and self._always_exits(then_body):
                t_lines = self._compile_step_seq(then_body, dict(env), env_dirty=cur_dirty)
                e_lines = self._compile_step_seq(rest, dict(env), env_dirty=cur_dirty)
                lines.append(f"if {cond_e} then do")
                lines.extend("  " + ln for ln in t_lines)
                lines.append("else do")
                lines.extend("  " + ln for ln in e_lines)
                return lines

            # Sequential `if` in SSA `StepM` (`rest` or `end_return_env` active)
            if ssa and rest:
                muts = self._step_mutated_env_fields(then_body + else_body)
                if muts:
                    h_if = self._pick_branch_cond_name(env, extra_used=branch_dite_hyp)
                    t_env = dict(env)
                    e_env = dict(env)
                    if dite_info:
                        self._apply_dite_branches(dite_info, h_if, t_env, e_env)
                    clauses: list[tuple[str, str, str, Any]] = []
                    for f in sorted(self.env_field_names):
                        if f not in muts and (f == self.primary_env_field or f"_refined_hyp_{cur_e}.{f}" in env):
                            clauses.append((f"nextEnv.{f} = {cur_e}.{f}", "eq", f, None))
                        elif f in muts and f"_refined_hyp_{cur_e}.{f}" in env:
                            rty = env.get(f"_refined_ty_{cur_e}.{f}", "")
                            rsym = self.reg.find_refined_type(rty) if rty else None
                            if rsym is not None:
                                clauses.append((f"{self.reg.ref_for_lean(rsym)} nextEnv.{f} = true", "refined", f, rty))
                        elif f in muts and f == self.primary_env_field and f"_sum_pred_fn_{cur_e}.{f}" in env:
                            pfn_eq = env[f"_sum_pred_fn_{cur_e}.{f}"]
                            pfn_s, wv_s = pfn_eq.split("=", 1)
                            clauses.append((f"{pfn_s} nextEnv.{f} = {wv_s}", "sum_pred", f, (pfn_s, wv_s)))
                    # Strongest postcondition for single-set guard (`If cond then set env.fld := const`)
                    if len(then_body) == 1 and then_body[0].kind == "set" and not else_body:
                        st0 = then_body[0]
                        tgt0 = st0.data["target"]
                        if len(tgt0) == 1 and tgt0[0].kind == "var":
                            fld0 = sanitize_ident(tgt0[0].val)
                            if fld0 in self.env_field_names:
                                ft0 = self.env_field_types.get(fld0) or env.get(f"_ty_{tgt0[0].val}", "")
                                val0 = _coerce_rhs_to_type(
                                    self.expr.compile_expr(st0.data["expr"], env, st0.line),
                                    st0.data["expr"],
                                    ft0,
                                    env,
                                    self.expr,
                                    st0.line,
                                )
                                if not re.search(rf"\b{re.escape(cur_e)}\b", val0):
                                    cond_e_sub = re.sub(rf"\b{re.escape(cur_e)}\b", "nextEnv", cond_e)
                                    clauses.append((f"(nextEnv.{fld0} = {val0} ∨ ¬(({cond_e_sub}) = true))", "guard_set", fld0, (val0, cond_e_sub)))

                    new_e = "env"
                    env2 = self._advance_ssa_env(env, new_e, None)
                    # Clear stale facts on mutated fields before installing joined facts
                    for f in muts:
                        for pfx in ("_refined_hyp_", "_refined_ty_", "_sum_pred_hyp_", "_sum_pred_fn_"):
                            env2.pop(f"{pfx}{new_e}.{f}", None)
                    join_have_lines: list[str] = []
                    h_join = "joinProof" if clauses else ""
                    if clauses:
                        join_props_acc: list[str] = [env2.get("_active_join_props", "")] if env2.get("_active_join_props") else []
                        for idx_c, (cprop, ckind, cfld, cmeta) in enumerate(clauses):
                            if len(clauses) == 1:
                                proj = h_join
                            elif idx_c == len(clauses) - 1:
                                proj = h_join + (".2" * idx_c)
                            else:
                                proj = h_join + (".2" * idx_c) + ".1"
                            inst_prop = re.sub(r"\bnextEnv\b", new_e, cprop)
                            join_props_acc.append(inst_prop)
                            # Omit explicit type annotations on unpacked join proofs so Lean infers `new_env.f = old_env.f` under shadowing.
                            if ckind == "refined":
                                h_c = f"{cfld}Valid"
                                join_have_lines.append(f"have {h_c} := {proj}")
                                env2[f"_refined_hyp_{new_e}.{cfld}"] = h_c
                                env2[f"_refined_ty_{new_e}.{cfld}"] = str(cmeta)
                            elif ckind == "sum_pred":
                                h_c = f"{cfld}PredValid"
                                join_have_lines.append(f"have {h_c} := {proj}")
                                env2[f"_sum_pred_hyp_{new_e}.{cfld}"] = h_c
                                env2[f"_sum_pred_fn_{new_e}.{cfld}"] = f"{cmeta[0]}={cmeta[1]}"
                            else:
                                join_have_lines.append(f"have := {proj}")
                        env2["_active_join_props"] = " ; ".join(join_props_acc)
                    tail_lines = finish_tail(env2, False)
                    tail_text = "\n".join(tail_lines)
                    tail_uses_new_e = bool(re.search(rf"\b{re.escape(new_e)}\b", tail_text))
                    if not tail_uses_new_e and not end_return_env:
                        # Tail does not reference `env`: emit a plain `Unit`-returning `if` (no unused `env` binding or join subtype).
                        t_lines_u = self._compile_step_seq(then_body, t_env, env_dirty=False)
                        e_lines_u = self._compile_step_seq(else_body, e_env, env_dirty=False)
                        if_hdr_u = f"if {h_if} : ({cond_e}) then do" if self._branches_need_cond_proof(h_if, t_lines_u + e_lines_u) else f"if ({cond_e}) then do"
                        lines.append(if_hdr_u)
                        lines.extend("  " + ln for ln in t_lines_u)
                        lines.append("else do")
                        lines.extend("  " + ln for ln in e_lines_u)
                        lines.extend(tail_lines)
                        return lines
                    # Prune or anonymize unpacked join proofs unused by `tail_lines` so `linter.unusedVariables` never fires.
                    if join_have_lines:
                        tail_has_tactics = any(tok in tail_text for tok in ("False.elim", "simp_all", "by ", ":= by"))
                        pruned_join: list[str] = []
                        for jln in join_have_lines:
                            m_jh = re.match(r"^have\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*(.+)$", jln)
                            if m_jh:
                                jname, jrhs = m_jh.group(1), m_jh.group(2)
                                if re.search(rf"\b{re.escape(jname)}\b", tail_text):
                                    pruned_join.append(jln)
                                elif tail_has_tactics:
                                    pruned_join.append(f"have := {jrhs}")
                            elif tail_has_tactics:
                                pruned_join.append(jln)
                        join_have_lines = pruned_join
                        if not join_have_lines:
                            clauses = []
                            h_join = ""
                    t_lines = self._compile_step_seq(
                        then_body,
                        t_env,
                        env_dirty=False,
                        end_return_env=True,
                        end_env_clauses=clauses,
                        branch_is_then=True,
                        branch_dite_hyp=h_if,
                    )
                    e_lines = self._compile_step_seq(
                        else_body,
                        e_env,
                        env_dirty=False,
                        end_return_env=True,
                        end_env_clauses=clauses,
                        branch_is_then=False,
                        branch_dite_hyp=h_if,
                    )
                    if_hdr_j = f"if {h_if} : ({cond_e}) then do" if self._branches_need_cond_proof(h_if, t_lines + e_lines) else f"if ({cond_e}) then do"
                    if clauses:
                        prop_s = " ∧ ".join(c[0] for c in clauses)
                        ety_s = f" : {self.env_type_name}" if self.env_type_name else ""
                        lines.append(f"let ⟨{new_e}, {h_join}⟩ : {{ nextEnv{ety_s} // {prop_s} }} ←")
                        lines.append(f"  {if_hdr_j}")
                        lines.extend("    " + ln for ln in t_lines)
                        lines.append("  else do")
                        lines.extend("    " + ln for ln in e_lines)
                        lines.extend(join_have_lines)
                    else:
                        lines.append(f"let {new_e} ← {if_hdr_j}")
                        lines.extend("  " + ln for ln in t_lines)
                        lines.append("else do")
                        lines.extend("  " + ln for ln in e_lines)
                    lines.extend(tail_lines)
                    return lines

            # Sequential non-mutating `if` (or non-SSA `if` with `rest`)
            t_env = dict(env)
            e_env = dict(env)
            h_if = self._pick_branch_cond_name(env, extra_used=branch_dite_hyp) if (dite_ref or ssa) else ""
            if dite_info:
                self._apply_dite_branches(dite_info, h_if, t_env, e_env)

            if rest and not self._in_step_foreach:
                t_lines = self._compile_step_seq(then_body, t_env, env_dirty=cur_dirty)
                e_lines = self._compile_step_seq(else_body, e_env, env_dirty=cur_dirty)
                if_hdr = f"if {h_if} : ({cond_e}) then do" if (h_if and self._branches_need_cond_proof(h_if, t_lines + e_lines)) else (f"if ({cond_e}) then do" if ssa else f"if {cond_e} then do")
                lines.append(if_hdr)
                lines.extend("  " + ln for ln in t_lines)
                lines.append("else do")
                lines.extend("  " + ln for ln in e_lines)
                after_dirty = cur_dirty or self._stmts_mutate_env(then_body) or self._stmts_mutate_env(else_body)
                lines.extend(finish_tail(env, after_dirty))
                return lines

            t_lines = self._compile_step_seq(
                then_body,
                t_env,
                env_dirty=cur_dirty,
                end_return_env=end_return_env,
                end_env_clauses=end_env_clauses,
                branch_is_then=branch_is_then,
                branch_dite_hyp=branch_dite_hyp,
            )
            e_lines = self._compile_step_seq(
                else_body,
                e_env,
                env_dirty=cur_dirty,
                end_return_env=end_return_env,
                end_env_clauses=end_env_clauses,
                branch_is_then=branch_is_then,
                branch_dite_hyp=branch_dite_hyp,
            )
            if_hdr = f"if {h_if} : ({cond_e}) then do" if (h_if and self._branches_need_cond_proof(h_if, t_lines + e_lines)) else (f"if ({cond_e}) then do" if ssa else f"if {cond_e} then do")
            lines.append(if_hdr)
            lines.extend("  " + ln for ln in t_lines)
            lines.append("else do")
            lines.extend("  " + ln for ln in e_lines)
            return lines

        raise CompileError(f"Unsupported StepM statement kind '{k}'", source=self.source, line=line)

    def _resolve_struct_field(self, field_toks: list[Tok], line: int) -> tuple[str, str]:
        fld_ref = next((t for t in field_toks if t.kind == "ref"), None)
        if fld_ref is not None:
            fsym = self.reg.resolve_tok(fld_ref, line, required=False)
            if fsym is not None and fsym.field_name:
                return fsym.field_name, (fsym.type or fsym.return_type)
        raw_fld = " ".join(t.val for t in field_toks if t.kind in ("text", "ref")).replace("'s", "").strip()
        return sanitize_ident(raw_fld), ""


def _compile_driver_pre_stmts(
    pre_stmts: list[Stmt],
    env: dict[str, str],
    ec: ExprCompiler,
    reg: SymbolRegistry,
    *,
    state_var: str,
    opt_init_params: dict[str, str],  # param_name -> inner_type
) -> tuple[list[str], dict[str, str]]:
    """Compile pre-loop state-machine setup statements into pure Lean `let` bindings threading `initErrors`."""
    lines: list[str] = []
    cur_env = dict(env)

    def target_name(v: str) -> str:
        if v == "_pre_errors":
            return "initErrors"
        san = sanitize_ident(v)
        # Keep `Option` input params unshadowed so `h_init` (`cases <param>`) and invariant bundles still see the `Option`.
        if v in opt_init_params:
            return f"resolved{san[0].upper()}{san[1:]}"
        return san

    for st in pre_stmts:
        k = st.kind
        line = st.line
        if k == "let":
            for v in st.data["vars"]:
                if v == "pointer":
                    continue
                rhs_e = ec.compile_expr(st.data["expr"], cur_env, line)
                lv = target_name(v)
                lines.append(f"let {lv} := {rhs_e}")
                cur_env[v] = lv
        elif k == "set":
            tgt = st.data["target"]
            v = next((t.val for t in tgt if t.kind == "var"), None)
            if v:
                rhs_e = ec.compile_expr(st.data["expr"], cur_env, line)
                lv = target_name(v)
                lines.append(f"let {lv} := {rhs_e}")
                cur_env[v] = lv
        elif k == "remove_trim":
            v = st.data["target"]
            ve = cur_env.get(v, sanitize_ident(v))
            psym = reg.resolve_tok(st.data["refs"][0], line, required=True)
            assert psym is not None
            pfn = ec._fn_name_for(psym)
            lv = target_name(v)
            ty = cur_env.get(f"_ty_{v}", "String")
            rhs = f"String.ofList (Bikeshed2Lean.trimList {pfn} {ve}.toList)" if ty == "String" else f"Bikeshed2Lean.trimList {pfn} {ve}"
            lines.append(f"let {lv} := {rhs}")
            cur_env[v] = lv
        elif k == "remove_all":
            v = st.data["target"]
            ve = cur_env.get(v, sanitize_ident(v))
            psym = reg.resolve_tok(st.data["refs"][0], line, required=True)
            assert psym is not None
            pfn = ec._fn_name_for(psym)
            lv = target_name(v)
            ty = cur_env.get(f"_ty_{v}", "String")
            rhs = f"String.ofList ({ve}.toList.filter (fun char => !({pfn} char)))" if ty == "String" else f"{ve}.filter (fun item => !({pfn} item))"
            lines.append(f"let {lv} := {rhs}")
            cur_env[v] = lv
        elif k == "record_error":
            err_v = cur_env["_pre_errors"]
            new_err = "initErrors"
            lines.append(f"let {new_err} := {err_v} ++ [.{st.data['ctor']}]")
            cur_env["_pre_errors"] = new_err
            cur_env["_pre_errors_dirty"] = "1"
        elif k == "if":
            cond_e = ec.compile_cond(st.data["cond"], cur_env, line)
            then_b: list[Stmt] = st.data["then"]
            else_b: list[Stmt] = st.data["else"]
            # Identify mutated vars (plus `_pre_errors` if errors recorded)
            mut_v = sorted(v for v in _split_top_vars(then_b + else_b, reg) if v in cur_env)
            records_err = any(
                s.kind == "record_error" or (s.kind == "if" and any(x.kind == "record_error" for x in s.data["then"] + s.data["else"]))
                for s in then_b + else_b
            )
            tracked = list(mut_v) + (["_pre_errors"] if records_err else [])
            # Handle `If <opt_p> is not given: set <opt_p> to ({} : T); ...`
            opt_unwrap_v = next((v for v in opt_init_params if v in mut_v and _cond_mentions_var(st.data["cond"], v)), None)
            t_lines, t_env = _compile_driver_pre_stmts(then_b, cur_env, ec, reg, state_var=state_var, opt_init_params=opt_init_params)
            e_lines, e_env = _compile_driver_pre_stmts(else_b, cur_env, ec, reg, state_var=state_var, opt_init_params=opt_init_params)
            if t_env.get("_pre_errors_dirty") == "1" or e_env.get("_pre_errors_dirty") == "1":
                cur_env["_pre_errors_dirty"] = "1"
            if opt_unwrap_v is not None:
                # In `else` branch, `opt_unwrap_v` IS `some v`, so unwrap via `.getD {}`!
                inner_ty = opt_init_params[opt_unwrap_v]
                e_env[opt_unwrap_v] = f"({e_env[opt_unwrap_v]}.getD ({{}} : {inner_ty}))"
                cur_env[f"_ty_{opt_unwrap_v}"] = inner_ty
            if tracked:
                new_names = [target_name(v) for v in tracked]
                if len(new_names) == 1:
                    lines.append(f"let {new_names[0]} :=")
                    lines.append(f"  if {cond_e} then")
                    lines.extend("    " + ln for ln in t_lines)
                    lines.append(f"    {t_env[tracked[0]]}")
                    lines.append("  else")
                    lines.extend("    " + ln for ln in e_lines)
                    lines.append(f"    {e_env[tracked[0]]}")
                    cur_env[tracked[0]] = new_names[0]
                else:
                    # Bind the tuple to a single `let` and project each field with `.1`/`.2` so every binding stays zeta-reducible for `h_init`.
                    tup_nm = "preResult"
                    t_ret = "(" + ", ".join(t_env[v] for v in tracked) + ")"
                    e_ret = "(" + ", ".join(e_env[v] for v in tracked) + ")"
                    lines.append(f"let {tup_nm} :=")
                    lines.append(f"  if {cond_e} then")
                    lines.extend("    " + ln for ln in t_lines)
                    lines.append(f"    {t_ret}")
                    lines.append("  else")
                    lines.extend("    " + ln for ln in e_lines)
                    lines.append(f"    {e_ret}")
                    for idx_t, (v, nv) in enumerate(zip(tracked, new_names)):
                        proj = (".2" * idx_t) if idx_t == len(tracked) - 1 else ((".2" * idx_t) + ".1")
                        lines.append(f"let {nv} := {tup_nm}{proj}")
                        cur_env[v] = nv
    return lines, cur_env


def compile_state_machine_algorithm(
    algo_el: Element,
    sym: Symbol,
    params: list[ParamSpec],
    stmts: list[Stmt],
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
    *,
    error_type: str,
    inject_spec: str | None = None,
) -> list[str]:
    """Compile a `lean-kind=state-machine` algorithm into state enum, rank fn, Env struct, per-state `StepM` handlers, `StateStepProgress` via `spec_advances`, and `runStateMachine` driver."""
    line = el_line(algo_el)
    sm_idx = next((i for i, st in enumerate(stmts) if st.kind == "state_machine"), None)
    if sm_idx is None:
        raise CompileError(f"State-machine algorithm '{sym.local_name}' has no `<dl class=switch>` state machine.", source=source, line=line)

    pre_stmts_all = stmts[:sm_idx]
    top_assert_stmts: list[Stmt] = []
    pre_stmts: list[Stmt] = []
    leading_assert_phase = True
    for pst in pre_stmts_all:
        if leading_assert_phase and pst.kind == "assert":
            top_assert_stmts.append(pst)
        else:
            leading_assert_phase = False
            pre_stmts.append(pst)
    post_stmts = stmts[sm_idx + 1 :]
    sm_stmt = stmts[sm_idx]
    dl_el: Element = sm_stmt.data["dl_el"]
    state_var: str = sm_stmt.data["state_var"]
    cases: list[dict[str, Any]] = sm_stmt.data["cases"]
    term: dict[str, Any] | None = sm_stmt.data.get("termination")

    # Split leading per-state `Assert:` statements from each `<dd>` body
    case_assert_stmts: dict[int, list[Stmt]] = {}
    case_exec_bodies: dict[int, list[Stmt]] = {}
    for c_idx, case in enumerate(cases):
        ca: list[Stmt] = []
        cb: list[Stmt] = []
        in_lead = True
        for st_b in case["body"]:
            if in_lead and st_b.kind == "assert":
                ca.append(st_b)
            else:
                in_lead = False
                cb.append(st_b)
        case_assert_stmts[c_idx] = ca
        case_exec_bodies[c_idx] = cb

    state_type = el_attr(algo_el, "data-lean-state-type") or el_attr(dl_el, "data-lean-state-type") or f"{sym.local_name[0].upper()}{sym.local_name[1:]}State"
    env_type = f"{state_type[:-5]}Env" if state_type.endswith("State") and len(state_type) > 5 else f"{state_type}Env"

    # 1. Discover states & ranks from `<dt>`s and termination note
    note_ranks: dict[str, int] = (term or {}).get("ranks", {})
    all_states: list[tuple[str, str, int, int]] = []  # (ctor, label_text, rank, case_idx)
    ctor_to_case: dict[str, int] = {}
    for c_idx, case in enumerate(cases):
        for dt in case["dts"]:
            dfns = find_all(dt, "dfn", ignored_classes)
            ref_sym: Symbol | None = None
            if not dfns:
                a_els = find_all(dt, "a", ignored_classes)
                if a_els:
                    href = a_els[0].get("href") or ""
                    ref_sym = reg.resolve_href(href)
            label_txt = clean_ws(el_text(dfns[0] if dfns else dt, ignored_classes))
            ctor = (
                (el_attr(dfns[0], "data-lean-ctor") if dfns else None)
                or el_attr(dt, "data-lean-ctor")
                or (ref_sym.ctor if ref_sym is not None and ref_sym.ctor else None)
                or bs_lean.deriveSumCtorName(label_txt, "state")
                or bs_lean.deriveLeanName(label_txt, "const")
            )
            if ref_sym is not None and ref_sym.rank is not None:
                rank_val = ref_sym.rank
            else:
                low_lbl = label_txt.lower()
                if low_lbl in note_ranks:
                    rank_val = note_ranks[low_lbl]
                else:
                    stripped = re.sub(r"\s+state$", "", low_lbl)
                    if stripped in note_ranks:
                        rank_val = note_ranks[stripped]
                    else:
                        raise CompileError(
                            f"Missing termination rank for state '{label_txt}' (ctor '{ctor}'); add it to the Termination note.",
                            source=source,
                            line=el_line(dt) or line,
                        )
            all_states.append((ctor, label_txt, rank_val, c_idx))
            ctor_to_case[ctor] = c_idx

    # 2. Discover mutated parameters & local `Env` fields from `pre_stmts` + all state bodies
    all_body_stmts = [s for case in cases for s in case["body"]]
    mutated_in_machine = _split_top_vars(all_body_stmts, reg)
    mutated_in_pre = _split_top_vars(pre_stmts, reg)
    ctx_names = {cp.name for cp in sym.context_params}
    input_p = next((p for p in params if p.name not in ctx_names and p.type in ("String", "List Char")), None)
    input_p_name = input_p.name if input_p is not None else "input"

    # Identify `Option T` parameters initialized via `If <p> is not given: set <p> to new T`
    opt_init_params: dict[str, str] = {}
    for pst in pre_stmts:
        if pst.kind == "if":
            for p in params:
                if p.type.startswith("Option ") and _cond_mentions_var(pst.data["cond"], p.name):
                    for sub in pst.data["then"]:
                        if sub.kind == "set" and any(t.kind == "var" and t.val == p.name for t in sub.data["target"]):
                            opt_init_params[p.name] = p.type[len("Option ") :].strip()

    env_fields: list[tuple[str, str, str]] = []  # (field_name, field_type, default_expr)
    env_field_names: set[str] = set()
    env_field_types: dict[str, str] = {}
    init_env_map: dict[str, str] = {}
    init_types: dict[str, str] = {}

    for p in params:
        if p.implicit or p.instance:
            continue
        init_env_map[p.name] = p.name
        init_types[p.name] = p.type

    # Add mutated non-input parameters to `Env`
    primary_env_field: str | None = None
    for pst in post_stmts:
        if pst.kind == "return":
            rtoks = pst.data.get("expr") or []
            if len(rtoks) == 1 and rtoks[0].kind == "var":
                primary_env_field = sanitize_ident(rtoks[0].val)
                break
    for p in params:
        if p.implicit or p.instance or p.name in ctx_names or p.name == input_p_name or p.name == state_var:
            continue
        if p.name in mutated_in_machine or p.name in opt_init_params or (p.name in mutated_in_pre and p.name in {t.val for s in all_body_stmts for v in s.data.values() if isinstance(v, list) for t in v if isinstance(t, Tok) and t.kind == "var"}):
            fty = opt_init_params.get(p.name, p.type)
            tsym = reg.find_by_type_name(fty)
            if p.name in opt_init_params or (tsym is not None and tsym.kind == "struct"):
                def_e = f"({{}} : {fty})"
            else:
                def_e = p.default or "default"
            env_fields.append((p.name, fty, def_e))
            env_field_names.add(p.name)
            env_field_types[p.name] = fty
            init_env_map[p.name] = f"env.{p.name}"
            init_types[p.name] = fty
            if primary_env_field is None and tsym is not None and tsym.kind == "struct":
                primary_env_field = p.name

    expr_pre = ExprCompiler(reg, source, active_state_type=state_type)
    init_state_expr = f".{all_states[0][0]}"
    pre_let_env = {p.name: p.name for p in params if not p.implicit and not p.instance}
    for p in params:
        if not p.implicit and not p.instance:
            pre_let_env[f"_ty_{p.name}"] = p.type
    for pst in pre_stmts:
        if pst.kind == "let":
            rhs_e = expr_pre.compile_expr(pst.data["expr"], pre_let_env, pst.line)
            for v in pst.data["vars"]:
                if v == state_var:
                    init_state_expr = rhs_e
                    continue
                if v == "pointer":
                    continue
                fld = sanitize_ident(v)
                if fld in env_field_names:
                    continue
                fty = pst.data.get("var_types", {}).get(v)
                if not fty:
                    m_struct = re.match(r"^\(\{\}\s*:\s*([^)]+)\)$", rhs_e.strip())
                    if m_struct:
                        fty = m_struct.group(1).strip()
                    elif rhs_e in ("true", "false"):
                        fty = "Bool"
                    elif rhs_e == '""':
                        fty = "String"
                    elif rhs_e.isdigit():
                        fty = "Nat"
                    elif rhs_e == "[]":
                        fty = "List Char"
                    else:
                        fty = "String"
                env_fields.append((fld, fty, rhs_e))
                env_field_names.add(fld)
                env_field_types[fld] = fty
                init_env_map[v] = f"env.{fld}"
                init_types[v] = fty
                fty_sym = reg.find_by_type_name(fty)
                if primary_env_field is None and fty_sym is not None and fty_sym.kind == "struct":
                    primary_env_field = fld

    # Prefer a struct env field carrying a compiled `.Invariant` when picking `primary_env_field`.
    cur_prim_sym = reg.find_by_type_name(env_field_types.get(primary_env_field or "", "")) if primary_env_field else None
    if cur_prim_sym is None or cur_prim_sym.kind != "struct" or not cur_prim_sym.invariant_fn:
        for fld, fty, _ in env_fields:
            fs = reg.find_by_type_name(fty)
            if fs is not None and fs.kind == "struct" and fs.invariant_fn:
                primary_env_field = fld
                break
    if primary_env_field is None and env_fields:
        primary_env_field = env_fields[0][0]
    if primary_env_field:
        sym.unit_meta = dict(sym.unit_meta or {})
        sym.unit_meta["primary_env_field"] = primary_env_field

    # Parse optional `lean-injectable` and compute `driver_base` up front so enum/env docstrings cite the emitted driver name.
    inject_overrides: dict[str, str] = {}
    inj_pname: str | None = None
    inj_pty: str | None = None
    inj_wrapper: str | None = None
    inj_target_sym: Symbol | None = None
    if inject_spec:
        parts = inject_spec.split(":", 3)
        if len(parts) < 3:
            raise CompileError(
                f"Invalid lean-injectable {inject_spec!r}; expected '#id:param:Type[:wrapper]'.",
                source=source,
                line=line,
            )
        tid = parts[0].lstrip("#").strip()
        inj_pname = sanitize_ident(parts[1].strip())
        inj_pty = parts[2].strip()
        inj_wrapper = parts[3].strip() if len(parts) == 4 and parts[3].strip() else f"{sym.local_name}With"
        inj_target_sym = reg.resolve_href("#" + tid) or reg.local_symbols.get(tid)
        if inj_target_sym is None:
            raise CompileError(f"lean-injectable target '#{tid}' not found.", source=source, line=line)
        inject_overrides[inj_target_sym.id] = inj_pname

    # Check whether this state machine has invariants (struct `.Invariant`, leading `<ol>` `Assert:`, or per-state `<dd>` `Assert:`)
    primary_struct_ty = env_field_types.get(primary_env_field or "", "")
    primary_struct_sym = reg.find_by_type_name(primary_struct_ty) if primary_struct_ty else None
    primary_inv_fn: str | None = (
        primary_struct_sym.invariant_fn
        if (primary_struct_sym is not None and primary_struct_sym.kind == "struct" and primary_struct_sym.invariant_fn)
        else None
    )
    has_inv = bool(primary_inv_fn or top_assert_stmts or any(case_assert_stmts.values()))
    driver_base = inj_wrapper or (f"{sym.local_name}With" if has_inv else sym.local_name)

    lines: list[str] = []
    # Emit state enum unless defined externally (Pass 1 auto-registered `sm-enum-<lower>` still needs emission!)
    existing_st = reg.find_by_type_name(state_type)
    if existing_st is None or existing_st.id == f"sm-enum-{state_type.lower()}":
        lines.append(f"/-- State enum for `{driver_base}` (`{source}`:L{line}). -/")
        lines.append(f"inductive {state_type} where")
        for ctor, _, _, _ in all_states:
            lines.append(f"  | {ctor}")
        lines.append("  deriving DecidableEq, Repr, Inhabited")
        lines.append("")
        lines.append(f"instance : Bikeshed2Lean.ValueIdentity {state_type} where")
        lines.append("")

    # Emit rank function
    lines.append(f"/-- Termination rank for `{state_type}`: each step must advance the pointer or move to a strictly smaller rank. -/")
    lines.append(f"def {state_type}.rank : {state_type} → Nat")
    for ctor, _, rval, _ in all_states:
        lines.append(f"  | .{ctor} => {rval}")
    lines.append("")

    # Emit Env structure
    if env_type == "Unit" and not env_fields:
        pass
    else:
        if env_type == "Unit":
            env_type = f"{sym.local_name[0].upper()}{sym.local_name[1:]}Env"
        if reg.find_by_type_name(env_type) is None:
            lines.append(f"/-- Mutable state threaded through `{driver_base}` steps. -/")
            lines.append(f"structure {env_type} where")
            if not env_fields:
                lines.append("  dummy : Unit := ()")
            else:
                for fld, fty, init_e in env_fields:
                    lines.append(f"  {fld} : {fty} := {init_e}")
            lines.append("  deriving Repr")
            lines.append("")

    # Prepare step compilation environment
    step_env = dict(init_env_map)
    step_env["_state_var"] = state_var
    step_env["_ch"] = "c"
    step_env["_c"] = "c"
    step_env["c"] = "c"
    step_env["_rem"] = "remainingChars"
    step_env["pointer"] = "machineState.pointer"
    step_env[input_p_name] = "(String.ofList machineState.input)"
    step_types = dict(init_types)
    step_types["c"] = "Option Char"
    step_types["_rem"] = "List Char"
    step_types["remainingChars"] = "List Char"
    step_types["pointer"] = "Int"
    step_types[input_p_name] = "String"

    # Candidate read-only parameters that step functions may reference (context params, injectable, read-only algo params)
    ro_candidates: list[ParamSpec] = []
    if inj_pname and inj_pty:
        ro_candidates.append(ParamSpec(name=inj_pname, type=inj_pty))
    for p in params:
        if p.implicit or p.instance:
            continue
        if p.name == input_p_name or p.name in env_field_names or p.name == state_var:
            continue
        ro_candidates.append(ParamSpec(name=p.name, type=p.type))

    step_monad = f"Bikeshed2Lean.StepM {state_type} {error_type} {env_type} Unit"
    step_ec = ExprCompiler(reg, source, active_state_type=state_type, inject_overrides=inject_overrides)

    if has_inv:
        # Compile leading `<ol>` `Assert:` props
        pre_init_env_chk: dict[str, str] = {p.name: p.name for p in params if not p.implicit and not p.instance}
        for p in params:
            if not p.implicit and not p.instance:
                pre_init_env_chk[f"_ty_{p.name}"] = p.type
        top_assert_infos: list[AssertInfo] = [
            compile_assert_prop(st_a.data["toks"], pre_init_env_chk, expr_pre, reg, st_a.line, source)
            for st_a in top_assert_stmts
        ]

        # Compile per-state `<dd>` leading `Assert:` props (evaluated with `env` fields as `env.<f>`)
        assert_env = dict(step_env)
        for k_t, v_t in step_types.items():
            assert_env[f"_ty_{k_t}"] = v_t
        case_assert_infos: dict[int, list[AssertInfo]] = {}
        for c_idx, ca_stmts in case_assert_stmts.items():
            case_assert_infos[c_idx] = [
                compile_assert_prop(st_a.data["toks"], assert_env, step_ec, reg, st_a.line, source)
                for st_a in ca_stmts
            ]

        has_state_asserts = any(case_assert_infos.values())
        all_sa_text = "\n".join(ai.prop for infos in case_assert_infos.values() for ai in infos)

        # Read-only params referenced in `<driver>_inv` (including `Option <PrimaryStruct>` params for invariant propagation)
        inv_ro: list[ParamSpec] = []
        opt_struct_ro: list[ParamSpec] = []
        for p in ro_candidates:
            is_opt_primary = bool(
                primary_inv_fn
                and primary_struct_sym is not None
                and p.type.startswith("Option ")
                and p.type[len("Option ") :].strip().split(".")[-1] == primary_struct_sym.local_name
            )
            if is_opt_primary:
                opt_struct_ro.append(p)
                inv_ro.append(p)
            elif re.search(rf"\b{re.escape(p.name)}\b", all_sa_text):
                inv_ro.append(p)
        inv_ro_binders = "".join(f" ({p.name} : {p.type})" for p in inv_ro)
        inv_ro_args = "".join(f" {p.name}" for p in inv_ro)

        # 1. Emit `<driver>_stateAssert` (if any state carries leading `Assert:`)
        sa_fn = f"{driver_base}_stateAssert"
        sa_states: list[str] = []
        sa_state_props: dict[str, str] = {}
        if has_state_asserts:
            sa_ro = [p for p in inv_ro if re.search(rf"\b{re.escape(p.name)}\b", all_sa_text)]
            sa_ro_binders = "".join(f" ({p.name} : {p.type})" for p in sa_ro)
            sa_ro_args = "".join(f" {p.name}" for p in sa_ro)
            lines.append(f"/-- Per-state preconditions compiled from leading `Assert:` steps in `{driver_base}`. -/")
            lines.append(f"def {sa_fn}{sa_ro_binders} : {state_type} → {env_type} → Prop")
            non_trivial_states = 0
            for ctor, _, _, c_idx in all_states:
                ais = case_assert_infos.get(c_idx, [])
                if ais:
                    non_trivial_states += 1
                    sa_states.append(ctor)
                    prop_s = " ∧ ".join(f"({ai.prop})" if "→" in ai.prop or "∨" in ai.prop else ai.prop for ai in ais)
                    sa_state_props[ctor] = prop_s
                    env_pat = "env" if re.search(r"\benv\b", prop_s) else "_"
                    lines.append(f"  | .{ctor}, {env_pat} => {prop_s}")
            if non_trivial_states < len(all_states):
                lines.append("  | _, _ => True")
            lines.append("")
        else:
            sa_ro = []
            sa_ro_args = ""

        # 2. Emit `<driver>_inv` (`StepInv`: read-only struct inputs + per-state `stateAssert`;
        #    mutating parser `env.<primary>` is NOT constrained by post-parse `<Struct>.Invariant` mid-parse)
        inv_fn = f"{driver_base}_inv"
        inv_conjuncts: list[tuple[str, str, Any]] = []  # (prop, kind, meta)
        for op in opt_struct_ro:
            inv_conjuncts.append((f"Option.elim {op.name} True {primary_inv_fn}", "opt_struct", op.name))
        if has_state_asserts:
            inv_conjuncts.append((f"{sa_fn}{sa_ro_args} state env", "state_assert", None))
        inv_body = " ∧ ".join(c[0] for c in inv_conjuncts) if inv_conjuncts else "True"
        inv_st_b = f"(state : {state_type})" if re.search(r"\bstate\b", inv_body) else f"(_state : {state_type})"
        inv_env_b = f"(env : {env_type})" if re.search(r"\benv\b", inv_body) else f"(_env : {env_type})"
        lines.append(f"/-- Step invariant maintained across every transition of `{driver_base}`. -/")
        lines.append(f"def {inv_fn}{inv_ro_binders} {inv_st_b} {inv_env_b} : Prop :=")
        lines.append(f"  {inv_body}")
        lines.append("")

        # 3. Emit `<driver>_initPre` (`InitPre`: `<driver>_inv` + initial struct input invariants + leading `Assert:` + init eqs)
        param_names = {p.name for p in params if not p.implicit and not p.instance}
        init_struct_invs: list[str] = []
        if primary_inv_fn and primary_struct_sym is not None:
            ro_inv_names = {op.name for op in opt_struct_ro}
            for p in params:
                if p.implicit or p.instance or p.name in ro_inv_names:
                    continue
                if p.type.startswith("Option ") and p.type[len("Option ") :].strip().split(".")[-1] == primary_struct_sym.local_name:
                    init_struct_invs.append(f"Option.elim {p.name} True {primary_inv_fn}")
                elif p.type.split(".")[-1] == primary_struct_sym.local_name:
                    init_struct_invs.append(f"{primary_inv_fn} {p.name}")
        init_eq_props: list[str] = [f"state = {init_state_expr}"]
        for fld, fty, def_e in env_fields:
            if fld in opt_init_params:
                init_eq_props.append(f"env.{fld} = {fld}.getD ({{}} : {fty})")
            elif fld not in param_names and not re.search(rf"\b{re.escape(input_p_name)}\b", def_e):
                init_eq_props.append(f"env.{fld} = {def_e}")
        init_body_parts = [f"{inv_fn}{inv_ro_args} state env"] + init_struct_invs + [ta.prop for ta in top_assert_infos] + init_eq_props
        init_body_text = " ∧ ".join(f"({p})" if "→" in p or "∨" in p else p for p in init_body_parts)
        init_ro: list[ParamSpec] = []
        seen_init_ro: set[str] = set()
        for p in inv_ro + [q for q in params if not q.implicit and not q.instance and q.name != input_p_name and q.name not in ctx_names and q.name != state_var]:
            if p.name in seen_init_ro:
                continue
            if p in inv_ro or re.search(rf"\b{re.escape(p.name)}\b", init_body_text):
                init_ro.append(p)
                seen_init_ro.add(p.name)
        init_ro_binders = "".join(f" ({p.name} : {p.type})" for p in init_ro)
        init_ro_args = "".join(f" {p.name}" for p in init_ro)
        init_fn = f"{driver_base}_initPre"
        lines.append(f"/-- Initial precondition established before `{driver_base}` enters its state-machine loop. -/")
        lines.append(f"def {init_fn}{init_ro_binders} (state : {state_type}) (env : {env_type}) : Prop :=")
        lines.append(f"  {init_body_text}")
        lines.append("")

        # 4. Compile state-indexed `StepM` handlers with SSA `env` and unpacked `stateValid` facts
        step_comp = ImperativeCompiler(
            reg,
            step_ec,
            source,
            effect="state-machine",
            ret_type="Unit",
            error_type=error_type,
            env_field_names=env_field_names,
            env_field_types=env_field_types,
            use_ssa_env=True,
            env_type_name=env_type,
            primary_env_field=primary_env_field,
        )

        # Helper to compute tuple projection of index `idx` inside a right-nested `And` of length `total`
        def and_proj(root: str, idx: int, total: int) -> str:
            if total == 1:
                return root
            if idx == total - 1:
                return root + (".2" * idx)
            return root + (".2" * idx) + ".1"

        case_fn_name: dict[int, str] = {}
        case_used_ro: dict[int, list[ParamSpec]] = {}
        case_rank: dict[int, int] = {}
        ctor_step_fn: dict[str, str] = {}
        ctor_used_ro: dict[str, list[ParamSpec]] = {}

        for ctor, _, rval, c_idx in all_states:
            if c_idx in case_fn_name and case_rank[c_idx] == rval:
                base_fn = case_fn_name[c_idx]
                used_ro = case_used_ro[c_idx]
                step_fn = f"{driver_base}_step_{ctor}"
                ctor_step_fn[ctor] = step_fn
                ctor_used_ro[ctor] = used_ro
                ro_binders = "".join(f" ({p.name} : {p.type})" for p in used_ro)
                ro_args = "".join(f" {p.name}" for p in used_ro)
                step_call = f"({step_fn}{ro_args})" if used_ro else step_fn
                lines.append(
                    f"def {step_fn}{ro_binders} (env : {env_type}) (stateValid : {inv_fn}{inv_ro_args} .{ctor} env) : {step_monad} :="
                )
                lines.append(f"  {base_fn}{ro_args} env stateValid")
                lines.append("")
                lines.append(
                    f"theorem {step_fn}_progress{ro_binders} : Bikeshed2Lean.StateStepProgressInv {state_type}.rank ({inv_fn}{inv_ro_args}) .{ctor} {step_call} := by"
                )
                lines.append(
                    f"  exact Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost {state_type}.rank ({inv_fn}{inv_ro_args}) .{ctor} {step_call} (fun env stateValid => {base_fn}_advances{ro_args} env stateValid)"
                )
                lines.append("")
                continue

            step_fn = f"{driver_base}_step_{ctor}"
            ctor_env = dict(step_env)
            ctor_env["_cur_env"] = "env"
            unpack_lines: list[str] = []
            ais = case_assert_infos.get(c_idx, [])
            n_conj = len(inv_conjuncts)
            for idx_c, (_, ckind, cmeta) in enumerate(inv_conjuncts):
                proj = and_proj("stateValid", idx_c, n_conj)
                if ckind == "primary_struct":
                    unpack_lines.append(f"have structValid : {primary_inv_fn} env.{primary_env_field} := {proj}")
                    if primary_inv_fn:
                        ctor_env["_h_struct_inv"] = primary_inv_fn
                elif ckind == "opt_struct":
                    unpack_lines.append(f"have {cmeta}Valid : Option.elim {cmeta} True {primary_inv_fn} := {proj}")
                    prev_ro = ctor_env.get("_opt_struct_ro", "")
                    ctor_env["_opt_struct_ro"] = f"{prev_ro},{cmeta}" if prev_ro else str(cmeta)
                    if primary_inv_fn:
                        ctor_env["_h_struct_inv"] = primary_inv_fn
                elif ckind == "state_assert" and ais:
                    n_a = len(ais)
                    used_sa_names: set[str] = set()
                    for idx_a, ai in enumerate(ais):
                        a_proj = and_proj(proj, idx_a, n_a)
                        if ai.kind == "refined" and ai.meta.get("expr"):
                            leaf = str(ai.meta["expr"]).split(".")[-1]
                            base_sa = f"{sanitize_ident(leaf)}Valid"
                        elif ai.kind == "struct_sum_pred" and ai.meta.get("pred_sym") is not None:
                            pred_leaf = str(ai.meta["pred_sym"].local_name).split(".")[-1]
                            base_sa = f"{sanitize_ident(pred_leaf)}Valid"
                        elif ai.kind == "sum_variant" and ai.meta.get("expr"):
                            leaf = str(ai.meta["expr"]).split(".")[-1]
                            base_sa = f"{sanitize_ident(leaf)}VariantValid"
                        else:
                            base_sa = "stateFact"
                        h_sa = base_sa
                        if h_sa in used_sa_names:
                            suffix = 2
                            while f"{base_sa}{suffix}" in used_sa_names:
                                suffix += 1
                            h_sa = f"{base_sa}{suffix}"
                        used_sa_names.add(h_sa)
                        unpack_lines.append(f"have {h_sa} : {ai.prop} := {a_proj}")
                        if ai.kind == "refined":
                            rsym_a: Symbol = ai.meta["ref_sym"]
                            expr_a: str = ai.meta["expr"]
                            ctor_env[f"_refined_hyp_{expr_a}"] = h_sa
                            ctor_env[f"_refined_ty_{expr_a}"] = rsym_a.refined_type or ""
                        elif ai.kind == "sum_variant":
                            expr_a = ai.meta["expr"]
                            sum_a: Symbol = ai.meta["sum_sym"]
                            ctor_a: str = ai.meta["ctor"]
                            pos_a: bool = bool(ai.meta["positive"])
                            if pos_a:
                                ctor_env[f"_sum_variant_{expr_a}"] = ctor_a
                            elif sum_a.ctors and len(sum_a.ctors) == 2:
                                other_a = next((c.ctor for c in sum_a.ctors if c.ctor != ctor_a), "")
                                if other_a:
                                    ctor_env[f"_sum_variant_{expr_a}"] = other_a
                        elif ai.kind == "struct_sum_pred":
                            expr_a = ai.meta["expr"]
                            psym_a: Symbol = ai.meta["pred_sym"]
                            pos_a = bool(ai.meta["positive"])
                            pfn_a = step_ec._fn_name_for(psym_a)
                            want_a = "true" if pos_a else "false"
                            ctor_env[f"_sum_pred_hyp_{expr_a}"] = h_sa
                            ctor_env[f"_sum_pred_fn_{expr_a}"] = f"{pfn_a}={want_a}"
                            prev_kp = ctor_env.get("_known_sum_preds", "")
                            ctor_env["_known_sum_preds"] = f"{prev_kp} {pfn_a}".strip()
                            # If primary struct has a 2-variant sum field, record which variant is active!
                            if primary_struct_sym is not None:
                                for fspec in primary_struct_sym.fields or []:
                                    fs_sum = reg.find_sum_type(fspec.type)
                                    if fs_sum is not None and fs_sum.ctors and len(fs_sum.ctors) == 2:
                                        list_c = next((c for c in fs_sum.ctors if c.is_list), None)
                                        other_c = next((c for c in fs_sum.ctors if not c.is_list), None)
                                        if list_c is not None and other_c is not None:
                                            ctor_env[f"_sum_variant_{expr_a}.{fspec.name}"] = other_c.ctor if pos_a else list_c.ctor

            body_lines = step_comp.compile_body(case_exec_bodies[c_idx], ctor_env, dict(step_types))
            body_text = "\n".join(body_lines)
            # Emit named `have` when explicitly referenced by `body_text`, or anonymous `have :` when used only by tactics.
            uses_tactic_proof = any(tok in body_text for tok in ("False.elim", "simp_all", "by ", ":= by"))
            emitted_unpack: list[str] = []
            for ul in unpack_lines:
                m_hn = re.match(r"^have\s+([A-Za-z0-9_']+)\s*:(.*)$", ul)
                if m_hn:
                    hn = m_hn.group(1)
                    if re.search(rf"\b{re.escape(hn)}\b", body_text):
                        emitted_unpack.append(ul)
                    elif uses_tactic_proof:
                        emitted_unpack.append(f"have :{m_hn.group(2)}")
                elif uses_tactic_proof:
                    emitted_unpack.append(ul)

            full_body = emitted_unpack + body_lines
            full_text = "\n".join(full_body)
            uses_c = bool(re.search(r"\bc\b", full_text))
            uses_rem = bool(re.search(r"\bremainingChars\b", full_text))
            uses_ms = bool(re.search(r"\bmachineState\b", full_text))
            uses_hinv = bool(re.search(r"\bstateValid\b", full_text))
            uses_env = bool(re.search(r"\benv\b", full_text)) or uses_hinv

            # Always include `inv_ro` so `stateValid`'s type is well-scoped, plus any other `ro_candidates` used in `full_body`
            inv_ro_names = {p.name for p in inv_ro}
            used_ro = [
                p
                for p in ro_candidates
                if p.name in inv_ro_names or bool(re.search(rf"\b{re.escape(p.name)}\b", full_text))
            ]
            case_fn_name[c_idx] = step_fn
            case_used_ro[c_idx] = used_ro
            case_rank[c_idx] = rval
            ctor_step_fn[ctor] = step_fn
            ctor_used_ro[ctor] = used_ro

            ro_binders = "".join(f" ({p.name} : {p.type})" for p in used_ro)
            ro_args = "".join(f" {p.name}" for p in used_ro)
            step_call = f"({step_fn}{ro_args})" if used_ro else step_fn
            env_b = f"(env : {env_type})" if uses_env else f"(_env : {env_type})"
            inv_env_nm = "env" if uses_env else "_env"
            hinv_b = f"(stateValid : {inv_fn}{inv_ro_args} .{ctor} {inv_env_nm})" if uses_hinv else f"(_stateValid : {inv_fn}{inv_ro_args} .{ctor} {inv_env_nm})"

            lines.append(f"def {step_fn}{ro_binders} {env_b} {hinv_b} : {step_monad} := do")
            if uses_c:
                lines.append("  let c ← Bikeshed2Lean.currentChar")
            if uses_rem:
                lines.append("  let remainingChars ← Bikeshed2Lean.remaining")
            if uses_ms:
                lines.append("  let machineState ← Bikeshed2Lean.getMachineState")
            for bl in full_body:
                lines.append("  " + bl)
            lines.append("")

            shared_count = sum(1 for _, _, rv2, ci2 in all_states if ci2 == c_idx and rv2 == rval)
            if shared_count > 1:
                lines.append(
                    f"theorem {step_fn}_advances{ro_binders} (env : {env_type}) (stateValid : {inv_fn}{inv_ro_args} .{ctor} env) : Bikeshed2Lean.AdvancesAtMost {state_type}.rank {rval} ({step_fn}{ro_args} env stateValid) := by"
                )
                lines.append(f"  unfold {step_fn}")
                lines.append("  spec_advances")
                lines.append("")
                lines.append(
                    f"theorem {step_fn}_progress{ro_binders} : Bikeshed2Lean.StateStepProgressInv {state_type}.rank ({inv_fn}{inv_ro_args}) .{ctor} {step_call} := by"
                )
                lines.append(
                    f"  exact Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost {state_type}.rank ({inv_fn}{inv_ro_args}) .{ctor} {step_call} (fun env stateValid => {step_fn}_advances{ro_args} env stateValid)"
                )
                lines.append("")
            else:
                lines.append(
                    f"theorem {step_fn}_progress{ro_binders} : Bikeshed2Lean.StateStepProgressInv {state_type}.rank ({inv_fn}{inv_ro_args}) .{ctor} {step_call} := by"
                )
                lines.append("  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost")
                lines.append("  intro env stateValid")
                lines.append(f"  unfold {step_fn}")
                lines.append("  spec_advances")
                lines.append("")

        # 5. State-indexed dispatch + StepProgressInv
        disp_fn = f"{driver_base}_dispatch"
        all_used_names = {p.name for plist in ctor_used_ro.values() for p in plist} | {p.name for p in inv_ro}
        disp_ro = [p for p in ro_candidates if p.name in all_used_names]
        disp_ro_binders = "".join(f" ({p.name} : {p.type})" for p in disp_ro)
        disp_ro_args = "".join(f" {p.name}" for p in disp_ro)
        disp_expr = f"({disp_fn}{disp_ro_args})" if disp_ro else disp_fn

        lines.append(f"def {disp_fn}{disp_ro_binders} (state : {state_type}) (env : {env_type}) (stateValid : {inv_fn}{inv_ro_args} state env) : {step_monad} :=")
        lines.append("  match state, stateValid with")
        for ctor, _, _, _ in all_states:
            fn_nm = ctor_step_fn[ctor]
            arg_s = "".join(f" {p.name}" for p in ctor_used_ro[ctor])
            lines.append(f"  | .{ctor}, stateValid => {fn_nm}{arg_s} env stateValid")
        lines.append("")

        prog_fn = f"{driver_base}_progress"
        prog_expr = f"({prog_fn}{disp_ro_args})" if disp_ro else prog_fn
        lines.append(f"theorem {prog_fn}{disp_ro_binders} : Bikeshed2Lean.StepProgressInv {state_type}.rank ({inv_fn}{inv_ro_args}) {disp_expr} := by")
        lines.append("  apply Bikeshed2Lean.stepProgressInv_dispatch")
        lines.append("  intro state")
        lines.append("  cases state")
        for ctor, _, _, _ in all_states:
            arg_s = "".join(f" {p.name}" for p in ctor_used_ro[ctor])
            lines.append(f"  · exact {driver_base}_step_{ctor}_progress{arg_s}")
        lines.append("")

        # 6. `Invariants` abbrev (outer: injectable + context params; inner `∀`: per-call params in `disp_ro ∪ init_ro`)
        #    `PostInv` is `fun _ => True` so post-parse `<Struct>.Invariant` proofs remain cleanly decoupled from mid-parse step invariants.
        post_inv_expr = "(fun _ => True)"
        bundle_outer_ro = [p for p in disp_ro if p.name == inj_pname or p.name in ctx_names]
        bundle_outer_names = {p.name for p in bundle_outer_ro}
        bundle_inner_ro: list[ParamSpec] = []
        seen_bi: set[str] = set()
        for p in disp_ro + init_ro:
            if p.name not in bundle_outer_names and p.name not in seen_bi:
                bundle_inner_ro.append(p)
                seen_bi.add(p.name)
        bundle_outer_binders = "".join(f" ({p.name} : {p.type})" for p in bundle_outer_ro)
        bundle_outer_args = "".join(f" {p.name}" for p in bundle_outer_ro)
        bundle_inner_binders = "".join(f" ({p.name} : {p.type})" for p in bundle_inner_ro)
        bundle_inner_args = "".join(f" {p.name}" for p in bundle_inner_ro)
        bundle_name = f"{driver_base}_Invariants"
        lines.append(
            f"/-- Invariant witness family (`Bikeshed2Lean.InvWitness`) for `{driver_base}`, "
            f"supplying the proof that `{inv_fn}` holds across every state transition. -/"
        )
        lines.append(f"abbrev {bundle_name}{bundle_outer_binders} : Type :=")
        if bundle_inner_ro:
            lines.append(f"  ∀{bundle_inner_binders},")
            lines.append(f"    Bikeshed2Lean.InvWitness ({init_fn}{init_ro_args}) ({inv_fn}{inv_ro_args}) {post_inv_expr} {disp_expr}")
        else:
            lines.append(f"  Bikeshed2Lean.InvWitness ({init_fn}{init_ro_args}) ({inv_fn}{inv_ro_args}) {post_inv_expr} {disp_expr}")
        lines.append("")

        # 7. Compile `pre_stmts` and emit `<driver>With` using `Bikeshed2Lean.runStateMachineInv`
        pre_init_env = {p.name: p.name for p in params if not p.implicit and not p.instance}
        for p in params:
            if not p.implicit and not p.instance:
                pre_init_env[f"_ty_{p.name}"] = p.type
        pre_init_env["_pre_errors"] = "initErrors"
        pre_init_env[state_var] = init_state_expr
        pre_lines_raw, final_pre_env = _compile_driver_pre_stmts(
            pre_stmts,
            pre_init_env,
            expr_pre,
            reg,
            state_var=state_var,
            opt_init_params=opt_init_params,
        )
        uses_pre_errs = final_pre_env.get("_pre_errors_dirty") == "1"
        pre_lines: list[str] = ([f"let initErrors : List {error_type} := []"] if uses_pre_errs else []) + pre_lines_raw
        err_init_expr = final_pre_env["_pre_errors"] if uses_pre_errs else "[]"
        final_input_v = final_pre_env.get(input_p_name, input_p_name)
        input_expr = (
            final_input_v
            if (input_p is not None and input_p.type == "List Char")
            else f"{final_input_v}.toList"
        )
        final_state_expr = final_pre_env.get(state_var, init_state_expr)
        if env_type == "Unit" and not env_fields:
            init_env_expr = "()"
            entry_env_expr = "()"
        elif not env_fields:
            init_env_expr = "{ dummy := () }"
            entry_env_expr = "{ dummy := () }"
        else:
            fld_inits = []
            entry_inits = []
            for fld, fty, def_e in env_fields:
                val_e = final_pre_env.get(fld, def_e)
                fld_inits.append(f"{fld} := {val_e}")
                if fld in opt_init_params:
                    entry_inits.append(f"{fld} := {fld}.getD ({{}} : {fty})")
                elif fld in param_names:
                    entry_inits.append(f"{fld} := {fld}")
                else:
                    entry_inits.append(f"{fld} := {def_e}")
            init_env_expr = "{ " + ", ".join(fld_inits) + " }"
            entry_env_expr = "{ " + ", ".join(entry_inits) + " }"

        # Build caller-facing proof preconditions on `<driver>With`
        inv_pre_params: list[ParamSpec] = []
        for idx_ta, ta in enumerate(top_assert_infos):
            pnm = "precondition" if len(top_assert_infos) == 1 else f"precondition{idx_ta + 1}"
            inv_pre_params.append(ParamSpec(name=pnm, type=ta.prop, default="by simp"))
        # Invariant preconditions on any `Option <PrimaryStruct>` / `<PrimaryStruct>` params
        if primary_inv_fn and primary_struct_sym is not None:
            for p in params:
                if p.implicit or p.instance:
                    continue
                if p.type.startswith("Option ") and p.type[len("Option ") :].strip().split(".")[-1] == primary_struct_sym.local_name:
                    inv_pre_params.append(
                        ParamSpec(name=f"{p.name}Valid", type=f"Option.elim {p.name} True {primary_inv_fn}", default="by trivial")
                    )
                elif p.type.split(".")[-1] == primary_struct_sym.local_name:
                    inv_pre_params.append(ParamSpec(name=f"{p.name}Valid", type=f"{primary_inv_fn} {p.name}"))
        # Override-state entry assertion (if `stateAssert` exists and an `Option <State>` override param exists)
        opt_state_p = next(
            (
                p
                for p in params
                if not p.implicit
                and not p.instance
                and p.type.startswith("Option ")
                and p.type[len("Option ") :].strip().split(".")[-1] == state_type
            ),
            None,
        )
        if has_state_asserts and opt_state_p is not None:
            inv_pre_params.append(
                ParamSpec(
                    name="entryStateValid",
                    type=f"Option.elim {opt_state_p.name} True (fun overrideState => {sa_fn}{sa_ro_args} overrideState ({entry_env_expr} : {env_type}))",
                    default="by trivial",
                )
            )

        # Assemble `<driver>With` binders: [inj] [ctx] (invariants : Bundle) [non-ctx params] [inv_pre_params]
        any_uses_inj = bool(inj_pname and inj_pname in all_used_names)
        driver_binders_list: list[str] = []
        if inj_pname and inj_pty:
            driver_binders_list.append(f"({inj_pname} : {inj_pty})" if any_uses_inj else f"(_ : {inj_pty})")
        ctx_ps = [p for p in params if p.name in ctx_names]
        non_ctx_ps = [p for p in params if p.name not in ctx_names]
        for cp in ctx_ps:
            driver_binders_list.append(cp.to_lean_binder())
        driver_binders_list.append(f"(invariants : {bundle_name}{bundle_outer_args})")
        for p in non_ctx_ps:
            driver_binders_list.append(p.to_lean_binder())
        for pp in inv_pre_params:
            driver_binders_list.append(pp.to_lean_binder())
        driver_binders_str = " ".join(driver_binders_list)

        # Build `h_init` proof discharging `<driver>_initPre ... final_state init_env` (`S.is<Ctor>` are `@[simp]`)
        # Use a tiered `first | ...` so unused refinement/invariant defs never trigger `linter.unusedSimpArgs`.
        h_init_base_defs: list[str] = [init_fn, inv_fn]
        sa_simp_defs: list[str] = []
        if has_state_asserts:
            h_init_base_defs.append(sa_fn)
            sa_simp_defs.append(sa_fn)
        h_init_sa_extra_defs: list[str] = []
        # Include any refinement predicate referenced in `stateAssert` (outer defs only: `""` closes via `List.all_nil`)
        for rsym in reg.refined_types.values():
            rfn = reg.ref_for_lean(rsym)
            if rfn in all_sa_text:
                r_outer, _ = _refinement_simp_items(reg, [rfn])
                for rf in r_outer:
                    if rf not in h_init_base_defs and rf not in h_init_sa_extra_defs:
                        h_init_sa_extra_defs.append(rf)
                    if rf not in sa_simp_defs:
                        sa_simp_defs.append(rf)
        inv_struct_deps: list[str] = reg.collect_transitive_pred_deps([primary_inv_fn]) if primary_inv_fn else []
        inv_direct_preds: list[str] = [
            idp
            for idp in inv_struct_deps
            if idp != primary_inv_fn
            and (dsym := reg.by_local_name.get(idp) or reg.by_lean_name.get(idp)) is not None
            and dsym.kind in ("predicate", "alias")
        ]
        h_init_inv_extra_defs: list[str] = [
            idp
            for idp in inv_struct_deps
            if idp not in h_init_base_defs and idp not in h_init_sa_extra_defs
        ]

        init_close_arms: list[str] = [f"(simp_all +zetaDelta [{', '.join(h_init_base_defs)}]; done)"]
        if h_init_sa_extra_defs:
            sa_full_defs = h_init_base_defs + h_init_sa_extra_defs
            init_close_arms.append(f"(simp_all +zetaDelta [{', '.join(sa_full_defs)}]; done)")
        if h_init_inv_extra_defs:
            full_defs = h_init_base_defs + h_init_sa_extra_defs + h_init_inv_extra_defs
            init_close_arms.append(f"(simp_all +zetaDelta [{', '.join(full_defs)}]; done)")
        init_close_arms.append("decide")
        init_close = f"(first | {' | '.join(init_close_arms)})"

        other_cases_vars = [oip for oip in opt_init_params if opt_state_p is None or oip != opt_state_p.name]
        other_cases_prefix = (" <;> ".join(f"cases {cv}" for cv in other_cases_vars) + " <;> ") if other_cases_vars else ""
        if opt_state_p is not None:
            h_init_proof = (
                f"by cases {opt_state_p.name} with "
                f"| none => {other_cases_prefix}{init_close} "
                f"| some overrideState => cases overrideState <;> {other_cases_prefix}{init_close}"
            )
        elif other_cases_vars:
            h_init_proof = f"by {other_cases_prefix}{init_close}"
        else:
            h_init_proof = f"by {init_close}"

        w_app = f"(invariants{bundle_inner_args})" if bundle_inner_ro else "invariants"
        if inj_pname and inj_target_sym is not None:
            lines.append(
                f"/-- State-indexed invariant-carrying driver compiled from `{source}`:L{line} (`#{sym.id}`).\n"
                f"Parameterizes `{reg.ref_for_lean(inj_target_sym)}` via `{inj_pname}` and takes `{bundle_name}` in `invariants`. -/"
            )
        else:
            lines.append(
                f"/-- State-indexed invariant-carrying driver compiled from `{source}`:L{line} (`#{sym.id}`), taking `{bundle_name}` in `invariants`. -/"
            )
        lines.append(f"def {driver_base} {driver_binders_str} : Bikeshed2Lean.StateMachineResult {error_type} {env_type} :=")
        for pl in pre_lines:
            lines.append("  " + pl)
        lines.append(
            f"  Bikeshed2Lean.runStateMachineInv {state_type}.rank {prog_expr} {w_app}"
        )
        lines.append(
            f"    {{ state := {final_state_expr}, env := {init_env_expr}, input := {input_expr}, pointer := 0, errors := {err_init_expr} }}"
        )
        lines.append(f"    ({h_init_proof})")
        lines.append("")

        # Compute default injectable target expression (prefer `@fn` when no implicits/instances/context) for in-spec callers!
        default_inj_expr: str | None = None
        if inj_target_sym is not None:
            default_target = reg.ref_for_lean(inj_target_sym)
            t_ctx = [cp.name for cp in inj_target_sym.context_params]
            t_ctx_set = set(t_ctx)
            t_non_ctx = [p.name for p in inj_target_sym.params if not p.implicit and not p.instance and not is_proof_param(p) and p.name not in t_ctx_set]
            has_def_p = any(p.default is not None for p in inj_target_sym.params)
            has_impl_or_inst = any(p.implicit or p.instance for p in inj_target_sym.params)
            has_proof_p = any(is_proof_param(p) for p in inj_target_sym.params)
            inj_arity = (inj_pty or "").count("→")
            if t_ctx and inj_arity >= len(t_ctx) + len(t_non_ctx):
                all_p = t_ctx + t_non_ctx
                if has_def_p and not has_impl_or_inst and not has_proof_p and inj_arity == len(all_p):
                    default_inj_expr = f"@{default_target}"
                else:
                    default_inj_expr = f"(fun {' '.join(all_p)} => {default_target} {' '.join(all_p)})" if has_def_p else default_target
            elif has_def_p:
                if not t_ctx and not has_impl_or_inst and not has_proof_p and inj_arity == len(t_non_ctx):
                    default_inj_expr = f"@{default_target}"
                else:
                    ctx_s = (" " + " ".join(t_ctx)) if t_ctx else ""
                    default_inj_expr = f"(fun {' '.join(t_non_ctx)} => {default_target}{ctx_s} {' '.join(t_non_ctx)})"
            elif t_ctx:
                default_inj_expr = f"({default_target} {' '.join(t_ctx)})"
            else:
                default_inj_expr = default_target

        # Collect local predicates on `primary_struct_sym` referenced in `stateAssert` (for zero-warning `h_entry` proofs)
        inv_struct_preds: list[str] = []
        if primary_struct_sym is not None:
            for ps in reg.local_symbols.values():
                if ps.kind in ("predicate", "alias") and ps.local_name in all_sa_text and ps.local_name not in inv_struct_preds:
                    inv_struct_preds.append(ps.local_name)

        # Record invariant witness metadata on `sym.unit_meta` for in-spec callers (e.g. setter wrappers)
        sym.unit_meta = dict(sym.unit_meta or {})
        sym.unit_meta["has_inv_witness"] = True
        sym.unit_meta["inv_driver_name"] = driver_base
        sym.unit_meta["inv_bundle_name"] = bundle_name
        sym.unit_meta["inv_bundle_outer_ro"] = bundle_outer_ro
        sym.unit_meta["inv_default_inj_expr"] = default_inj_expr
        sym.unit_meta["inv_inj_pname"] = inj_pname
        sym.unit_meta["inv_struct_name"] = primary_struct_sym.local_name if primary_struct_sym is not None else None
        sym.unit_meta["inv_struct_fn"] = primary_inv_fn
        sym.unit_meta["inv_direct_preds"] = inv_direct_preds
        sym.unit_meta["inv_struct_deps"] = inv_struct_deps
        sym.unit_meta["inv_struct_preds"] = inv_struct_preds
        sym.unit_meta["inv_pre_params"] = inv_pre_params
        sym.unit_meta["inv_sa_fn"] = sa_fn if has_state_asserts else ""
        sym.unit_meta["inv_sa_states"] = sa_states
        sym.unit_meta["inv_sa_state_props"] = sa_state_props
        sym.unit_meta["inv_opt_state_param"] = opt_state_p.name if opt_state_p is not None else ""
        sym.unit_meta["inv_sa_simp_defs"] = sa_simp_defs
        return lines

    step_comp = ImperativeCompiler(
        reg,
        step_ec,
        source,
        effect="state-machine",
        ret_type="Unit",
        error_type=error_type,
        env_field_names=env_field_names,
        env_field_types=env_field_types,
    )
    # Deduplicate shared `<dd>` bodies (same `case_idx`)
    case_fn_name = {}
    case_used_ro = {}
    case_rank = {}
    ctor_step_fn = {}
    ctor_used_ro = {}

    for ctor, _, rval, c_idx in all_states:
        if c_idx in case_fn_name and case_rank[c_idx] == rval:
            ctor_step_fn[ctor] = case_fn_name[c_idx]
            ctor_used_ro[ctor] = case_used_ro[c_idx]
            used_ro = case_used_ro[c_idx]
            ro_binders = "".join(f" ({p.name} : {p.type})" for p in used_ro)
            ro_args = "".join(f" {p.name}" for p in used_ro)
            base_fn = case_fn_name[c_idx]
            step_call = f"({base_fn}{ro_args})" if used_ro else base_fn
            lines.append(f"theorem {driver_base}_step_{ctor}_progress{ro_binders} : Bikeshed2Lean.StateStepProgress {state_type}.rank .{ctor} {step_call} := by")
            lines.append(f"  exact Bikeshed2Lean.stateStepProgress_of_advancesAtMost {state_type}.rank .{ctor} {step_call} ({base_fn}_advances{ro_args})")
            lines.append("")
            continue

        case = cases[c_idx]
        step_fn = f"{driver_base}_step_{ctor}"
        body_lines = step_comp.compile_body(case["body"], dict(step_env), dict(step_types))
        uses_c = any(re.search(r"\bc\b", ln) for ln in body_lines)
        uses_rem = any(re.search(r"\bremainingChars\b", ln) for ln in body_lines)
        uses_ms = any(re.search(r"\bmachineState\b", ln) for ln in body_lines)
        used_ro = [p for p in ro_candidates if any(re.search(rf"\b{re.escape(p.name)}\b", ln) for ln in body_lines)]
        case_fn_name[c_idx] = step_fn
        case_used_ro[c_idx] = used_ro
        case_rank[c_idx] = rval
        ctor_step_fn[ctor] = step_fn
        ctor_used_ro[ctor] = used_ro

        ro_binders = "".join(f" ({p.name} : {p.type})" for p in used_ro)
        ro_args = "".join(f" {p.name}" for p in used_ro)
        step_call = f"({step_fn}{ro_args})" if used_ro else step_fn

        lines.append(f"def {step_fn}{ro_binders} : {step_monad} := do")
        if uses_c:
            lines.append("  let c ← Bikeshed2Lean.currentChar")
        if uses_rem:
            lines.append("  let remainingChars ← Bikeshed2Lean.remaining")
        if uses_ms:
            lines.append("  let machineState ← Bikeshed2Lean.getMachineState")
        for bl in body_lines:
            lines.append("  " + bl)
        lines.append("")
        # Prove `AdvancesAtMost` once per `<dd>` body so shared states reuse it cleanly!
        shared_count = sum(1 for _, _, rv2, ci2 in all_states if ci2 == c_idx and rv2 == rval)
        if shared_count > 1:
            lines.append(f"theorem {step_fn}_advances{ro_binders} : Bikeshed2Lean.AdvancesAtMost {state_type}.rank {rval} {step_call} := by")
            lines.append(f"  unfold {step_fn}")
            lines.append("  spec_advances")
            lines.append("")
            lines.append(f"theorem {step_fn}_progress{ro_binders} : Bikeshed2Lean.StateStepProgress {state_type}.rank .{ctor} {step_call} := by")
            lines.append(f"  exact Bikeshed2Lean.stateStepProgress_of_advancesAtMost {state_type}.rank .{ctor} {step_call} ({step_fn}_advances{ro_args})")
            lines.append("")
        else:
            lines.append(f"theorem {step_fn}_progress{ro_binders} : Bikeshed2Lean.StateStepProgress {state_type}.rank .{ctor} {step_call} := by")
            lines.append("  apply Bikeshed2Lean.stateStepProgress_of_advancesAtMost")
            lines.append(f"  unfold {step_fn}")
            lines.append("  spec_advances")
            lines.append("")

    # Dispatch function + total StepProgress theorem (passing only ro_candidates actually used by any state)
    disp_fn = f"{driver_base}_dispatch"
    all_used_names = {p.name for plist in ctor_used_ro.values() for p in plist}
    disp_ro = [p for p in ro_candidates if p.name in all_used_names]
    disp_ro_binders = "".join(f" ({p.name} : {p.type})" for p in disp_ro)
    disp_ro_args = "".join(f" {p.name}" for p in disp_ro)

    lines.append(f"def {disp_fn}{disp_ro_binders} : {state_type} → {step_monad}")
    for ctor, _, _, _ in all_states:
        fn_nm = ctor_step_fn[ctor]
        arg_s = "".join(f" {p.name}" for p in ctor_used_ro[ctor])
        lines.append(f"  | .{ctor} => {fn_nm}{arg_s}")
    lines.append("")
    disp_expr = f"({disp_fn}{disp_ro_args})" if disp_ro else disp_fn
    lines.append(f"theorem {driver_base}_progress{disp_ro_binders} : Bikeshed2Lean.StepProgress {state_type}.rank (Bikeshed2Lean.getState >>= {disp_expr}) := by")
    lines.append("  apply Bikeshed2Lean.stepProgress_dispatch")
    lines.append("  intro state")
    lines.append("  cases state")
    for ctor, _, _, _ in all_states:
        arg_s = "".join(f" {p.name}" for p in ctor_used_ro[ctor])
        lines.append(f"  · exact {driver_base}_step_{ctor}_progress{arg_s}")
    lines.append("")

    # Top-level driver executing `pre_stmts` and calling `Bikeshed2Lean.runStateMachine`
    binders = " ".join(p.to_lean_binder() for p in params)
    pre_init_env = {p.name: p.name for p in params if not p.implicit and not p.instance}
    for p in params:
        if not p.implicit and not p.instance:
            pre_init_env[f"_ty_{p.name}"] = p.type
    pre_init_env["_pre_errors"] = "initErrors"
    pre_init_env[state_var] = init_state_expr
    pre_lines_raw, final_pre_env = _compile_driver_pre_stmts(
        pre_stmts,
        pre_init_env,
        expr_pre,
        reg,
        state_var=state_var,
        opt_init_params=opt_init_params,
    )
    uses_pre_errs = final_pre_env.get("_pre_errors_dirty") == "1"
    pre_lines = ([f"let initErrors : List {error_type} := []"] if uses_pre_errs else []) + pre_lines_raw
    err_init_expr = final_pre_env["_pre_errors"] if uses_pre_errs else "[]"
    final_input_v = final_pre_env.get(input_p_name, input_p_name)
    input_expr = (
        final_input_v
        if (input_p is not None and input_p.type == "List Char")
        else f"{final_input_v}.toList"
    )
    final_state_expr = final_pre_env.get(state_var, init_state_expr)
    if env_type == "Unit" and not env_fields:
        init_env_expr = "()"
    elif not env_fields:
        init_env_expr = "{ dummy := () }"
    else:
        fld_inits = []
        for fld, _, def_e in env_fields:
            val_e = final_pre_env.get(fld, def_e)
            fld_inits.append(f"{fld} := {val_e}")
        init_env_expr = "{ " + ", ".join(fld_inits) + " }"

    prog_expr = f"({driver_base}_progress{disp_ro_args})" if disp_ro else f"{driver_base}_progress"
    any_uses_inj = bool(inj_pname and inj_pname in all_used_names)

    def emit_driver_body() -> list[str]:
        b: list[str] = []
        for pl in pre_lines:
            b.append("  " + pl)
        b.append(f"  Bikeshed2Lean.runStateMachine {state_type}.rank (Bikeshed2Lean.getState >>= {disp_expr}) {prog_expr}")
        b.append(f"    {{ state := {final_state_expr}, env := {init_env_expr}, input := {input_expr}, pointer := 0, errors := {err_init_expr} }}")
        return b

    if inj_wrapper and inj_pname and inj_pty and inj_target_sym is not None:
        wrap_inj_b = f"({inj_pname} : {inj_pty})" if any_uses_inj else f"(_ : {inj_pty})"
        wrap_binders = f"{wrap_inj_b} {binders}".strip()
        lines.append(
            f"/-- Parameterized wrapper compiled from `{source}`:L{line} (`#{sym.id}`).\n"
            f"Parameterizes `{reg.ref_for_lean(inj_target_sym)}` via `{inj_pname}` so callers and proofs can substitute an alternative implementation. -/"
        )
        lines.append(f"def {inj_wrapper} {wrap_binders} : Bikeshed2Lean.StateMachineResult {error_type} {env_type} :=")
        lines.extend(emit_driver_body())
        lines.append("")
        default_target = reg.ref_for_lean(inj_target_sym)
        if any(p.default is not None for p in inj_target_sym.params):
            t_exps = [p.name for p in inj_target_sym.params if not p.implicit and not p.instance]
            default_target_arg = f"(fun {' '.join(t_exps)} => {default_target} {' '.join(t_exps)})"
        else:
            default_target_arg = default_target
        fwd_args = " ".join(p.name for p in params if not p.implicit and not p.instance)
        lines.append(f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`), using the default `{default_target}` implementation. -/")
        lines.append(f"def {sym.local_name} {binders} : Bikeshed2Lean.StateMachineResult {error_type} {env_type} :=")
        lines.append(f"  {inj_wrapper} {default_target_arg}" + (f" {fwd_args}" if fwd_args else ""))
        lines.append("")
    else:
        lines.append(f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/")
        lines.append(f"def {sym.local_name} {binders} : Bikeshed2Lean.StateMachineResult {error_type} {env_type} :=")
        lines.extend(emit_driver_body())
        lines.append("")
    return lines


_WORD_TO_INT: dict[str, int] = {
    "one": 1,
    "two": 2,
    "three": 3,
    "four": 4,
    "five": 5,
    "six": 6,
    "seven": 7,
    "eight": 8,
}


def _scope_toks_to_dfn(toks: list[Tok], dfn_id: str) -> list[Tok]:
    """When a paragraph defines multiple `<dfn>`s, narrow `toks` to the sentence containing `dfn_id`."""
    if sum(1 for t in toks if t.kind == "dfn") <= 1:
        return toks
    sentences: list[list[Tok]] = []
    cur: list[Tok] = []
    for t in toks:
        if t.kind == "text":
            parts = re.split(r"(?<!\be\.g)(?<!\bi\.e)\.(?=\s|$)", t.val)
            for idx_p, part in enumerate(parts):
                if idx_p > 0:
                    if cur:
                        sentences.append(cur)
                    cur = []
                if part.strip():
                    cur.append(Tok("text", part))
        else:
            cur.append(t)
    if cur:
        sentences.append(cur)
    for s in sentences:
        if any(t.kind == "dfn" and t.meta.get("id") == dfn_id for t in s):
            return s
    return toks


def compile_declarative_definition(
    p_el: Element,
    dfn_el: Element,
    sym: Symbol,
    tail: list[Element],
    reg: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Compile a declarative `<p>` (or `<p>+<ul>`) predicate or single-sentence algorithm into Lean 4."""
    line = el_line(dfn_el) or el_line(p_el)
    toks = _scope_toks_to_dfn(tokenize_inline(p_el, ignored_classes), sym.id)
    full_txt = " ".join(t.val.lower() for t in toks if t.kind in ("text", "ref"))
    text_only = " ".join(t.val.lower() for t in toks if t.kind == "text")

    explicit_params_str = el_attr(dfn_el, "data-lean-params") or el_attr(p_el, "data-lean-params")
    explicit_ret = el_attr(dfn_el, "data-lean-ret") or el_attr(p_el, "data-lean-ret")
    elem_fn = el_attr(dfn_el, "data-lean-elem-fn") or el_attr(p_el, "data-lean-elem-fn")
    list_helper = el_attr(dfn_el, "data-lean-list-helper") or el_attr(p_el, "data-lean-list-helper")

    # 1. `<p>... if all/any of the following are true:</p> <ul>...</ul>`
    uls = [el for el in tail if el.tag == "ul"]
    if uls and ("all of the following" in text_only or "any of the following" in text_only):
        is_all = "all of the following" in text_only
        params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
        p_var = next((p.name for p in params if not p.implicit and not p.instance), "input")
        env = {p.name: p.name for p in params if not p.implicit and not p.instance}
        for p in params:
            if not p.implicit and not p.instance:
                env[f"_ty_{p.name}"] = p.type
        env["its"] = p_var
        env["_default_seq"] = p_var
        env["_ord_seq"] = p_var
        ec = ExprCompiler(reg, source)
        clauses: list[str] = []
        for li in direct_children(uls[0], "li", ignored_classes):
            li_p = direct_children(li, "p", ignored_classes)
            li_toks = tokenize_inline(li_p[0] if li_p else li, ignored_classes)
            # Replace leading `its` with `<var>p_var</var>'s`
            li_toks = _substitute_its(li_toks, p_var)
            clauses.append(ec.compile_cond_toks(li_toks, env, el_line(li) or line))
        op = " && " if is_all else " || "
        sym.params = params
        sym.return_type = "Bool"
        sym.type = " → ".join(p.type for p in params if p.type) + " → Bool"
        binders = " ".join(p.to_lean_binder() for p in params)
        out = [
            f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
            f"def {sym.local_name} {binders} : Bool :=",
            f"  {op.join(f'({c})' for c in clauses)}",
        ]
        if list_helper and len(params) == 1 and params[0].type == "String":
            sym.list_helper = bs_lean.qualifyLeanName(list_helper, reg.namespace)
            out.append("")
            out.append(f"def {list_helper} (chars : List Char) : Bool :=")
            out.append(f"  {sym.local_name} (String.ofList chars)")
        return out

    # 1b. Fixed-length code-point predicate: `A <dfn> is <N> code points, of which <cond>`
    m_fixed_cp = re.search(r"\bis\s+(one|two|three|four|five|six|seven|eight|\d+)\s+code\s+points,?\s+of\s+which\b", text_only)
    if m_fixed_cp:
        raw_n = m_fixed_cp.group(1)
        n_val = _WORD_TO_INT.get(raw_n, int(raw_n) if raw_n.isdigit() else 0)
        after_ow = ExprCompiler._toks_after_re(toks, r"\bof\s+which\b")
        params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
        pv = params[-1].name
        env = {pv: pv, f"_ty_{pv}": params[-1].type, "_default_seq": pv, "_ord_seq": pv}
        ec = ExprCompiler(reg, source)
        cond_e = ec.compile_cond_toks(after_ow, env, line)
        sym.params = params
        sym.return_type = "Bool"
        sym.type = f"{params[-1].type} → Bool"
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
            f"def {sym.local_name} ({pv} : {params[-1].type}) : Bool :=",
            f"  ({pv}.toList.length == {n_val}) && ({cond_e})",
        ]

    # 1c. Subtype predicate: `A <dfn> is a[n] <pred-ref>[,] of which <cond>`
    if re.search(r"\bof\s+which\b", text_only):
        before_ow = ExprCompiler._toks_before_re(toks, r"\bof\s+which\b")
        after_ow = ExprCompiler._toks_after_re(toks, r"\bof\s+which\b")
        dfn_i = next((i for i, t in enumerate(before_ow) if t.kind == "dfn"), -1)
        base_sym: Symbol | None = None
        for t in before_ow[dfn_i + 1 :]:
            if t.kind == "ref":
                cand = reg.resolve_tok(t, line, required=False)
                if cand is not None and cand.kind in ("predicate", "set", "alias"):
                    base_sym = cand
                    break
        if base_sym is not None and after_ow:
            params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
            pv = params[-1].name
            env = {pv: pv, f"_ty_{pv}": params[-1].type, "_default_seq": pv, "_ord_seq": pv}
            ec = ExprCompiler(reg, source)
            cond_e = ec.compile_cond_toks(after_ow, env, line)
            sym.params = params
            sym.return_type = "Bool"
            sym.type = f"{params[-1].type} → Bool"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                f"def {sym.local_name} ({pv} : {params[-1].type}) : Bool :=",
                f"  ({reg.ref_for_lean(base_sym)} {pv}) && ({cond_e})",
            ]

    # 2. Universal string predicate: `whose code points are all <set-expr>`
    if "whose" in text_only and "are all" in text_only:
        after_all = ExprCompiler._toks_after_re(toks, r"\bare\s+all\b")
        if explicit_params_str:
            params = parse_lean_params(explicit_params_str)
        else:
            subj_ty = _infer_declarative_subject_type(toks, sym.id, reg, line) or "String"
            params = [ParamSpec(name="input", type=subj_ty)]
        exp_ps = explicit_params(params)
        pv = exp_ps[-1].name
        pv_ty = exp_ps[-1].type
        use_sl = pv_ty != "String"
        pred_body = compile_set_expr(after_all, "char", False, reg, line, source, is_char_like=use_sl)
        seq_e = f"(StringLike.toChars {pv})" if use_sl else f"{pv}.toList"
        sym.params = params
        sym.return_type = "Bool"
        sym.type = format_fn_type(params, "Bool")
        binders = format_params_sig(params)
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
            f"def {sym.local_name} {binders} : Bool :=",
            f"  {seq_e}.all (fun char => {pred_body})",
        ]

    # 3. Elementwise byte range shift: `increase/subtract each byte it contains, in the range 0xLO to 0xHI, inclusive, by 0xDELTA`
    if ("increase each" in text_only or "subtract each" in text_only) and "in the range" in text_only and "by" in text_only:
        bs = [int(t.meta["int"]) for t in toks if t.kind == "byte"]
        if len(bs) == 3:
            lo, hi, delta = bs
            op = "+" if "increase" in text_only else "-"
            if explicit_params_str:
                params = parse_lean_params(explicit_params_str)
            else:
                subj_ty = _infer_declarative_subject_type(toks, sym.id, reg, line) or "List UInt8"
                params = [ParamSpec(name="input", type=subj_ty)]
            pv = params[-1].name
            ret_ty = explicit_ret or sym.return_type or params[-1].type
            sym.params = params
            sym.return_type = ret_ty
            sym.type = f"{params[-1].type} → {ret_ty}"
            shift_out: list[str] = []
            pv_is_sl_seq = seq_like_elem_type(params[-1].type, reg) is not None
            if elem_fn:
                sym.elem_fn = bs_lean.qualifyLeanName(elem_fn, reg.namespace)
                shift_out.append(f"/-- Element-level helper for `{sym.local_name}`, compiled from `{source}`:L{line} (`#{sym.id}`). -/")
                shift_out.append(f"def {elem_fn} (byte : UInt8) : UInt8 :=")
                shift_out.append(f"  if 0x{lo:02X} ≤ byte && byte ≤ 0x{hi:02X} then byte {op} 0x{delta:02X} else byte")
                shift_out.append("")
                body_e = f"Bikeshed2Lean.SeqLike.map {elem_fn} {pv}" if pv_is_sl_seq else f"{pv}.map {elem_fn}"
            else:
                fn_lam = f"(fun byte => if 0x{lo:02X} ≤ byte && byte ≤ 0x{hi:02X} then byte {op} 0x{delta:02X} else byte)"
                body_e = f"Bikeshed2Lean.SeqLike.map {fn_lam} {pv}" if pv_is_sl_seq else f"{pv}.map {fn_lam}"
            shift_out.append(f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/")
            shift_out.append(f"def {sym.local_name} ({pv} : {params[-1].type}) : {ret_ty} :=")
            shift_out.append(f"  {body_e}")
            return shift_out

    # 4. Range-to-range char map: `replace all <pred1> in the string with their corresponding code point in <pred2>`
    if "replace all" in text_only and "with their corresponding" in text_only:
        after_rep = ExprCompiler._toks_after_re(toks, r"\breplace\s+all\b")
        pred_syms: list[Symbol] = []
        for t in after_rep:
            if t.kind == "ref":
                rs = reg.resolve_tok(t, line, required=False)
                if rs is not None and rs.kind == "set":
                    pred_syms.append(rs)
        if len(pred_syms) == 2 and pred_syms[0].unit_meta and pred_syms[1].unit_meta:
            r1 = pred_syms[0].unit_meta.get("range")
            r2 = pred_syms[1].unit_meta.get("range")
            if r1 and r2 and (r1[1] - r1[0]) == (r2[1] - r2[0]):
                diff = r2[0] - r1[0]
                p1_fn = reg.ref_for_lean(pred_syms[0])
                params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
                exp_ps = explicit_params(params)
                pv = exp_ps[-1].name
                pv_ty = exp_ps[-1].type
                ret_ty = explicit_ret or pv_ty
                use_sl = pv_ty != "String"
                if use_sl:
                    shift_e = f"CharLike.ofNat (CharLike.toNat char + {diff})" if diff >= 0 else f"CharLike.ofNat (CharLike.toNat char - {-diff})"
                else:
                    shift_e = f"Char.ofNat (char.toNat + {diff})" if diff >= 0 else f"Char.ofNat (char.toNat - {-diff})"
                sym.params = params
                sym.return_type = ret_ty
                sym.type = format_fn_type(params, ret_ty)
                binders = format_params_sig(params)
                out = []
                if elem_fn:
                    sym.elem_fn = bs_lean.qualifyLeanName(elem_fn, reg.namespace)
                    out.append(f"/-- Element-level helper for `{sym.local_name}`, compiled from `{source}`:L{line} (`#{sym.id}`). -/")
                    if use_sl:
                        out.append(f"def {elem_fn} {{CharType : Type}} [CharLike CharType] (char : CharType) : CharType :=")
                    else:
                        out.append(f"def {elem_fn} (char : Char) : Char :=")
                    out.append(f"  if {p1_fn} char then {shift_e} else char")
                    out.append("")
                    map_fn = elem_fn
                else:
                    map_fn = f"(fun char => if {p1_fn} char then {shift_e} else char)"
                out.append(f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/")
                out.append(f"def {sym.local_name} {binders} : {ret_ty} :=")
                if use_sl:
                    out.append(f"  StringLike.ofChars ((StringLike.toChars {pv}).map {map_fn})")
                else:
                    out.append(f"  String.ofList ({pv}.toList.map {map_fn})")
                return out

    # 5. Pair + single char replacement (`replace every U+A U+B ... with a single U+C, and then replace every remaining U+D with a U+C`)
    if "replace every" in text_only and "and then replace every remaining" in text_only:
        cps = [int(t.meta["int"]) for t in toks if t.kind == "cp"]
        if len(cps) == 5:
            c1, c2, rep1, rem_c, rep2 = cps
            params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
            exp_ps = explicit_params(params)
            pv = exp_ps[-1].name
            pv_ty = exp_ps[-1].type
            ret_ty = explicit_ret or pv_ty
            use_sl = pv_ty != "String"
            sym.params = params
            sym.return_type = ret_ty
            sym.type = format_fn_type(params, ret_ty)
            binders = format_params_sig(params)
            if use_sl:
                lc1 = cp_lit_expr(c1, "", {}, force_char_like=True)
                lc2 = cp_lit_expr(c2, "", {}, force_char_like=True)
                lrep1 = cp_lit_expr(rep1, "", {}, force_char_like=True)
                lrep2 = cp_lit_expr(rep2, "", {}, force_char_like=True)
                body = f"StringLike.ofChars ((Bikeshed2Lean.replacePair {lc1} {lc2} {lrep1} (StringLike.toChars {pv})).map (fun char => if CharLike.toNat char == 0x{rem_c:04X} then {lrep2} else char))"
            else:
                body = f"String.ofList ((Bikeshed2Lean.replacePair {lean_char(c1)} {lean_char(c2)} {lean_char(rep1)} {pv}.toList).map (fun char => if char == {lean_char(rem_c)} then {lean_char(rep2)} else char))"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                f"def {sym.local_name} {binders} : {ret_ty} :=",
                f"  {body}",
            ]

    # 6. Collapse consecutive runs + trim (`replace any sequence of one or more consecutive ... that are <pred> with a single U+XXXX, and then remove any leading and trailing <pred>`)
    if "one or more consecutive" in text_only and "leading and trailing" in text_only:
        cps = [int(t.meta["int"]) for t in toks if t.kind == "cp"]
        pred_sym = next(
            (s for t in toks if t.kind == "ref" and (s := reg.resolve_tok(t, line, required=False)) is not None and s.kind == "set"),
            None,
        )
        if cps and pred_sym is not None:
            pfn = reg.ref_for_lean(pred_sym)
            if explicit_params_str:
                params = parse_lean_params(explicit_params_str)
            else:
                subj_ty = _infer_declarative_subject_type(toks, sym.id, reg, line) or "String"
                params = [ParamSpec(name="input", type=subj_ty)]
            exp_ps = explicit_params(params)
            pv = exp_ps[-1].name
            pv_ty = exp_ps[-1].type
            ret_ty = explicit_ret or sym.return_type or pv_ty
            use_sl = pv_ty != "String"
            sym.params = params
            sym.return_type = ret_ty
            sym.type = format_fn_type(params, ret_ty)
            binders = format_params_sig(params)
            if use_sl:
                lrep = cp_lit_expr(cps[0], "", {}, force_char_like=True)
                body = f"StringLike.ofChars (Bikeshed2Lean.trimList {pfn} (Bikeshed2Lean.collapseRuns {pfn} {lrep} (StringLike.toChars {pv})))"
            else:
                body = f"String.ofList (Bikeshed2Lean.trimList {pfn} (Bikeshed2Lean.collapseRuns {pfn} {lean_char(cps[0])} {pv}.toList))"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                f"def {sym.local_name} {binders} : {ret_ty} :=",
                f"  {body}",
            ]

    # 7. Strip leading and trailing `<pred>` (`remove all <pred> that are at the start or the end`)
    if "remove all" in text_only and "at the start or the end" in text_only:
        pred_sym = next(
            (s for t in toks if t.kind == "ref" and (s := reg.resolve_tok(t, line, required=False)) is not None and s.kind == "set"),
            None,
        )
        if pred_sym is not None:
            pfn = reg.ref_for_lean(pred_sym)
            params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
            exp_ps = explicit_params(params)
            pv = exp_ps[-1].name
            pv_ty = exp_ps[-1].type
            ret_ty = explicit_ret or pv_ty
            use_sl = pv_ty != "String"
            sym.params = params
            sym.return_type = ret_ty
            sym.type = format_fn_type(params, ret_ty)
            binders = format_params_sig(params)
            if use_sl:
                body = f"StringLike.ofChars (Bikeshed2Lean.trimList {pfn} (StringLike.toChars {pv}))"
            else:
                body = f"String.ofList (Bikeshed2Lean.trimList {pfn} {pv}.toList)"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                f"def {sym.local_name} {binders} : {ret_ty} :=",
                f"  {body}",
            ]

    # 8. Replace any `<pred>` with `U+XXXX`
    if "replace any" in text_only and "with" in text_only:
        cps = [int(t.meta["int"]) for t in toks if t.kind == "cp"]
        pred_sym = next(
            (s for t in toks if t.kind == "ref" and (s := reg.resolve_tok(t, line, required=False)) is not None and s.kind == "set"),
            None,
        )
        if cps and pred_sym is not None:
            pfn = reg.ref_for_lean(pred_sym)
            if explicit_params_str:
                params = parse_lean_params(explicit_params_str)
            else:
                subj_ty = _infer_declarative_subject_type(toks, sym.id, reg, line) or "String"
                params = [ParamSpec(name="input", type=subj_ty)]
            exp_ps = explicit_params(params)
            pv = exp_ps[-1].name
            pv_ty = exp_ps[-1].type
            ret_ty = explicit_ret or sym.return_type or pv_ty
            sym.params = params
            sym.return_type = ret_ty
            sym.type = format_fn_type(params, ret_ty)
            binders = format_params_sig(params)
            if pv_ty == "String" and ret_ty == "String":
                body = f"String.ofList ({pv}.toList.map (fun char => if {pfn} char then {lean_char(cps[0])} else char))"
            elif pv_ty != "String" and ret_ty == "String":
                # Cross-representation conversion from a `StringLike` source into Lean `String`.
                body = f"String.ofList ((StringLike.toChars {pv}).map (fun char => if {pfn} char then {lean_char(cps[0])} else Char.ofNat (CharLike.toNat char)))"
            else:
                lrep = cp_lit_expr(cps[0], "", {}, force_char_like=True)
                body = f"StringLike.ofChars ((StringLike.toChars {pv}).map (fun char => if {pfn} char then {lrep} else char))"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                f"def {sym.local_name} {binders} : {ret_ty} :=",
                f"  {body}",
            ]

    # 9. Remove any `U+XXXX` [and `U+YYYY`]
    if "remove any" in text_only:
        cps = [int(t.meta["int"]) for t in toks if t.kind == "cp"]
        if cps:
            params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
            exp_ps = explicit_params(params)
            pv = exp_ps[-1].name
            pv_ty = exp_ps[-1].type
            ret_ty = explicit_ret or pv_ty
            use_sl = pv_ty != "String"
            sym.params = params
            sym.return_type = ret_ty
            sym.type = format_fn_type(params, ret_ty)
            binders = format_params_sig(params)
            if use_sl:
                cond = " || ".join(f"CharLike.toNat char == 0x{c:04X}" for c in cps)
                body = f"StringLike.ofChars ((StringLike.toChars {pv}).filter (fun char => !({cond})))"
            else:
                cond = " || ".join(f"char == {lean_char(c)}" for c in cps)
                body = f"String.ofList ({pv}.toList.filter (fun char => !({cond})))"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                f"def {sym.local_name} {binders} : {ret_ty} :=",
                f"  {body}",
            ]

    # 10. Value-preserving sequence conversion (`whose code points have the same values as the values of <v>'s bytes` or inverse)
    if "have the same" in text_only and "in the same order" in text_only:
        params = parse_lean_params(explicit_params_str) if explicit_params_str else _infer_params_from_toks(toks, reg, line)
        v_in = next((t.val for t in toks if t.kind == "var"), "input")
        cand_ret_10 = explicit_ret or sym.return_type or ""
        is_encode_to_u8 = "return a" in text_only and (
            "byte sequence" in full_txt.split("return a", 1)[1]
            or seq_like_elem_type(cand_ret_10, reg) == "UInt8"
            or list_elem_type(cand_ret_10, reg) == "UInt8"
        )
        if is_encode_to_u8:
            if not params:
                params = [ParamSpec(name=sanitize_ident(v_in), type="String")]
            exp_ps = explicit_params(params)
            pv = exp_ps[-1].name
            pv_ty = exp_ps[-1].type
            ret_ty = explicit_ret or sym.return_type or "List UInt8"
            in_ref = reg.find_refined_type(pv_ty)
            sym.params = params
            sym.return_type = ret_ty
            sym.type = format_fn_type(params, ret_ty)
            binders = format_params_sig(params)
            if in_ref is not None and (in_ref.refined_base or "String") == "String":
                body = f"{pv}.val.toList.map (fun char => UInt8.ofNat char.toNat)"
            elif pv_ty != "String":
                body = f"(StringLike.toChars {pv}).map (fun char => UInt8.ofNat (CharLike.toNat char))"
            else:
                body = f"{pv}.toList.map (fun char => UInt8.ofNat char.toNat)"
            if seq_like_elem_type(ret_ty, reg) is not None:
                body = f"Bikeshed2Lean.SeqLike.ofList ({body})"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                f"def {sym.local_name} {binders} : {ret_ty} :=",
                f"  {body}",
            ]
        if not params:
            params = [ParamSpec(name=sanitize_ident(v_in), type="List UInt8")]
        pv = params[-1].name
        pv_list = f"(Bikeshed2Lean.SeqLike.toList {pv})" if seq_like_elem_type(params[-1].type, reg) is not None else pv
        ret_ty = explicit_ret or sym.return_type or "String"
        sym.params = params
        sym.return_type = ret_ty
        sym.type = format_fn_type(params, ret_ty)
        out_ref = reg.find_refined_type(ret_ty)
        if out_ref is not None and (out_ref.refined_base or "String") == "String":
            preds = reg.collect_transitive_pred_deps([out_ref.local_name])
            uses_sl = False
            uses_cl = False
            for pnm in preds:
                ps = reg.by_local_name.get(pnm)
                if ps is not None:
                    sl, cl = extract_text_typeclasses(ps.params)
                    if sl:
                        uses_sl = True
                    if cl:
                        uses_cl = True
            simp_items: list[str] = list(preds)
            if uses_sl:
                simp_items.append("Bikeshed2Lean.StringLike.toChars_string")
            simp_items.extend(["String.toList_ofList", "List.all_eq_true", "List.mem_map"])
            if uses_cl:
                simp_items.append("Bikeshed2Lean.CharLike.toNat_char")
            simp_items.extend(["Bool.and_eq_true", "decide_eq_true_eq"])
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                f"def {sym.local_name} ({pv} : {params[-1].type}) : {ret_ty} :=",
                f"  ⟨String.ofList ({pv_list}.map (fun byte => Char.ofNat byte.toNat)), by",
                f"    simp only [{', '.join(simp_items)}]",
                "    rintro _ ⟨byte, _, rfl⟩",
                "    rw [Bikeshed2Lean.char_ofNat_uint8_toNat]",
                "    have := byte.toNat_lt",
                "    omega⟩",
            ]
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
            f"def {sym.local_name} ({pv} : {params[-1].type}) : {ret_ty} :=",
            f"  String.ofList ({pv_list}.map (fun byte => Char.ofNat byte.toNat))",
        ]

    # 11. Single-sentence `return <expr>` (including byte hex formatting `<cp> followed by two <upper-hex-ref>`)
    if re.search(r"\breturn\b", text_only):
        after_ret = ExprCompiler._toks_after_re(toks, r"\breturn\b")
        after_txt = " ".join(t.val.lower() for t in after_ret if t.kind in ("text", "ref"))
        cps = [int(t.meta["int"]) for t in after_ret if t.kind == "cp"]
        if len(cps) == 1 and "followed by two" in after_txt and "hex" in after_txt:
            params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="byte", type="UInt8")]
            pv = params[-1].name
            is_upper = "upper" in after_txt
            hex_fn = "Bikeshed2Lean.upperHexDigitChar" if is_upper else "Bikeshed2Lean.lowerHexDigitChar"
            hex_lem = "Bikeshed2Lean.upperHexDigitChar_toNat_le" if is_upper else "Bikeshed2Lean.lowerHexDigitChar_toNat_le"
            ret_ty = explicit_ret or sym.return_type or "String"
            ret_ref = reg.find_refined_type(ret_ty)
            sym.params = params
            sym.return_type = ret_ty
            sym.type = f"{params[-1].type} → {ret_ty}"
            out = []
            if list_helper:
                sym.list_helper = bs_lean.qualifyLeanName(list_helper, reg.namespace)
                out.append(f"def {list_helper} ({pv} : {params[-1].type}) : List Char :=")
                out.append(f"  [{lean_char(cps[0])}, {hex_fn} ({pv}.toNat / 16), {hex_fn} ({pv}.toNat % 16)]")
                out.append("")
                raw_str = f"String.ofList ({list_helper} {pv})"
            else:
                raw_str = f"String.ofList [{lean_char(cps[0])}, {hex_fn} ({pv}.toNat / 16), {hex_fn} ({pv}.toNat % 16)]"
            out.append(f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/")
            out.append(f"def {sym.local_name} ({pv} : {params[-1].type}) : {ret_ty} :=")
            if ret_ref is not None and (ret_ref.refined_base or "String") == "String":
                _, full_s = _refinement_simp_items(reg, [reg.ref_for_lean(ret_ref)])
                simp_list = ([list_helper] if list_helper else []) + full_s + [
                    "String.toList_ofList",
                    "List.all_cons",
                    "List.all_nil",
                    "Bool.and_true",
                    "Bool.and_eq_true",
                    "decide_eq_true_eq",
                ]
                out.append(f"  ⟨{raw_str}, by")
                out.append(f"    have byteBound := {pv}.toNat_lt")
                out.append(f"    have highHexBound := {hex_lem} ({pv}.toNat / 16) (by omega)")
                out.append(f"    have lowHexBound := {hex_lem} ({pv}.toNat % 16) (by omega)")
                out.append(f"    simp only [{', '.join(simp_list)}]")
                out.append("    refine ⟨by decide, ?_, ?_⟩ <;> omega⟩")
            else:
                out.append(f"  {raw_str}")
            return out

        params = parse_lean_params(explicit_params_str) if explicit_params_str else _infer_params_from_toks(toks, reg, line)
        ret_ty = explicit_ret or sym.return_type or ""
        env = {p.name: p.name for p in params if not p.implicit and not p.instance}
        for p in params:
            if not p.implicit and not p.instance:
                env[f"_ty_{p.name}"] = p.type
        init_text_tc_env(env, params, ret_ty)
        ec = ExprCompiler(reg, source)
        expr_e = ec.compile_expr(after_ret, env, line)
        sym.params = params
        sym.return_type = ret_ty
        if ret_ty:
            sym.type = format_fn_type(params, ret_ty)
        binders = " ".join(p.to_lean_binder() for p in params)
        ret_part = f" : {ret_ty}" if ret_ty else ""
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
            f"def {sym.local_name}" + (f" {binders}" if binders else "") + f"{ret_part} :=",
            f"  {expr_e}",
        ]

    # 12. One-sentence `for each` universal predicate (`if, for each <item> of <seq>, <cond>`) OR creation/mutation
    if re.search(r"\bfor\s+each\b", full_txt):
        params = parse_lean_params(explicit_params_str) if explicit_params_str else _infer_params_from_toks(toks, reg, line)
        exp_params = [p for p in params if not p.implicit and not p.instance]
        if exp_params:
            fe_idx = next(
                (i for i, t in enumerate(toks) if t.kind in ("text", "ref") and re.search(r"\bfor\s+each\b", t.val, flags=re.I)),
                -1,
            )
            if fe_idx >= 0:
                pre_toks = toks[:fe_idx]
                fe_toks = list(toks[fe_idx:])
                if fe_toks[0].kind == "text":
                    m_fe = re.search(r"\bfor\s+each\b", fe_toks[0].val, flags=re.I)
                    assert m_fe is not None
                    pre_tail = fe_toks[0].val[: m_fe.start()].strip()
                    if pre_tail:
                        pre_toks.append(Tok("text", pre_tail))
                    fe_toks[0] = Tok("text", fe_toks[0].val[m_fe.start() :].strip())
                # Keep only the first sentence in `fe_toks`
                fe_sent: list[Tok] = []
                for t in fe_toks:
                    if t.kind == "text" and "." in t.val:
                        before_dot = t.val.split(".", 1)[0].strip()
                        if before_dot:
                            fe_sent.append(Tok("text", before_dot))
                        break
                    fe_sent.append(t)

                pre_txt = " ".join(t.val.lower() for t in pre_toks if t.kind in ("text", "ref"))
                is_univ_pred = (
                    (explicit_ret == "Bool" or sym.return_type == "Bool" or sym.kind == "predicate")
                    and bool(re.search(r"\bif,?\s*$", pre_txt))
                )
                if is_univ_pred:
                    # `if, for each <item> of <seq>, <cond>` -> `seq.all (fun item => cond)`
                    imp_parser = ImperativeParser(reg, ignored_classes, source)
                    split_idx = next((i for i, t in enumerate(fe_sent) if t.kind == "text" and "," in t.val and i >= 1), -1)
                    if split_idx >= 0:
                        t_sp = fe_sent[split_idx]
                        pre_c, post_c = t_sp.val.split(",", 1)
                        hdr = fe_sent[:split_idx] + ([Tok("text", pre_c.strip())] if pre_c.strip() else [])
                        cond_toks = ([Tok("text", post_c.strip())] if post_c.strip() else []) + fe_sent[split_idx + 1 :]
                        vars_, seq_toks = imp_parser._parse_foreach_header(hdr, line)
                        env = {p.name: p.name for p in exp_params}
                        for p in exp_params:
                            env[f"_ty_{p.name}"] = p.type
                        ec = ExprCompiler(reg, source)
                        seq_e = ec.compile_expr(seq_toks, env, line)
                        lv = sanitize_ident(vars_[0])
                        env[vars_[0]] = lv
                        cond_e = ec.compile_cond_toks(cond_toks, env, line)
                        sym.params = params
                        sym.return_type = "Bool"
                        binders = " ".join(p.to_lean_binder() for p in params)
                        return [
                            f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                            f"def {sym.local_name} {binders} : Bool :=",
                            f"  ({seq_e}).all (fun {lv} => {cond_e})",
                        ]

                pre_stmts: list[Stmt] = []
                ret_var = exp_params[0].name
                dfn_idx = next((i for i, t in enumerate(pre_toks) if t.kind == "dfn"), 0)
                after_dfn_pre = pre_toks[dfn_idx + 1 :]
                after_dfn_txt = " ".join(t.val.lower() for t in after_dfn_pre if t.kind in ("text", "ref"))
                if re.search(r"\bcreat(?:e|ing)\s+a\s+new\b", after_dfn_txt):
                    created_after = ExprCompiler._toks_after_re(after_dfn_pre, r"\bcreat(?:e|ing)\s+a\s+new\b")
                    c_var = next((t.val for t in created_after if t.kind == "var"), None)
                    c_ref = next((t for t in created_after if t.kind == "ref"), None)
                    if c_var:
                        ret_var = c_var
                        init_expr = [Tok("text", "an empty"), c_ref] if c_ref is not None else [Tok("text", "empty list")]
                        pre_stmts.append(Stmt("let", {"vars": [c_var], "expr": init_expr, "var_types": {}}, line))
                elif re.search(r"\bas\b", after_dfn_txt):
                    before_as = ExprCompiler._toks_before_re(after_dfn_pre, r"\bas\b")
                    after_as = ExprCompiler._toks_after_re(after_dfn_pre, r"\bas\b")
                    c_var = next((t.val for t in after_as if t.kind == "var"), None)
                    clone_toks = ExprCompiler._toks_after_re(before_as, r"\bresult\s+of\b") or before_as
                    if c_var and clone_toks:
                        ret_var = c_var
                        pre_stmts.append(Stmt("let", {"vars": [c_var], "expr": clone_toks, "var_types": {}}, line))

                imp_parser = ImperativeParser(reg, ignored_classes, source)
                fe_stmts = imp_parser._parse_flat_toks(fe_sent, line)
                all_stmts = pre_stmts + fe_stmts + [Stmt("return", {"expr": [Tok("var", ret_var)]}, line)]
                ret_ty = explicit_ret or sym.return_type or exp_params[0].type
                sym.params = params
                sym.return_type = ret_ty
                init_env = {p.name: p.name for p in exp_params}
                init_types = {p.name: p.type for p in exp_params}
                ic = ImperativeCompiler(reg, ExprCompiler(reg, source), source, effect="pure", ret_type=ret_ty)
                body_lines = ic.compile_body(all_stmts, init_env, init_types)
                binders = " ".join(p.to_lean_binder() for p in params)
                out = [
                    f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                    *format_def_body(f"def {sym.local_name} {binders} : {ret_ty} :=", body_lines),
                ]
                return out

    # 13. One-sentence `mut-pos` / `mut-self` wrapper (`To <dfn> ... given <args>, <stmt>.`)
    eff_decl = el_attr(dfn_el, "data-lean-effect") or el_attr(p_el, "data-lean-effect") or sym.effect
    if eff_decl in ("mut-pos", "mut-self"):
        params = parse_lean_params(explicit_params_str) if explicit_params_str else _infer_params_from_toks(toks, reg, line)
        exp_params = [p for p in params if not p.implicit and not p.instance]
        if exp_params:
            dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn"), 0)
            after_dfn = toks[dfn_idx + 1 :]
            after_comma = ExprCompiler._toks_after_re(after_dfn, r",")
            sent1: list[Tok] = []
            for t in after_comma:
                if t.kind == "text" and "." in t.val:
                    pre_dot = t.val.split(".", 1)[0].strip()
                    if pre_dot:
                        sent1.append(Tok("text", pre_dot))
                    break
                sent1.append(t)
            if sent1:
                imp_parser = ImperativeParser(reg, ignored_classes, source)
                call_stmts = imp_parser._parse_flat_toks(sent1, line)
                init_env = {p.name: p.name for p in exp_params}
                init_types = {p.name: p.type for p in exp_params}
                init_text_tc_env(init_env, params, explicit_ret or sym.return_type or "")
                sym.params = params
                sym.effect = eff_decl
                if eff_decl == "mut-self":
                    ret_ty = explicit_ret or sym.return_type or exp_params[0].type
                    self_var = exp_params[0].name
                    sym.return_type = ret_ty
                    ic = ImperativeCompiler(
                        reg,
                        ExprCompiler(reg, source),
                        source,
                        effect="mut-self",
                        ret_type=ret_ty,
                        mut_self_var=self_var,
                        mut_self_type=exp_params[0].type,
                        non_ctx_params=exp_params,
                    )
                    body_lines = ic.compile_body(call_stmts, init_env, init_types)
                    full_ret = ic._full_ret_type()
                    binders = " ".join(p.to_lean_binder() for p in params)
                    out = [
                        f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                        *format_def_body(f"def {sym.local_name} {binders} : {full_ret} :=", body_lines),
                    ]
                    return out

                ret_ty = explicit_ret or sym.return_type or "Unit"
                pos_var = exp_params[-1].name
                sym.return_type = ret_ty
                ic = ImperativeCompiler(reg, ExprCompiler(reg, source), source, effect="mut-pos", ret_type=ret_ty, mut_pos_var=pos_var)
                body_lines = ic.compile_body(call_stmts, init_env, init_types)
                full_ret = ic._full_ret_type()
                binders = " ".join(p.to_lean_binder() for p in params)
                out = [
                    f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                    *format_def_body(f"def {sym.local_name} {binders} : {full_ret} :=", body_lines),
                ]
                # If this delegates to a `collect_while` symbol with a fixed predicate, emit `@[simp]` `_eq` lemma!
                if len(call_stmts) == 1 and call_stmts[0].kind == "call_stmt":
                    csym: Symbol = call_stmts[0].data["sym"]
                    if csym.unit_meta and csym.unit_meta.get("collect_while"):
                        p_expr = ic._extract_inline_char_pred(call_stmts[0].data["toks"], init_env, line) or csym.unit_meta.get("fixed_pred")
                        if p_expr and len(exp_params) >= 2:
                            seq_p = exp_params[-2]
                            seq_list_e = to_chars_expr(seq_p.name, seq_p.type, init_env)
                            arg_names = " ".join(p.name for p in exp_params)
                            sym.unit_meta = {
                                "collect_while_skip": p_expr,
                                "seq_is_string": (seq_p.type == "String"),
                                "seq_is_string_like": is_string_like_type(seq_p.type, init_env),
                            }
                            out.append("")
                            out.append(f"@[simp] theorem {sym.local_name}_eq {binders} :")
                            out.append(f"    {sym.local_name} {arg_names} = (Bikeshed2Lean.collectWhile ({p_expr}) {seq_list_e} {pos_var}).2 := rfl")
                return out

    # 14. Single-sentence predicate: `A <T> [<var>] <dfn> ... if <cond>`
    if re.search(r"\bif\b", text_only):
        after_if = ExprCompiler._toks_after_re(toks, r"\bif\b")
        params = parse_lean_params(explicit_params_str) if explicit_params_str else _infer_params_from_toks(toks, reg, line)
        if not params:
            dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn"), len(toks))
            ty = "String"
            for t in toks[:dfn_idx]:
                if t.kind == "ref":
                    rs = reg.resolve_tok(t, line, required=False)
                    if rs is not None and rs.value_type:
                        ty = rs.value_type
                        break
                    if rs is not None and rs.kind in ("type", "struct", "enum"):
                        ty = reg.ref_for_lean(rs)
                        break
            params = [ParamSpec(name="value", type=ty)]
        p_var = next((p.name for p in params if not p.implicit and not p.instance), "value")
        env = {p.name: p.name for p in params if not p.implicit and not p.instance}
        for p in params:
            if not p.implicit and not p.instance:
                env[f"_ty_{p.name}"] = p.type
        init_text_tc_env(env, params, "Bool")
        cond_toks = _substitute_its(after_if, p_var)
        ec = ExprCompiler(reg, source)
        cond_e = ec.compile_cond_toks(cond_toks, env, line)
        sym.params = params
        sym.return_type = "Bool"
        sym.type = format_fn_type(params, "Bool")
        if len(explicit_params(params)) == 1:
            m_sf = re.match(
                rf"^\(?[A-Za-z_][A-Za-z0-9_.']*\s+{re.escape(p_var)}\.([A-Za-z_][A-Za-z0-9_']*)\)?$",
                cond_e.strip(),
            )
            if m_sf:
                sym.unit_meta = dict(sym.unit_meta or {})
                sym.unit_meta["single_field_pred"] = m_sf.group(1)
        binders = " ".join(p.to_lean_binder() for p in params)
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
            f"def {sym.local_name} {binders} : Bool :=",
            f"  {cond_e}",
        ]

    # 15. Single-sentence `A <T> is a <dfn> that is <cond>` or `A <dfn> is a <T> that is <cond>`
    if re.search(r"\bthat\s+is\b", text_only):
        after_that = ExprCompiler._toks_after_re(toks, r"\bthat\s+is\b")
        if explicit_params_str:
            params = parse_lean_params(explicit_params_str)
        else:
            subj_ty = _infer_declarative_subject_type(toks, sym.id, reg, line) or "String"
            params = [ParamSpec(name="input", type=subj_ty)]
        pv = params[-1].name
        env = {pv: pv, f"_ty_{pv}": params[-1].type}
        ec = ExprCompiler(reg, source)
        cond_e = ec.compile_cond_toks([Tok("var", pv), Tok("text", "is")] + after_that, env, line)
        sym.params = params
        sym.return_type = "Bool"
        sym.type = f"{params[-1].type} → Bool"
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
            f"def {sym.local_name} ({pv} : {params[-1].type}) : Bool :=",
            f"  {cond_e}",
        ]

    # 16. General single-sentence definition: `The <dfn> ... is <expr>.`
    #     (or disjunctive predicate `<dfn> is A or B [or ...].` for arbitrary types)
    dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn"), None)
    if dfn_idx is not None:
        after_dfn = toks[dfn_idx + 1 :]
        after_is = ExprCompiler._toks_after_re(after_dfn, r"\bis\b")
        if after_is:
            # Strip trailing second sentence if any
            is_sent: list[Tok] = []
            for t in after_is:
                if t.kind == "text" and "." in t.val:
                    pre_dot = t.val.split(".", 1)[0].strip()
                    if pre_dot:
                        is_sent.append(Tok("text", pre_dot))
                    break
                is_sent.append(t)
            if is_sent:
                if sym.kind == "predicate" or explicit_ret == "Bool" or sym.return_type == "Bool":
                    params = parse_lean_params(explicit_params_str) if explicit_params_str else []
                    if not params:
                        inferred_ty = ""
                        for t in is_sent:
                            if t.kind == "ref":
                                rs = reg.resolve_tok(t, line, required=False)
                                if rs is not None:
                                    inferred_ty = rs.type or rs.return_type or rs.member_of or ""
                                    if inferred_ty:
                                        break
                        params = [ParamSpec(name="value", type=inferred_ty or "String")]
                    exp_params = [p for p in params if not p.implicit and not p.instance]
                    pv = exp_params[-1].name
                    env = {p.name: p.name for p in exp_params}
                    for p in exp_params:
                        env[f"_ty_{p.name}"] = p.type
                    init_text_tc_env(env, params, "Bool")
                    ec = ExprCompiler(reg, source)
                    cond_e = ec.compile_cond_toks([Tok("var", pv), Tok("text", "is")] + is_sent, env, line)
                    sym.params = params
                    sym.return_type = "Bool"
                    sym.type = format_fn_type(params, "Bool")
                    binders = " ".join(p.to_lean_binder() for p in params)
                    return [
                        f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                        f"def {sym.local_name} {binders} : Bool :=",
                        f"  {cond_e}",
                    ]
                params = parse_lean_params(explicit_params_str) if explicit_params_str else _infer_params_from_toks(toks[: dfn_idx + len(after_dfn) - len(after_is) + 1], reg, line)
                exp_params = [p for p in params if not p.implicit and not p.instance]
                env = {p.name: p.name for p in exp_params}
                for p in exp_params:
                    env[f"_ty_{p.name}"] = p.type
                ret_ty = explicit_ret or sym.return_type or ""
                init_text_tc_env(env, params, ret_ty)
                ec = ExprCompiler(reg, source)
                expr_e = ec.compile_expr(is_sent, env, line)
                sym.params = params
                sym.return_type = ret_ty
                binders = " ".join(p.to_lean_binder() for p in params)
                ret_part = f" : {ret_ty}" if ret_ty else ""
                return [
                    f"/-- Compiled from `{source}`:L{line} (`#{sym.id}`). -/",
                    f"def {sym.local_name}" + (f" {binders}" if binders else "") + f"{ret_part} :=",
                    f"  {expr_e}",
                ]

    raise CompileError(
        f"Unrecognized declarative definition for '{sym.local_name}': {tok_str(toks)}",
        source=source,
        line=line,
    )


def _substitute_its(toks: list[Tok], var_name: str) -> list[Tok]:
    """Replace possessive `its` / `it` in single-subject predicates with `<var>var_name</var>`."""
    out: list[Tok] = []
    for t in toks:
        if t.kind == "text":
            parts = re.split(r"(\bits\b)", t.val, flags=re.I)
            for p in parts:
                if not p:
                    continue
                if p.lower() == "its":
                    out.append(Tok("var", var_name))
                    out.append(Tok("text", "'s"))
                else:
                    out.append(Tok("text", p))
        else:
            out.append(t)
    return out


def _resolve_sym_as_lean_type(rs: Symbol, reg: SymbolRegistry) -> str:
    """Resolve a symbol referenced in type position to its Lean type expression."""
    if rs.field_name is not None:
        return ""
    ty = ""
    if rs.refined_type:
        ty = reg.ref_for_lean_refined(rs)
    elif rs.value_type:
        ty = rs.value_type
    elif rs.kind in ("type", "struct", "enum", "sum", "set-family"):
        ty = reg.ref_for_lean(rs)
    if (
        ty
        and rs.spec == reg.current_spec
        and reg.namespace
        and ty.startswith(reg.namespace + ".")
        and "." not in ty[len(reg.namespace) + 1 :]
    ):
        return ty[len(reg.namespace) + 1 :]
    return ty


def _resolve_plain_type_phrase(raw: str, reg: SymbolRegistry, *, allow_parameterized: bool = False) -> tuple[str, Symbol | None]:
    """Resolve a plain-text type phrase against `reg.by_text` (handling simple English plurals) and Lean primitives."""
    cleaned = re.sub(
        r"^(?:a|an|the|optional|fallback|new|given|other|particular|delimiter|associated)\s+",
        "",
        raw.strip().lower(),
    ).strip()
    while True:
        nxt = re.sub(
            r"^(?:a|an|the|optional|fallback|new|given|other|particular|delimiter|associated)\s+",
            "",
            cleaned,
        ).strip()
        if nxt == cleaned:
            break
        cleaned = nxt
    if not cleaned:
        return "", None

    def _lookup_text(cand: str) -> tuple[str, Symbol | None]:
        # Prefer local spec symbols, then imported specs.
        ordered_syms: list[Symbol] = list(reg.by_text.get((reg.current_spec, cand), []))
        for (sp, txt_k), slist in reg.by_text.items():
            if txt_k == cand and sp != reg.current_spec:
                ordered_syms.extend(slist)
        for rs in ordered_syms:
            if not allow_parameterized and (rs.type == "List" or rs.manual == "List"):
                continue
            ty = _resolve_sym_as_lean_type(rs, reg)
            if ty:
                return ty, rs
        return "", None

    cands = [cleaned]
    if cleaned.endswith("ies") and len(cleaned) > 3:
        cands.append(cleaned[:-3] + "y")
    if cleaned.endswith("es") and len(cleaned) > 2:
        cands.append(cleaned[:-2])
    if cleaned.endswith("s") and len(cleaned) > 1:
        cands.append(cleaned[:-1])
    for c in cands:
        ty, rs = _lookup_text(c)
        if ty:
            return ty, rs
    # Try longest trailing phrase (e.g. `fallback codec` -> `codec`)
    words = cleaned.split()
    for start in range(1, len(words)):
        sub = " ".join(words[start:])
        sub_cands = [sub]
        if sub.endswith("s") and len(sub) > 1:
            sub_cands.append(sub[:-1])
        for sc in sub_cands:
            ty, rs = _lookup_text(sc)
            if ty:
                return ty, rs
    if re.search(r"\bboolean\b", cleaned):
        return "Bool", None
    if re.search(r"\bstring\b", cleaned):
        return "String", None
    if re.search(r"\b(?:integer|number)\b", cleaned):
        return "Nat", None
    return "", None


def _resolve_var_name_type(var_name: str, reg: SymbolRegistry) -> str:
    """Resolve a bare `<var>` identifier (e.g. `tokenSet`, `record`) against concrete registered types."""
    norm = re.sub(r"[^a-z0-9]", "", var_name.lower())
    if not norm:
        return ""
    # Split camelCase / snake_case into words for exact match first (prefer local spec)
    spaced = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", var_name).replace("_", " ").lower().strip()
    for key in (spaced, spaced.replace(" ", "-")):
        cand_syms: list[Symbol] = list(reg.by_text.get((reg.current_spec, key), []))
        for (sp, txt_k), slist in reg.by_text.items():
            if txt_k == key and sp != reg.current_spec:
                cand_syms.extend(slist)
        for rs in cand_syms:
            if rs.type == "List" or rs.manual == "List":
                continue
            if rs.kind in ("struct", "enum", "sum", "set-family") or (rs.kind == "type" and rs.manual != "String"):
                ty = _resolve_sym_as_lean_type(rs, reg)
                if ty:
                    return ty
    matches: list[str] = []
    for (_, text_key), syms in reg.by_text.items():
        if re.sub(r"[^a-z0-9]", "", text_key) != norm:
            continue
        for rs in syms:
            if rs.type == "List" or rs.manual == "List":
                continue
            if rs.kind in ("struct", "enum", "sum", "set-family"):
                ty = _resolve_sym_as_lean_type(rs, reg)
                if ty and ty not in matches:
                    matches.append(ty)
    return matches[0] if len(matches) == 1 else ""


def _infer_declarative_subject_type(
    toks: list[Tok],
    sym_id: str,
    reg: SymbolRegistry,
    line: int,
) -> str | None:
    """Infer subject type from pre-`<dfn>` (`A <T> <dfn>...`) or post-`<dfn>` (`<dfn> is a <T> ...` / `To <dfn> a <T>, ...`)."""
    dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn" and (not sym_id or t.meta.get("id") == sym_id)), -1)
    if dfn_idx < 0:
        return None
    # 1. Pre-`<dfn>` subject type (`A <a>Record</a> <dfn>is valid</dfn>`)
    for t in toks[:dfn_idx]:
        if t.kind == "ref":
            rs = reg.resolve_tok(t, line, required=False)
            if rs is not None:
                ty = _resolve_sym_as_lean_type(rs, reg)
                if ty:
                    return ty
    # 2. Post-`<dfn>` subject type before `,` / `that is` / `whose` / `of which` / `into` / `if`
    after = toks[dfn_idx + 1 :]
    for i, t in enumerate(after):
        if t.kind == "text":
            low = t.val.lower()
            if re.search(r"[,.:]|\b(?:that\s+is|whose|of\s+which|into|if|when)\b", low):
                break
        elif t.kind == "ref":
            pre_txt = " ".join(x.val.lower() for x in after[:i] if x.kind == "text").strip()
            if re.match(r"^(?:is\s+)?an?$", pre_txt) or re.match(r"^(?:from|in|of)\s+an?$", pre_txt):
                rs = reg.resolve_tok(t, line, required=False)
                if rs is not None:
                    ty = _resolve_sym_as_lean_type(rs, reg)
                    if ty:
                        return ty
            break
    return None


def _resolve_clause_type(clause: list[Tok], reg: SymbolRegistry, line: int) -> tuple[str, bool]:
    """Resolve a preceding parameter type clause (supporting `<Container> of <Elem>`, `<ref>`, and plain-text types)."""
    is_opt = any(t.kind == "text" and "optional" in t.val.lower() for t in clause)
    # 1. Check `<Container> of <Elem>` across refs or plain text (e.g. `a stream buffer of bytes`, `a <a>list</a> of <a>strings</a>`)
    of_idx = next((i for i, t in enumerate(clause) if t.kind == "text" and re.search(r"\bof\b", t.val, flags=re.I)), -1)
    if of_idx >= 0:
        t_of = clause[of_idx]
        m_of = re.search(r"\bof\b", t_of.val, flags=re.I)
        assert m_of is not None
        pre_of = t_of.val[: m_of.start()].strip()
        post_of = t_of.val[m_of.end() :].strip()
        left_toks = clause[:of_idx] + ([Tok("text", pre_of)] if pre_of else [])
        right_toks = ([Tok("text", post_of)] if post_of else []) + clause[of_idx + 1 :]

        cont_ty = ""
        cont_sym: Symbol | None = None
        for lt in reversed(left_toks):
            if lt.kind == "ref":
                rs = reg.resolve_tok(lt, line, required=False)
                if rs is not None:
                    cont_ty = _resolve_sym_as_lean_type(rs, reg)
                    cont_sym = rs
                    if cont_ty:
                        break
        if not cont_ty:
            left_txt = " ".join(lt.val for lt in left_toks if lt.kind == "text").strip()
            cont_ty, cont_sym = _resolve_plain_type_phrase(left_txt, reg, allow_parameterized=True)

        elem_ty = ""
        for rt in right_toks:
            if rt.kind == "ref":
                rs = reg.resolve_tok(rt, line, required=False)
                if rs is not None:
                    elem_ty = _resolve_sym_as_lean_type(rs, reg)
                    if elem_ty:
                        break
        if not elem_ty:
            right_txt = " ".join(rt.val for rt in right_toks if rt.kind == "text").strip()
            elem_ty, _ = _resolve_plain_type_phrase(right_txt, reg, allow_parameterized=False)

        if (
            cont_ty
            and elem_ty
            and cont_sym is not None
            and cont_sym.kind == "type"
            and cont_ty not in ("String", "Nat", "Int", "Bool", "Char")
            and uint_bound(cont_ty) is None
        ):
            return f"{cont_ty} {elem_ty}", is_opt

    # 2. Direct `<ref>` tokens in clause (nearest to `<var>` first)
    for t in reversed(clause):
        if t.kind == "ref":
            rs = reg.resolve_tok(t, line, required=False)
            if rs is not None:
                ty = _resolve_sym_as_lean_type(rs, reg)
                if ty:
                    return ty, is_opt

    # 3. Plain-text type phrase matching `reg.by_text` or Lean primitive keywords
    plain = " ".join(t.val for t in clause if t.kind == "text").strip()
    if plain:
        ty, _ = _resolve_plain_type_phrase(plain, reg, allow_parameterized=False)
        if ty:
            return ty, is_opt
    return "", is_opt


def _infer_params_from_toks(
    toks: list[Tok],
    reg: SymbolRegistry,
    line: int,
    state_type: str | None = None,
    *,
    header_el: Element | None = None,
    ignored_classes: frozenset[str] = IGNORED_CLASSES,
) -> list[ParamSpec]:
    """Infer parameters from `<type-ref> <var>`, `<Container> of <Elem> <var>`, or `<var>`-name phrases in an algorithm/predicate header `<p>`."""
    params: list[ParamSpec] = []
    seen: set[str] = set()
    var_indices = [i for i, t in enumerate(toks) if t.kind == "var"]
    if not var_indices and header_el is not None:
        # Handle `<var>` nested inside `<dfn>` (e.g. `To <dfn>trim a <var>record</var>'s items</dfn>:`)
        for dfn_el in find_all(header_el, "dfn", ignored_classes):
            for var_el in find_all(dfn_el, "var", ignored_classes):
                v = sanitize_ident(clean_ws(el_text(var_el, ignored_classes)))
                if not v or v in seen:
                    continue
                seen.add(v)
                ty = el_attr(var_el, "data-lean-type") or _resolve_var_name_type(v, reg) or "String"
                params.append(ParamSpec(name=v, type=ty))
        return params

    clause_stop_re = re.compile(r"(?:[,;:]|\b(?:given|with|and|from|on|using)\b)", flags=re.I)
    for idx in var_indices:
        t = toks[idx]
        v = sanitize_ident(t.val)
        if v in seen:
            continue
        seen.add(v)
        ty = t.meta.get("data-lean-type") or ""
        is_opt = False

        # Collect preceding parameter clause tokens up to previous `<var>` / `<dfn>` / clause separator
        clause_rev: list[Tok] = []
        for j in range(idx - 1, max(-1, idx - 8), -1):
            prev = toks[j]
            if prev.kind in ("var", "dfn"):
                break
            if prev.kind == "text":
                parts = clause_stop_re.split(prev.val)
                if len(parts) > 1:
                    tail_seg = parts[-1].strip()
                    if tail_seg:
                        clause_rev.append(Tok("text", tail_seg))
                    break
            clause_rev.append(prev)
        clause = list(reversed(clause_rev))

        if not ty and clause:
            ty, is_opt = _resolve_clause_type(clause, reg, line)
        elif clause:
            is_opt = any(c.kind == "text" and "optional" in c.val.lower() for c in clause)

        if not ty and state_type and "state" in v.lower():
            ty = state_type
        if not ty:
            ty = _resolve_var_name_type(v, reg)

        # Check for `(default X)` or `(default <ref>)` immediately after `<var>`
        default_val: str | None = None
        if idx + 1 < len(toks) and toks[idx + 1].kind == "text":
            nxt_txt = toks[idx + 1].val
            m_def = re.search(r"\(\s*default\s+([^)]+)\)", nxt_txt, flags=re.I)
            if m_def:
                raw_def = m_def.group(1).strip().lower()
                if raw_def == "null":
                    default_val = "none"
                    if ty and not ty.startswith("Option "):
                        ty = f"Option {ty}"
                elif raw_def in ("true", "false") or raw_def.isdigit():
                    default_val = raw_def
                elif raw_def == "the empty string":
                    default_val = '""'
                elif raw_def in ("« »", "«»"):
                    default_val = "[]"
                is_opt = True
            elif (
                re.search(r"\(\s*default\s*$", nxt_txt, flags=re.I)
                and idx + 2 < len(toks)
                and toks[idx + 2].kind == "ref"
            ):
                def_rs = reg.resolve_tok(toks[idx + 2], line, required=False)
                if def_rs is not None:
                    default_val = reg.ref_for_lean(def_rs)
                    is_opt = True
        if is_opt and default_val is None and ty and not ty.startswith("Option "):
            ty = f"Option {ty}"
            default_val = "none"
        params.append(ParamSpec(name=v, type=ty or "String", default=default_val, optional=is_opt))
    return params
