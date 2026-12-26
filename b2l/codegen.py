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
    clean_whitespace,
    direct_children,
    el_attr,
    el_line,
    el_text,
    find_all,
    lean_char,
    lean_str,
    sanitize_ident,
    tokens_to_str,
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
    code_point_literal_expr,
    env_char_like_set,
    env_string_like_map,
    explicit_params,
    extract_text_typeclasses,
    format_function_type,
    format_params_signature,
    init_text_typeclass_env,
    instantiate_symbol_return_type,
    is_bare_type_ctor,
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
    for stmt in stmts:
        if stmt.kind == "skip_items":
            return True
        if stmt.kind == "if":
            cond = stmt.data.get("cond")
            if _cond_has_text(cond, "after"):
                return True
            if _has_skip_or_lookahead(stmt.data["then"]) or _has_skip_or_lookahead(stmt.data["else"]):
                return True
        elif stmt.kind == "let":
            text = " ".join(token.val.lower() for token in stmt.data.get("expr", []) if token.kind == "text")
            if "bytes after" in text or "code points after" in text:
                return True
        elif stmt.kind in ("while", "foreach", "foreach_map"):
            if _has_skip_or_lookahead(stmt.data["body"]):
                return True
        elif stmt.kind == "switch":
            if any(_has_skip_or_lookahead(arm["body"]) for arm in stmt.data["arms"]):
                return True
    return False


def _cond_has_text(cond: Any, needle: str) -> bool:
    if isinstance(cond, tuple) and len(cond) == 2:
        tag, val = cond
        if tag == "raw":
            return any(isinstance(token, Tok) and token.kind == "text" and needle in token.val.lower() for token in val)
        if tag in ("and", "or"):
            return any(_cond_has_text(sub, needle) for sub in val)
    return False


def _resolve_this_slot(tokens: list[Tok], registry: SymbolRegistry, line: int) -> tuple[str, list[Tok]] | None:
    """If `toks` begins with `<a>this</a>'s <slot-ref>` where `<slot-ref>` has `manual`, return `(slot_var, tail)`."""
    if (
        len(tokens) >= 3
        and tokens[0].kind == "ref"
        and tokens[1].kind == "text"
        and tokens[1].val.lstrip().startswith("'s")
        and tokens[2].kind == "ref"
    ):
        byte_vals = registry.resolve_token(tokens[0], line, required=False)
        state_struct = registry.resolve_token(tokens[2], line, required=False)
        if byte_vals is not None and byte_vals.manual == "this" and state_struct is not None and state_struct.manual:
            return state_struct.manual, tokens[3:]
    return None


@dataclass
class AssertInfo:
    """Compiled `Assert:` proposition plus optional structured fact metadata for branch/state narrowing."""

    prop: str
    kind: str = "prop"  # prop | set_family_excl | refined | sum_variant | struct_sum_pred
    meta: dict[str, Any] = field(default_factory=dict)


def _refinement_simp_items(registry: SymbolRegistry, root_names: list[str], *, include_char_only: bool = False) -> tuple[list[str], list[str]]:
    """Return `(outer_simp_items, full_simp_items)` for proving refinement predicates over `String`."""
    outer: list[str] = []
    uses_sl_outer = False
    for root_name in root_names:
        if root_name and root_name not in outer:
            outer.append(root_name)
        symbol = registry.by_lean_name.get(root_name) or registry.by_local_name.get(root_name)
        if symbol is not None:
            string_like_type, _ = extract_text_typeclasses(symbol.params)
            if string_like_type:
                uses_sl_outer = True
    if uses_sl_outer and "Bikeshed2Lean.StringLike.toChars_string" not in outer:
        outer.append("Bikeshed2Lean.StringLike.toChars_string")

    all_preds = registry.collect_transitive_pred_deps(root_names)
    uses_sl = False
    uses_char_like = False
    for pred_name in all_preds:
        pred_symbol = registry.by_lean_name.get(pred_name) or registry.by_local_name.get(pred_name)
        if pred_symbol is not None:
            string_like_type, text_tc_map = extract_text_typeclasses(pred_symbol.params)
            if string_like_type:
                uses_sl = True
            if text_tc_map:
                uses_char_like = True
    full: list[str] = [pred for pred in all_preds if not (include_char_only and pred in root_names)]
    if not include_char_only and uses_sl and "Bikeshed2Lean.StringLike.toChars_string" not in full:
        full.append("Bikeshed2Lean.StringLike.toChars_string")
    if uses_char_like and "Bikeshed2Lean.CharLike.toNat_char" not in full:
        full.append("Bikeshed2Lean.CharLike.toNat_char")
    return outer, full


def _strip_assert_tokens(tokens: list[Tok]) -> list[Tok]:
    out = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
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
                gl_match = gloss_re.search(out[idx].val)
                if gl_match:
                    pre = out[idx].val[: gl_match.start()].strip()
                    out = out[:idx] + ([Tok("text", pre)] if pre else [])
                    while out and out[-1].kind == "text":
                        cleaned = re.sub(r"[.,]\s*$", "", out[-1].val).strip()
                        if cleaned:
                            out[-1].val = cleaned
                            break
                        out.pop()
                    break
    return out


def _split_assert_top_keyword(tokens: list[Tok], keyword: str) -> list[list[Tok]]:
    """Split assertion tokens on top-level `and` / `or` (outside parentheses), preserving clauses."""
    parts: list[list[Tok]] = []
    cur: list[Tok] = []
    depth = 0
    pat = re.compile(rf"(?:,\s*(?=\b{keyword}\b)|\b{keyword}\b)", flags=re.I) if keyword == "or" else re.compile(rf"\b{keyword}\b", flags=re.I)
    for token in tokens:
        if token.kind != "text":
            cur.append(token)
            continue
        s = token.val
        buffer: list[str] = []
        i = 0
        n = len(s)
        while i < n:
            ch = s[i]
            if ch == "(":
                depth += 1
                buffer.append(ch)
                i += 1
                continue
            if ch == ")":
                depth = max(0, depth - 1)
                buffer.append(ch)
                i += 1
                continue
            if depth == 0:
                match = re.match(rf"^(?:,\s+{keyword}\b|\b{keyword}\b)", s[i:], flags=re.I)
                if match:
                    # Do not split `zero or more` / `one or more`
                    prev_s = "".join(buffer).rstrip().lower()
                    after_s = s[i + len(match.group(0)) :].lstrip().lower()
                    if keyword == "or" and (prev_s.endswith("zero") or prev_s.endswith("one") or after_s.startswith("more")):
                        buffer.append(match.group(0))
                        i += len(match.group(0))
                        continue
                    left = "".join(buffer).strip().rstrip(",").strip()
                    if left:
                        cur.append(Tok("text", left))
                    if cur:
                        parts.append(cur)
                        cur = []
                    buffer = []
                    i += len(match.group(0))
                    continue
            buffer.append(ch)
            i += 1
        remaining = "".join(buffer).strip()
        if remaining:
            cur.append(Tok("text", remaining))
    if cur:
        parts.append(cur)
    return parts


def _split_assert_comma_list(tokens: list[Tok]) -> list[list[Tok]]:
    """Split comma-separated alternatives inside a coordinated `or`-list (e.g. `is A, B, or C`)."""
    parts: list[list[Tok]] = []
    cur: list[Tok] = []
    depth = 0
    for token in tokens:
        if token.kind != "text":
            cur.append(token)
            continue
        s = token.val
        buffer: list[str] = []
        for ch in s:
            if ch == "(":
                depth += 1
                buffer.append(ch)
            elif ch == ")":
                depth = max(0, depth - 1)
                buffer.append(ch)
            elif ch == "," and depth == 0:
                left = "".join(buffer).strip()
                if left:
                    cur.append(Tok("text", left))
                if cur:
                    parts.append(cur)
                    cur = []
                buffer = []
            else:
                buffer.append(ch)
        remaining = "".join(buffer).strip()
        if remaining:
            cur.append(Tok("text", remaining))
    if cur:
        parts.append(cur)
    return parts


def _assert_has_verb(tokens: list[Tok]) -> bool:
    text = " ".join(token.val.lower() for token in tokens if token.kind == "text")
    return bool(re.search(r"\b(?:is|are|does|has|have|includes|equals|contains)\b", text))


def _assert_extract_subject_prefix(tokens: list[Tok]) -> tuple[list[Tok], str]:
    """Return `(subject_toks, verb_str)` before the first copula `is [not]` in an assertion clause."""
    subject: list[Tok] = []
    for token in tokens:
        if token.kind == "text":
            match = re.search(r"\b(is\s+not|is)\b", token.val, flags=re.I)
            if match:
                pre = token.val[: match.start()].strip()
                if pre:
                    subject.append(Tok("text", pre))
                return subject, match.group(1).lower()
        subject.append(token)
    return [], ""


def compile_assert_prop(
    tokens: list[Tok],
    env: dict[str, str],
    expr_compiler: ExprCompiler,
    registry: SymbolRegistry,
    line: int,
    source: str,
) -> AssertInfo:
    """Compile an `Assert:` proposition into a Lean 4 `Prop` (fail-closed on unrecognized prose)."""
    tokens = _strip_assert_tokens(tokens)
    if not tokens:
        raise CompileError("Empty `Assert:` statement.", source=source, line=line)

    text_lower = " ".join(token.val.lower() for token in tokens if token.kind == "text").strip()
    full_low = " ".join(token.val.lower() for token in tokens if token.kind in ("text", "ref")).strip()

    # 1. Implication: `If <cond1>, then <cond2>`
    if tokens[0].kind == "text" and re.match(r"^if\b", tokens[0].val.strip(), flags=re.I) and re.search(r"\bthen\b", text_lower):
        # Strip leading `If`
        stripped = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
        stripped[0].val = re.sub(r"^if\b\s*", "", stripped[0].val.strip(), flags=re.I)
        if not stripped[0].val:
            stripped.pop(0)
        ante_tokens = ExprCompiler._tokens_before_regex(stripped, r",?\s*\bthen\b")
        cons_tokens = ExprCompiler._tokens_after_regex(stripped, r",?\s*\bthen\b")
        if ante_tokens and cons_tokens:
            ante = compile_assert_prop(ante_tokens, env, expr_compiler, registry, line, source)
            cons = compile_assert_prop(cons_tokens, env, expr_compiler, registry, line, source)
            return AssertInfo(prop=f"({ante.prop}) → ({cons.prop})", kind="prop", meta={"clauses": [ante, cons]})

    # 2. Top-level `and` conjunction (only when not inside `If ... then ...`)
    and_parts = _split_assert_top_keyword(tokens, "and")
    if len(and_parts) >= 2:
        sub_infos = [compile_assert_prop(part, env, expr_compiler, registry, line, source) for part in and_parts]
        return AssertInfo(
            prop=" ∧ ".join(f"({split_idx.prop})" if "→" in split_idx.prop or "∨" in split_idx.prop else split_idx.prop for split_idx in sub_infos),
            kind="and",
            meta={"clauses": sub_infos},
        )

    # 3. Top-level `or` disjunction (supporting shared subject & comma-separated `or`-lists)
    or_raw_parts = _split_assert_top_keyword(tokens, "or")
    if len(or_raw_parts) >= 2:
        expanded: list[list[Tok]] = []
        for index_part, part in enumerate(or_raw_parts):
            comma_subs = _split_assert_comma_list(part)
            if len(comma_subs) > 1 and (index_part > 0 or not _assert_has_verb(comma_subs[1])):
                expanded.extend(comma_subs)
            else:
                expanded.append(part)
        # Propagate subject/verb to elliptical continuations (`is B`, `C`)
        prev_subject: list[Tok] = []
        prev_verb = "is"
        all_elliptical_after_first = len(expanded) >= 2 and all(not _assert_has_verb(clause) for clause in expanded[1:])
        norm_clauses: list[list[Tok]] = []
        for clause in expanded:
            clause_text = " ".join(token.val.lower() for token in clause if token.kind == "text").strip()
            clause_first_text = clause[0].val.strip().lower() if clause and clause[0].kind == "text" else ""
            if _assert_has_verb(clause):
                if re.match(r"^(?:is\s+not|is)\b", clause_first_text) and prev_subject:
                    norm_clauses.append(list(prev_subject) + clause)
                    prev_verb = "is not" if re.match(r"^is\s+not\b", clause_first_text) else "is"
                else:
                    s_tokens, v_str = _assert_extract_subject_prefix(clause)
                    if s_tokens:
                        prev_subject = s_tokens
                        prev_verb = "is" if ("not given" in clause_text) else (v_str or "is")
                    norm_clauses.append(clause)
            elif prev_subject:
                norm_clauses.append(list(prev_subject) + [Tok("text", prev_verb)] + clause)
            else:
                norm_clauses.append(clause)
        sub_infos = [compile_assert_prop(clause, env, expr_compiler, registry, line, source) for clause in norm_clauses]
        if all_elliptical_after_first and prev_verb == "is not":
            return AssertInfo(
                prop=" ∧ ".join(f"({split_idx.prop})" if "→" in split_idx.prop or "∨" in split_idx.prop else split_idx.prop for split_idx in sub_infos),
                kind="and",
                meta={"clauses": sub_infos},
            )
        return AssertInfo(
            prop=" ∨ ".join(f"({split_idx.prop})" if "→" in split_idx.prop or "∧" in split_idx.prop else split_idx.prop for split_idx in sub_infos),
            kind="or",
            meta={"clauses": sub_infos},
        )

    # 4. Universal item/byte/code-point set check: `All <items|bytes|code points> in <var> are <set-ref>`
    if re.match(r"^all\s+(?:bytes|code\s+points|items|characters)\s+in\b", full_low) and re.search(r"\bare\b", text_lower):
        v_token = next((token for token in tokens if token.kind == "var"), None)
        after_are = ExprCompiler._tokens_after_regex(tokens, r"\bare\b")
        ref_token = next((token for token in after_are if token.kind == "ref"), None)
        if v_token is not None and ref_token is not None:
            pred_symbol = registry.resolve_token(ref_token, line, required=True)
            assert pred_symbol is not None
            var_expr = expr_compiler._var_expr(v_token.val, env)
            v_type = expr_compiler._var_type(v_token.val, env)
            pred_fn = expr_compiler._function_name_for(pred_symbol)
            var_refined = registry.find_refined_type(v_type)
            if v_type == "String":
                seq_expr = f"{var_expr}.toList"
            elif var_refined is not None and (var_refined.refined_base or "String") == "String":
                seq_expr = f"{var_expr}.val.toList"
            elif seq_like_elem_type(v_type, registry) is not None:
                seq_expr = f"(Bikeshed2Lean.SeqLike.toList {var_expr})"
            else:
                seq_expr = var_expr
            return AssertInfo(prop=f"{seq_expr}.all {pred_fn} = true", kind="all_set", meta={"var": v_token.val, "pred_sym": pred_symbol})

    # 5. Closed `set-family` inclusion: `<var> includes all non-<set-ref>`
    if re.search(r"\bincludes\s+all\s+non-", full_low):
        v_token = next((token for token in tokens if token.kind == "var"), None)
        after_non = ExprCompiler._tokens_after_regex(tokens, r"\bnon-")
        ref_token = next((token for token in after_non if token.kind == "ref"), None)
        if v_token is not None and ref_token is not None:
            var_expr = expr_compiler._var_expr(v_token.val, env)
            v_type = expr_compiler._var_type(v_token.val, env)
            fam_symbol = registry.find_by_type_name(v_type)
            pred_symbol = registry.resolve_token(ref_token, line, required=True)
            assert pred_symbol is not None
            if fam_symbol is None or fam_symbol.kind != "set-family":
                raise CompileError(
                    f"`Assert: ... includes all non-...` requires a closed `set-family` variable (got '{v_token.val} : {v_type}').",
                    source=source,
                    line=line,
                )
            pred_fn = expr_compiler._function_name_for(pred_symbol)
            return AssertInfo(
                prop=f"∀ char : Char, !({pred_fn} char) = true → {var_expr}.contains char = true",
                kind="set_family_excl",
                meta={"var": v_token.val, "var_expr": var_expr, "fam_sym": fam_symbol, "pred_sym": pred_symbol},
            )

    # 6. `<lhs> does not have [a(n)] <pred-ref>` / `<lhs> has [a(n)] <pred-ref>`
    has_match = re.search(r"\b(does\s+not\s+have|has)\b", text_lower)
    if has_match:
        negated = "not" in has_match.group(1)
        lhs_tokens = ExprCompiler._tokens_before_regex(tokens, r"\b(?:does\s+not\s+have|has)\b")
        rhs_tokens = ExprCompiler._tokens_after_regex(tokens, r"\b(?:does\s+not\s+have|has)\b")
        ref_token = next((token for token in rhs_tokens if token.kind == "ref"), None)
        if lhs_tokens and ref_token is not None:
            pred_symbol = registry.resolve_token(ref_token, line, required=False)
            if pred_symbol is not None and pred_symbol.kind in ("predicate", "alias", "set"):
                lhs_expr = expr_compiler.compile_expr(lhs_tokens, env, line)
                lhs_type = expr_compiler._infer_tokens_type(lhs_tokens, env, line)
                arg_expr = f"({lhs_expr}.getD default)" if lhs_type.startswith("Option ") else lhs_expr
                pred_fn = expr_compiler._function_name_for(pred_symbol)
                want = "false" if negated else "true"
                return AssertInfo(
                    prop=f"{pred_fn} {arg_expr} = {want}",
                    kind="struct_sum_pred",
                    meta={"expr": arg_expr, "pred_sym": pred_symbol, "positive": not negated},
                )

    # 6b. Structural equality (`<lhs> equals <rhs>`, `<lhs> does not equal <rhs>`, `<lhs> is [not] equal to <rhs>`)
    cmp_tokens = expr_compiler._coalesce_comparison_tokens(tokens, line)
    cmp_text = " ".join(token.val.lower() for token in cmp_tokens if token.kind == "text")
    equiv_match = re.search(r"\b(is\s+not\s+equal\s+to|is\s+equal\s+to|does\s+not\s+equal|do\s+not\s+equal|equals)\b", cmp_text)
    if equiv_match:
        negated_eq = "not" in equiv_match.group(1)
        lhs_tokens_expr = ExprCompiler._tokens_before_regex(cmp_tokens, r"\b(?:is\s+not\s+equal\s+to|is\s+equal\s+to|does\s+not\s+equal|do\s+not\s+equal|equals)\b")
        rhs_tokens_expr = ExprCompiler._tokens_after_regex(cmp_tokens, r"\b(?:is\s+not\s+equal\s+to|is\s+equal\s+to|does\s+not\s+equal|do\s+not\s+equal|equals)\b")
        if lhs_tokens_expr and rhs_tokens_expr:
            lhs_expr = expr_compiler.compile_expr(lhs_tokens_expr, env, line)
            rhs_expr = expr_compiler.compile_expr(rhs_tokens_expr, env, line)
            want_eq = "false" if negated_eq else "true"
            return AssertInfo(prop=f"({lhs_expr} == {rhs_expr}) = {want_eq}", kind="prop")

    # 7. Copula `<lhs> is [not] [identical to] <rhs>`
    copula_match = re.search(r"\b(is\s+not\s+identical\s+to|is\s+identical\s+to|is\s+not|is)\b", cmp_text)
    if copula_match:
        negated = "not" in copula_match.group(1)
        lhs_tokens = ExprCompiler._tokens_before_regex(cmp_tokens, r"\b(?:is\s+not\s+identical\s+to|is\s+identical\s+to|is\s+not|is)\b")
        rhs_tokens = ExprCompiler._tokens_after_regex(cmp_tokens, r"\b(?:is\s+not\s+identical\s+to|is\s+identical\s+to|is\s+not|is)\b")
        if lhs_tokens and rhs_tokens:
            lhs_expr = expr_compiler.compile_expr(lhs_tokens, env, line)
            lhs_type = expr_compiler._infer_tokens_type(lhs_tokens, env, line)
            rhs_text = " ".join(token.val.lower() for token in rhs_tokens if token.kind == "text").strip()
            rhs_full = " ".join(token.val.lower() for token in rhs_tokens if token.kind in ("text", "ref")).strip()
            rhs_refs = [token for token in rhs_tokens if token.kind == "ref"]

            # 7a. `is [not] given` / `is [not] null` / `is [not] non-null`
            if rhs_text in ("given", "null", "non-null"):
                if rhs_text in ("given", "non-null"):
                    return AssertInfo(prop=f"{lhs_expr} = none" if negated else f"{lhs_expr}.isSome = true", kind="prop")
                return AssertInfo(prop=f"{lhs_expr}.isSome = true" if negated else f"{lhs_expr} = none", kind="prop")

            # 7b. `is [not] the empty string`
            if re.match(r"^(?:the\s+)?empty\s+string$", rhs_full):
                lhs_ref = registry.find_refined_type(lhs_type)
                cmp_lhs = f"{lhs_expr}.val" if (lhs_ref is not None and (lhs_ref.refined_base or "String") == "String") else lhs_expr
                want = "false" if negated else "true"
                return AssertInfo(
                    prop=f'Bikeshed2Lean.isIdentical ({cmp_lhs}) ("") = {want}',
                    kind="nonempty" if negated else "prop",
                    meta={"expr": lhs_expr},
                )

            # 7c. Sum-type variant or list check (`is [not] a <variant>`, `is [not] a list`)
            sum_symbol = registry.find_sum_type(lhs_type)
            if sum_symbol is not None and sum_symbol.ctors:
                matched_ctor: CtorSpec | None = None
                for rhs_ref_token in rhs_refs:
                    resolved_symbol = registry.resolve_token(rhs_ref_token, line, required=False)
                    if resolved_symbol is not None and resolved_symbol.member_of == sum_symbol.local_name and resolved_symbol.ctor:
                        matched_ctor = next((ctor for ctor in sum_symbol.ctors if ctor.ctor == resolved_symbol.ctor), None)
                        break
                    if (rhs_ref_token.lt or rhs_ref_token.val).lower().strip() == "list" or (resolved_symbol is not None and resolved_symbol.lean_name == "List"):
                        matched_ctor = next((ctor for ctor in sum_symbol.ctors if ctor.is_list), None)
                        break
                if matched_ctor is None and re.search(r"\blist\b", rhs_full):
                    matched_ctor = next((ctor for ctor in sum_symbol.ctors if ctor.is_list), None)
                if matched_ctor is not None:
                    cap = matched_ctor.ctor[0].upper() + matched_ctor.ctor[1:]
                    want = "false" if negated else "true"
                    return AssertInfo(
                        prop=f"{sum_symbol.local_name}.is{cap} {lhs_expr} = {want}",
                        kind="sum_variant",
                        meta={"expr": lhs_expr, "sum_sym": sum_symbol, "ctor": matched_ctor.ctor, "positive": not negated},
                    )

            # 7d. Single ref predicate / refinement type / enum ctor
            if len(rhs_refs) == 1 and not any(token.kind in ("var", "code", "cp", "byte") for token in rhs_tokens):
                ref_symbol = registry.resolve_token(rhs_refs[0], line, required=False)
                if ref_symbol is not None:
                    # Enum / set-family constructor equality (`mode is alpha`, `set is foo-set`, `override is init state`)
                    lhs_base_type = lhs_type[len("Option ") :].strip() if lhs_type.startswith("Option ") else lhs_type
                    if ref_symbol.ctor is not None and ref_symbol.member_of and (
                        not lhs_base_type or lhs_base_type.split(".")[-1] == ref_symbol.member_of.split(".")[-1]
                    ):
                        rhs_ctor = f"{ref_symbol.member_of}.{ref_symbol.ctor}"
                        if lhs_type.startswith("Option "):
                            rhs_ctor = f"some {rhs_ctor}"
                        want = "false" if negated else "true"
                        return AssertInfo(
                            prop=f"Bikeshed2Lean.isIdentical ({lhs_expr}) ({rhs_ctor}) = {want}",
                            kind="prop",
                        )
                    if ref_symbol.kind in ("set", "predicate", "lookup-table", "alias"):
                        pred_fn = expr_compiler._function_name_for(ref_symbol)
                        want = "false" if negated else "true"
                        arg_expr = lhs_expr
                        if lhs_type.startswith("Option "):
                            arg_expr = f"({lhs_expr}.getD default)"
                        kind_out = "refined" if (not negated and ref_symbol.refined_type) else "prop"
                        return AssertInfo(
                            prop=f"{pred_fn} {arg_expr} = {want}",
                            kind=kind_out,
                            meta={"expr": lhs_expr, "ref_sym": ref_symbol} if kind_out == "refined" else {},
                        )

            # 7e. General identity: keep structural `= none` / `≠ none`, and emit `Bikeshed2Lean.isIdentical` otherwise
            rhs_expr = expr_compiler.compile_expr(rhs_tokens, env, line)
            lhs_ref = registry.find_refined_type(lhs_type)
            cmp_lhs = lhs_expr
            if lhs_ref is not None and (lhs_ref.refined_base or "String") == "String" and rhs_expr.startswith('"'):
                cmp_lhs = f"{lhs_expr}.val"
            elif lhs_type.startswith("Option ") and rhs_expr != "none" and not rhs_expr.startswith("some ") and not rhs_expr.startswith("(some "):
                rhs_expr = f"some ({rhs_expr})"
            if rhs_expr == "none":
                op = "≠" if negated else "="
                return AssertInfo(prop=f"{cmp_lhs} {op} {rhs_expr}", kind="prop")
            want = "false" if negated else "true"
            return AssertInfo(prop=f"Bikeshed2Lean.isIdentical ({cmp_lhs}) ({rhs_expr}) = {want}", kind="prop")

    # 8. Fail-closed fallback: compile as boolean condition via ExprCompiler
    bcond = expr_compiler.compile_condition_tokens(tokens, env, line)
    return AssertInfo(prop=f"({bcond}) = true", kind="prop")


def _extract_dite_refinements(
    cond: Any,
    env: dict[str, str],
    expr_compiler: ExprCompiler,
    registry: SymbolRegistry,
    line: int,
) -> tuple[bool, dict[str, Any]]:
    """Inspect a branch condition to see whether `if h : ...` yields useful refinement/non-empty/sum facts."""
    if not isinstance(cond, tuple) or len(cond) != 2 or cond[0] != "raw":
        return False, {}
    tokens: list[Tok] = cond[1]
    text_lower = " ".join(token.val.lower() for token in tokens if token.kind == "text").strip()
    full_low = " ".join(token.val.lower() for token in tokens if token.kind in ("text", "ref")).strip()

    # Pattern A: `<var> is [not] in <set-family-var>` when `_set_excludes_non_pred_<set_e>` is active
    if " in " in f" {text_lower} " and any(token.kind == "var" for token in tokens):
        var_names = [token.val for token in tokens if token.kind == "var"]
        if len(var_names) == 2:
            item_expr = expr_compiler._var_expr(var_names[0], env)
            set_expr = expr_compiler._var_expr(var_names[1], env)
            excl_key = f"_set_excludes_non_pred_{set_expr}"
            if excl_key in env:
                negated = bool(re.search(r"\bnot\s+in\b", text_lower))
                return True, {"kind": "set_excl", "item_e": item_expr, "set_e": set_expr, "neg": negated}

    # Pattern B: `<lhs> is [not] the empty string` or `<lhs> is [not] ""`
    if not re.search(r"\b(?:and|or)\b", text_lower) and (
        re.search(r"\bis(?:\s+not)?\s+(?:the\s+)?empty\s+string\b", full_low)
        or (len(tokens) >= 2 and any(token.kind == "code" and token.val == "" for token in tokens))
    ):
        lhs_tokens = ExprCompiler._tokens_before_regex(tokens, r"\bis(?:\s+not)?\b")
        if lhs_tokens:
            lhs_expr = expr_compiler.compile_expr(lhs_tokens, env, line)
            negated = bool(re.search(r"\bis\s+not\b", text_lower))
            return True, {"kind": "empty_str", "lhs_e": lhs_expr, "neg": negated}

    # Pattern C: `<lhs> is [not] a(n) <refined-type-pred>` (e.g. `domain is an ASCII string`)
    copula_match = None if re.search(r"\b(?:and|or)\b", text_lower) else re.search(r"\b(is\s+not|is)\b", text_lower)
    if copula_match:
        negated = "not" in copula_match.group(1)
        lhs_tokens = ExprCompiler._tokens_before_regex(tokens, r"\b(?:is\s+not|is)\b")
        rhs_tokens = ExprCompiler._tokens_after_regex(tokens, r"\b(?:is\s+not|is)\b")
        rhs_refs = [token for token in rhs_tokens if token.kind == "ref"]
        if lhs_tokens and len(rhs_refs) == 1 and not any(token.kind in ("var", "code", "cp", "byte") for token in rhs_tokens):
            ref_symbol = registry.resolve_token(rhs_refs[0], line, required=False)
            if ref_symbol is not None and ref_symbol.refined_type:
                lhs_expr = expr_compiler.compile_expr(lhs_tokens, env, line)
                return True, {"kind": "refined", "lhs_e": lhs_expr, "ref_sym": ref_symbol, "neg": negated}
            if ref_symbol is not None and ref_symbol.kind in ("predicate", "alias") and ref_symbol.value_type == "String":
                lhs_type = expr_compiler._infer_tokens_type(lhs_tokens, env, line)
                if (
                    lhs_type
                    and lhs_type != "String"
                    and registry.find_refined_type(lhs_type) is None
                    and registry.find_wrapper_type(lhs_type) is None
                ):
                    lhs_expr = expr_compiler.compile_expr(lhs_tokens, env, line)
                    return False, {"kind": "narrow_value_type", "lhs_e": lhs_expr, "value_type": "String", "neg": negated}
            if ref_symbol is not None and ref_symbol.kind == "sum" and ref_symbol.member_of and ref_symbol.ctor:
                return True, {"kind": "sum_test"}

    # Pattern C2: trailing unary predicate `<lhs> [not|does not] <pred-ref>` with `value_type == "String"`
    if not re.search(r"\b(?:and|or)\b", text_lower) and len(tokens) >= 2 and tokens[-1].kind == "ref":
        ref_symbol = registry.resolve_token(tokens[-1], line, required=False)
        if ref_symbol is not None and ref_symbol.kind in ("predicate", "alias") and ref_symbol.value_type == "String" and not ref_symbol.refined_type:
            lhs_tokens = list(tokens[:-1])
            negated = False
            if lhs_tokens and lhs_tokens[-1].kind == "text":
                strip_match = re.search(
                    r"\b(?:is\s+not(?:\s+(?:an?|the))?|are\s+not(?:\s+(?:an?|the))?|does\s+not|do\s+not|not|is(?:\s+(?:an?|the))?|are(?:\s+(?:an?|the))?)\s*$",
                    lhs_tokens[-1].val,
                    flags=re.I,
                )
                if strip_match:
                    if re.search(r"\bnot\b", strip_match.group(0), flags=re.I):
                        negated = True
                    remaining = lhs_tokens[-1].val[: strip_match.start()].strip()
                    lhs_tokens = lhs_tokens[:-1] + ([Tok("text", remaining)] if remaining else [])
            if lhs_tokens:
                lhs_type = expr_compiler._infer_tokens_type(lhs_tokens, env, line)
                if (
                    lhs_type
                    and lhs_type != "String"
                    and registry.find_refined_type(lhs_type) is None
                    and registry.find_wrapper_type(lhs_type) is None
                ):
                    lhs_expr = expr_compiler.compile_expr(lhs_tokens, env, line)
                    return False, {"kind": "narrow_value_type", "lhs_e": lhs_expr, "value_type": "String", "neg": negated}

    # Pattern D: `<lhs> has / does not have <pred-ref>` (e.g. `rec has a tagged variant`)
    if re.search(r"\b(?:does\s+not\s+have|has)\b", text_lower) and any(token.kind == "ref" for token in tokens):
        return True, {"kind": "sum_test"}

    return False, {}


def _coerce_rhs_to_type(
    rhs_expr: str,
    expr_tokens: list[Tok],
    target_type: str,
    env: dict[str, str],
    expr_compiler: ExprCompiler,
    line: int,
) -> str:
    """Coerce a compiled Lean expression `rhs_e` to match a declared/field `target_ty`."""
    if not target_type:
        return rhs_expr
    src_type = expr_compiler._infer_tokens_type(expr_tokens, env, line)
    if target_type == "String":
        src_ref = expr_compiler.registry.find_refined_type(src_type) if src_type else None
        if src_ref is not None and (src_ref.refined_base or "String") == "String":
            return f"({rhs_expr}).val"
        if list_elem_type(src_type, expr_compiler.registry) == "Char":
            return f"(String.ofList {rhs_expr})"
        coerced, _ = expr_compiler._coerce_narrowed_string_like(rhs_expr, src_type, "String", env)
        return coerced
    if list_elem_type(target_type, expr_compiler.registry) == "Char":
        if src_type == "String":
            return f"({rhs_expr}.toList)"
        src_ref = expr_compiler.registry.find_refined_type(src_type) if src_type else None
        if src_ref is not None and (src_ref.refined_base or "String") == "String":
            return f"({rhs_expr}.val.toList)"
    if target_type == src_type:
        return rhs_expr

    # Sum type target: coerce `« »` (`[]`) to `.list []`
    sum_symbol = expr_compiler.registry.find_sum_type(target_type)
    if sum_symbol is not None and rhs_expr == "[]":
        list_ctor = next((ctor for ctor in (sum_symbol.ctors or []) if ctor.is_list), None)
        if list_ctor is not None:
            return f".{list_ctor.ctor} []"

    # Refinement type target over `String`.
    # Emit `rfl` (not `by decide`) on concrete literals so Lean 4.36 `module` `@[expose]`
    # does not lift a nested `_proof_N` inside `let`-bound record-update chains.
    dst_ref = expr_compiler.registry.find_refined_type(target_type)
    if dst_ref is not None and (dst_ref.refined_base or "String") == "String":
        if rhs_expr.startswith('"') and rhs_expr.endswith('"'):
            return f"⟨{rhs_expr}, rfl⟩"
        if rhs_expr == "StringLike.empty":
            return '⟨"", rfl⟩'
        h_ref = env.get(f"_refined_hyp_{rhs_expr}")
        if h_ref:
            return f"⟨{rhs_expr}, {h_ref}⟩"
        src_ref = expr_compiler.registry.find_refined_type(src_type)
        if src_ref is not None:
            return expr_compiler._maybe_widen_refinement(rhs_expr, src_type, target_type)
        return rhs_expr

    # Non-empty wrapper struct target (inferred from refined-type prose)
    dst_wrap = expr_compiler.registry.find_wrapper_type(target_type)
    if dst_wrap is not None:
        wname = expr_compiler.registry.ref_for_lean(dst_wrap)
        if rhs_expr.startswith(f"{wname}.mk") or rhs_expr.startswith(f"({wname}.mk"):
            return rhs_expr
        if rhs_expr.startswith('"') and rhs_expr.endswith('"'):
            if dst_wrap.refined_base and expr_compiler.registry.find_refined_type(dst_wrap.refined_base) is not None:
                return f"({wname}.mk ⟨{rhs_expr}, rfl⟩ (by decide))"
            return f"({wname}.mk {rhs_expr} (by decide))"
        if dst_wrap.refined_base and (
            src_type.split(".")[-1] == dst_wrap.refined_base.split(".")[-1] or expr_compiler.registry.find_refined_type(src_type) is not None
        ):
            nonempty_hyp = env.get(f"_nonempty_hyp_{rhs_expr}")
            if nonempty_hyp:
                return f"({wname}.mk {rhs_expr} {nonempty_hyp})"
            return f"({wname}.mk {rhs_expr} (by simp_all))"

    if target_type.startswith("Option "):
        inner = target_type[len("Option ") :].strip()
        if rhs_expr == "none" or rhs_expr.startswith("some ") or rhs_expr.startswith("(some ") or ".find?" in rhs_expr or rhs_expr.endswith("]?)") or rhs_expr.endswith(".value"):
            return rhs_expr
        if src_type.startswith("Option "):
            return rhs_expr
        # Handle inline conditional `(if cond then none else val)` -> wrap non-`none` branch
        if_none_match = re.match(r"^\(if\s+(.+?)\s+then\s+none\s+else\s+(.+)\)$", rhs_expr)
        if if_none_match:
            cond_s, else_s = if_none_match.group(1), if_none_match.group(2)
            inner_of_nat = uint_of_nat(inner)
            if inner_of_nat is not None and not else_s.startswith("some ") and not else_s.startswith("(some "):
                else_s = f"(some ({inner_of_nat} {expr_compiler._atom_arg(else_s)}))"
            elif not else_s.startswith("some ") and not else_s.startswith("(some "):
                else_s = f"(some ({else_s}))"
            return f"(if {cond_s} then none else {else_s})"
        inner_ref = expr_compiler.registry.find_refined_type(inner)
        if inner_ref is not None and (inner_ref.refined_base or "String") == "String":
            if rhs_expr.startswith('"') and rhs_expr.endswith('"'):
                return f"(some ⟨{rhs_expr}, rfl⟩)"
            h_ref = env.get(f"_refined_hyp_{rhs_expr}")
            if h_ref:
                return f"(some ⟨{rhs_expr}, {h_ref}⟩)"
        inner_of_nat = uint_of_nat(inner)
        if inner_of_nat is not None and src_type in ("Nat", ""):
            return f"(some ({inner_of_nat} {expr_compiler._atom_arg(rhs_expr)}))"
        if src_type or rhs_expr.startswith('"') or rhs_expr.startswith("'") or rhs_expr.isdigit() or rhs_expr.startswith("String."):
            return f"(some ({rhs_expr}))"
        return rhs_expr
    target_of_nat = uint_of_nat(target_type)
    if target_of_nat is not None and src_type in ("Nat", "Option Nat", ""):
        if len(expr_tokens) == 1 and expr_tokens[0].kind == "byte":
            return rhs_expr
        base = f"({rhs_expr}.getD 0)" if src_type == "Option Nat" else expr_compiler._atom_arg(rhs_expr)
        return f"({target_of_nat} {base})"
    if src_type.startswith("Option ") and not target_type.startswith("Option "):
        if target_type == "String":
            return f"({rhs_expr}.getD \"\")"
        if target_type == "Nat":
            return f"({rhs_expr}.getD 0)"
        if target_type == "Char":
            return f"({rhs_expr}.getD '\\x00')"
        return f"({rhs_expr}.getD default)"
    if rhs_expr == "[]" and seq_like_elem_type(target_type, expr_compiler.registry) is not None:
        return f"(Bikeshed2Lean.SeqLike.empty : {target_type})"
    if seq_like_elem_type(target_type, expr_compiler.registry) is not None and list_elem_type(src_type, expr_compiler.registry) is not None:
        return f"(Bikeshed2Lean.SeqLike.ofList {expr_compiler._atom_arg(rhs_expr)})"
    if list_elem_type(target_type, expr_compiler.registry) is not None and seq_like_elem_type(src_type, expr_compiler.registry) is not None:
        return f"(Bikeshed2Lean.SeqLike.toList {expr_compiler._atom_arg(rhs_expr)})"
    if rhs_expr == "[]" and not target_type.startswith("List ") and target_type != "List":
        return f"({{}} : {target_type})"
    return rhs_expr


def _split_top_vars(
    stmts: list[Stmt],
    registry: SymbolRegistry | None = None,
    *,
    state_struct_var: str | None = None,
    state_struct_type: str | None = None,
) -> set[str]:
    """Collect all variable names mutated across a statement block (for loop/if SSA state)."""
    muts: set[str] = set()
    for stmt in stmts:
        k = stmt.kind
        if k in ("set", "append", "prepend", "inc", "dec", "empty_list", "replace_at", "remove_first", "remove_last", "remove_trim", "remove_all"):
            target = stmt.data.get("target")
            if isinstance(target, str):
                muts.add(target)
            elif isinstance(target, list):
                if registry is not None:
                    slot = _resolve_this_slot(target, registry, stmt.line)
                    if slot is not None:
                        muts.add(slot[0])
                    elif state_struct_var and state_struct_type and len(target) == 1 and target[0].kind == "ref":
                        field_symbol = registry.resolve_token(target[0], stmt.line, required=False)
                        if field_symbol is not None and field_symbol.field_name and field_symbol.member_of and field_symbol.member_of.split(".")[-1] == state_struct_type.split(".")[-1]:
                            muts.add(state_struct_var)
                for token in target:
                    if isinstance(token, Tok) and token.kind == "var":
                        muts.add(token.val)
                        break
            if k == "set":
                _collect_expr_muts(stmt.data.get("expr", []), registry, muts)
        elif k == "swap":
            for side in ("a", "b"):
                for token in stmt.data.get(side, []):
                    if isinstance(token, Tok) and token.kind == "var":
                        muts.add(token.val)
                        break
        elif k == "call_stmt":
            symbol: Symbol = stmt.data["sym"]
            tokens: list[Tok] = stmt.data["toks"]
            var_names = [token.val for token in tokens if token.kind == "var"]
            if symbol.effect == "mut-pos" and var_names:
                muts.add(var_names[-1])
            elif var_names:
                # If `to <target>` appears at the tail of the call (e.g. `<op> <val> to <target>`), mutate `<target>`
                after_to = _tokens_after_last_to(tokens[1:])
                to_vs = [token.val for token in after_to if token.kind == "var"] if after_to else []
                if len(to_vs) == 1:
                    muts.add(to_vs[0])
                elif symbol.effect == "mut-self":
                    muts.add(var_names[0])
                elif symbol.kind == "state-machine" or symbol.effect == "state-machine":
                    muts.update(var_names)
                elif len(split_product_type(symbol.return_type or "")) >= 2:
                    muts.update(var_names)
                else:
                    muts.add(var_names[0])
            elif registry is not None:
                for token_idx in range(len(tokens)):
                    slot_hit = _resolve_this_slot(tokens[token_idx:], registry, stmt.line)
                    if slot_hit is not None:
                        muts.add(slot_hit[0])
                        break
        elif k == "let":
            _collect_expr_muts(stmt.data.get("expr", []), registry, muts)
        elif k == "if":
            muts |= _split_top_vars(stmt.data["then"], registry, state_struct_var=state_struct_var, state_struct_type=state_struct_type)
            muts |= _split_top_vars(stmt.data["else"], registry, state_struct_var=state_struct_var, state_struct_type=state_struct_type)
        elif k == "switch":
            for arm in stmt.data["arms"]:
                muts |= _split_top_vars(arm["body"], registry, state_struct_var=state_struct_var, state_struct_type=state_struct_type)
        elif k == "switch_assign":
            for v in stmt.data["vars"]:
                muts.add(v)
        elif k in ("while", "foreach", "foreach_map"):
            muts |= _split_top_vars(stmt.data["body"], registry, state_struct_var=state_struct_var, state_struct_type=state_struct_type)
    return muts


def _tokens_after_last_to(tokens: list[Tok]) -> list[Tok] | None:
    """Return tokens after the last standalone `to` keyword in `toks`, or `None` if absent."""
    pat = re.compile(r"\bto\b", re.I)
    for idx in range(len(tokens) - 1, -1, -1):
        token = tokens[idx]
        if token.kind == "text":
            matched_symbol = list(pat.finditer(token.val))
            if matched_symbol:
                match = matched_symbol[-1]
                post = token.val[match.end() :].strip()
                return ([Tok("text", post)] if post else []) + tokens[idx + 1 :]
    return None


def _split_at_last_to(tokens: list[Tok]) -> tuple[list[Tok], list[Tok]] | None:
    """Split `toks` on the last standalone `to` keyword into `(before, after)`."""
    pat = re.compile(r"\bto\b", re.I)
    for idx in range(len(tokens) - 1, -1, -1):
        token = tokens[idx]
        if token.kind == "text":
            matched_symbol = list(pat.finditer(token.val))
            if matched_symbol:
                match = matched_symbol[-1]
                pre = token.val[: match.start()].strip().rstrip(",").strip()
                post = token.val[match.end() :].strip()
                lhs = tokens[:idx] + ([Tok("text", pre)] if pre else [])
                rhs = ([Tok("text", post)] if post else []) + tokens[idx + 1 :]
                return lhs, rhs
    return None


def _collect_expr_muts(expr_tokens: list[Tok], registry: SymbolRegistry | None, muts: set[str]) -> None:
    var_names = [token.val for token in expr_tokens if token.kind == "var"]
    if not var_names:
        return
    text = " ".join(token.val.lower() for token in expr_tokens if token.kind in ("text", "ref"))
    if "given" in text:
        muts.add(var_names[-1])
    if "dequeue" in text or "dequeuing" in text:
        muts.add(var_names[-1])
    if registry is not None:
        for token in expr_tokens:
            if token.kind == "ref":
                ref_symbol = registry.resolve_token(token, 0, required=False)
                if ref_symbol is not None:
                    if ref_symbol.effect == "mut-pos":
                        muts.add(var_names[-1])
                    elif ref_symbol.effect == "mut-queue" and len(var_names) >= 3:
                        muts.add(var_names[0])
                        muts.add(var_names[2])
                    elif ref_symbol.effect == "mut-self":
                        muts.add(var_names[0])
                    elif len(split_product_type(ref_symbol.return_type or "")) >= 2:
                        muts.update(var_names)


def _has_break(stmts: list[Stmt]) -> bool:
    for stmt in stmts:
        if stmt.kind == "break":
            return True
        if stmt.kind == "if" and (_has_break(stmt.data["then"]) or _has_break(stmt.data["else"])):
            return True
        if stmt.kind == "switch" and any(_has_break(arm["body"]) for arm in stmt.data["arms"]):
            return True
    return False


def _stmts_mention_var(stmts: list[Stmt], var_name: str) -> bool:
    for stmt in stmts:
        for v in stmt.data.values():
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


def _stmts_call_mut_pos(stmts: list[Stmt], registry: SymbolRegistry) -> bool:
    for stmt in stmts:
        if stmt.kind == "call_stmt" and stmt.data["sym"].effect == "mut-pos":
            return True
        if stmt.kind == "let":
            for token in stmt.data.get("expr", []):
                if token.kind == "ref":
                    resolved_symbol = registry.resolve_token(token, 0, required=False)
                    if resolved_symbol is not None and resolved_symbol.effect == "mut-pos":
                        return True
        if stmt.kind == "if" and (_stmts_call_mut_pos(stmt.data["then"], registry) or _stmts_call_mut_pos(stmt.data["else"], registry)):
            return True
        if stmt.kind in ("while", "foreach", "foreach_map") and _stmts_call_mut_pos(stmt.data["body"], registry):
            return True
    return False


def _extract_indexed_elem_from_cond(cond: Any, env: dict[str, str], expr_compiler: ExprCompiler, line: int) -> tuple[str, str] | None:
    """If a condition mentions `the (code point|code unit|byte|item) at <pos> within <seq>`, return `(lean_expr, elem_ty)`."""
    if not isinstance(cond, tuple) or len(cond) != 2:
        return None
    tag, val = cond
    if tag in ("and", "or"):
        for sub in val:
            found = _extract_indexed_elem_from_cond(sub, env, expr_compiler, line)
            if found is not None:
                return found
        return None
    if tag != "raw":
        return None
    tokens: list[Tok] = val
    full_text = " ".join(token.val.lower() for token in tokens if token.kind in ("text", "ref"))
    if "at" in full_text and "within" in full_text:
        # Find the two `<var>`s around `at <pos> within <seq>`
        after_at = ExprCompiler._tokens_after_regex(tokens, r"\bat\b")
        pos_tokens = ExprCompiler._tokens_before_regex(after_at, r"\bwithin\b")
        seq_tokens = ExprCompiler._tokens_after_regex(after_at, r"\bwithin\b")
        pos_v = next((token.val for token in pos_tokens if token.kind == "var"), None)
        seq_v = next((token.val for token in seq_tokens if token.kind == "var"), None)
        if pos_v and seq_v:
            pos_expr = expr_compiler._var_expr(pos_v, env)
            seq_expr = expr_compiler._var_expr(seq_v, env)
            seq_type = expr_compiler._var_type(seq_v, env)
            if "code unit" in full_text and seq_type == "String":
                return f"((Bikeshed2Lean.utf16CodeUnits {seq_expr})[{pos_expr}]!)", "UInt16"
            if seq_type == "String":
                return f"({seq_expr}.toList[{pos_expr}]!)", "Char"
            string_like_map = env_string_like_map(env)
            if seq_type in string_like_map and "code unit" not in full_text:
                return f"((StringLike.toChars {seq_expr})[{pos_expr}]!)", string_like_map[seq_type]
            elem_type = "UInt8" if "byte" in full_text else ("Char" if "code point" in full_text else "")
            return f"({seq_expr}[{pos_expr}]!)", elem_type
    return None


def _var_appends_code_units(var_name: str, stmts: list[Stmt]) -> bool:
    """Return True if `var_name` is appended with `code unit` (`UInt16`) elements inside `stmts`."""
    for stmt in stmts:
        if stmt.kind == "append":
            target = stmt.data.get("target", [])
            if any(isinstance(token, Tok) and token.kind == "var" and token.val == var_name for token in target):
                expr_tokens = stmt.data.get("expr", [])
                expr_text = " ".join(token.val.lower() for token in expr_tokens if token.kind in ("text", "ref"))
                if "code unit" in expr_text:
                    return True
        if stmt.kind == "if" and (_var_appends_code_units(var_name, stmt.data["then"]) or _var_appends_code_units(var_name, stmt.data["else"])):
            return True
        if stmt.kind in ("while", "foreach", "foreach_map") and _var_appends_code_units(var_name, stmt.data["body"]):
            return True
    return False


def _last_mut_pos_skip_in_stmts(stmts: list[Stmt]) -> tuple[str, str, str] | None:
    """If `stmts` ends with a void `mut-pos` call having `collect_while_skip`, return `(skip_pred, seq_var, pos_var)`."""
    if not stmts:
        return None
    last = stmts[-1]
    if last.kind != "call_stmt":
        return None
    symbol: Symbol = last.data["sym"]
    if not (symbol.effect == "mut-pos" and symbol.unit_meta and symbol.unit_meta.get("collect_while_skip")):
        return None
    var_names = [token.val for token in last.data["toks"] if token.kind == "var"]
    if len(var_names) < 2:
        return None
    return str(symbol.unit_meta["collect_while_skip"]), var_names[-2], var_names[-1]


def try_lower_collect_while(
    fn_name: str,
    params: list[ParamSpec],
    return_type: str,
    stmts: list[Stmt],
    symbol: Symbol,
    registry: SymbolRegistry,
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
    let_text = " ".join(token.val.lower() for token in s_let.data["expr"] if token.kind in ("text", "ref"))
    if "empty" not in let_text:
        return None
    ret_tokens = s_ret.data.get("expr") or []
    if not (len(ret_tokens) == 1 and ret_tokens[0].kind == "var" and ret_tokens[0].val == res_v):
        return None
    wbody: list[Stmt] = s_while.data["body"]
    if len(wbody) != 2 or wbody[0].kind != "append" or wbody[1].kind != "inc":
        return None
    if not any(isinstance(token, Tok) and token.kind == "var" and token.val == res_v for token in wbody[0].data.get("target", [])):
        return None

    exp_params = [param for param in params if not (param.implicit or param.instance)]
    if len(exp_params) < 2:
        return None
    pos_param = exp_params[-1]
    seq_param = exp_params[-2]
    string_like_map, _ = extract_text_typeclasses(params)
    if seq_param.type not in ("String", "List Char", "List UInt8") and seq_param.type not in string_like_map:
        return None

    # Extract element predicate from the `while` condition (`... and <elem> meets <cond_var> / is a <set-ref>`)
    cond = s_while.data["cond"]
    if isinstance(cond, tuple) and cond[0] == "and" and len(cond[1]) == 2:
        c1_raw, c2_raw = cond[1]
        if not (isinstance(c1_raw, tuple) and c1_raw[0] == "raw" and isinstance(c2_raw, tuple) and c2_raw[0] == "raw"):
            return None
        c1_tokens, c2_tokens = c1_raw[1], c2_raw[1]
    elif isinstance(cond, tuple) and cond[0] == "raw":
        temp_expr_compiler = ExprCompiler(registry, source)
        parts = temp_expr_compiler._split_top_conj_disj(cond[1], "and")
        if len(parts) != 2:
            return None
        c1_tokens, c2_tokens = parts[0], parts[1]
    else:
        return None
    c1_text = " ".join(token.val.lower() for token in c1_tokens if token.kind in ("text", "ref"))
    if "past the end" not in c1_text:
        return None
    c2_text = " ".join(token.val.lower() for token in c2_tokens if token.kind in ("text", "ref"))

    pred_expr: str | None = None
    fixed_pred = False
    # Case 1: predicate parameter (`meets the condition <var>` / `satisfies <var>`)
    cond_param = next((param for param in exp_params[:-2] if "→ Bool" in param.type or "-> Bool" in param.type), None)
    if cond_param is not None and any(token.kind == "var" and sanitize_ident(token.val) == cond_param.name for token in c2_tokens):
        pred_expr = cond_param.name
    else:
        # Case 2: fixed set/predicate `<ref>` in `c2_toks` (after `within <seq>`)
        after_within = ExprCompiler._tokens_after_regex(c2_tokens, r"\bwithin\b") or c2_tokens
        for token in after_within:
            if token.kind == "ref":
                resolved_symbol = registry.resolve_token(token, line, required=False)
                if resolved_symbol is not None and resolved_symbol.kind in ("set", "set-family", "predicate"):
                    pred_fn = registry.ref_for_lean(resolved_symbol)
                    negated = bool(re.search(r"\bis\s+not\b", c2_text))
                    pred_expr = f"(fun char => !({pred_fn} char))" if negated else pred_fn
                    fixed_pred = True
                    break
    if pred_expr is None:
        return None

    string_like_map, _ = extract_text_typeclasses(params)
    seq_is_sl = seq_param.type in string_like_map
    seq_list_expr = (
        f"(StringLike.toChars {seq_param.name})"
        if seq_is_sl
        else (f"{seq_param.name}.toList" if seq_param.type == "String" else seq_param.name)
    )
    binders = " ".join(param.to_lean_binder() for param in params)
    arg_names = " ".join(param.name for param in exp_params)
    full_ret = f"{return_type} × Nat" if return_type not in ("", "Unit") else "Nat"

    symbol.unit_meta = {
        "collect_while": True,
        "seq_is_string": (seq_param.type == "String"),
        "seq_is_string_like": seq_is_sl,
        **({"fixed_pred": pred_expr} if fixed_pred else {}),
    }

    out = [
        f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
        f"def {fn_name} {binders} : {full_ret} :=",
    ]
    if return_type == "String":
        out.append(f"  let collected := Bikeshed2Lean.collectWhile ({pred_expr}) {seq_list_expr} {pos_param.name}")
        out.append("  (String.ofList collected.1, collected.2)")
    elif return_type in string_like_map:
        out.append(f"  let collected := Bikeshed2Lean.collectWhile ({pred_expr}) {seq_list_expr} {pos_param.name}")
        out.append("  (StringLike.ofChars collected.1, collected.2)")
    else:
        out.append(f"  Bikeshed2Lean.collectWhile ({pred_expr}) {seq_list_expr} {pos_param.name}")
    out.append("")
    out.append(f"@[simp] theorem {fn_name}_snd {binders} :")
    out.append(f"    ({fn_name} {arg_names}).2 = (Bikeshed2Lean.collectWhile ({pred_expr}) {seq_list_expr} {pos_param.name}).2 := rfl")
    return out


def _cond_mentions_var(cond: Any, var_name: str) -> bool:
    if isinstance(cond, tuple) and len(cond) == 2:
        tag, val = cond
        if tag == "raw":
            return any(isinstance(token, Tok) and token.kind == "var" and token.val == var_name for token in val)
        if tag in ("and", "or"):
            return any(_cond_mentions_var(sub, var_name) for sub in val)
    return False


def format_def_body(header: str, body_lines: list[str], indent: str = "  ") -> list[str]:
    """Attach `Id.run do` onto the `:=` header line when present to avoid a redundant indent level."""
    if body_lines and body_lines[0] == "Id.run do":
        return [f"{header} Id.run do"] + [
            indent + (lean_line[2:] if lean_line.startswith("  ") else lean_line) for lean_line in body_lines[1:]
        ]
    return [header] + [indent + lean_line for lean_line in body_lines]


@dataclass(frozen=True)
class _DoContext:
    """Compilation context threaded through `Id.run do` and monadic `ParseM` `do` statement sequences."""

    in_for_loop: bool = False
    is_subblock: bool = False
    scope_muts: frozenset[str] = frozenset()
    active_muts: frozenset[str] = frozenset()
    term_vars: frozenset[str] = frozenset()
    in_loop_ret: str | None = None
    loop_state_vars: list[str] | None = None
    end_return_vars: list[str] | None = None
    end_subtype_proof: bool = False


class ImperativeCompiler:
    """Compiles a `list[Stmt]` AST into total Lean 4 code (`pure`, `option`, `except`, `parse`, `mut-pos`, `mut-self`, `state-machine`)."""

    def __init__(
        self,
        registry: SymbolRegistry,
        expr_compiler: ExprCompiler,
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
        self.registry = registry
        self.expr = expr_compiler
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
        self._while_rec: tuple[str, list[str], bool, str] | None = None  # (loop_fn, mut_vars, direct_ret, return_type)
        self._while_skip_invariant: tuple[str, str, str, str] | None = None  # (skip_pred, seq_list_expr, pos_var, invariant_name)
        self._while_bound_invariant: tuple[str, int, str] | None = None  # (var_name, bound, hyp_name)
        self._in_step_foreach: bool = False

    def _alloc_loop_name(self) -> str:
        """Pick a descriptive `let rec` loop name (`loop`, `innerLoop`, `nestedLoop`, numbered only on siblings)."""
        depth = self._while_depth
        count = self._while_counts.get(depth, 0) + 1
        self._while_counts[depth] = count
        base = "loop" if depth == 0 else ("innerLoop" if depth == 1 else "nestedLoop")
        return base if count == 1 else f"{base}{count}"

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
    def _branches_need_cond_proof(branch_hyp: str, lines: list[str]) -> bool:
        """Return True iff branch lines reference `branch_hyp` or run a tactic that inspects ambient hypotheses."""
        joined = "\n".join(lines)
        if re.search(rf"\b{re.escape(branch_hyp)}\b", joined):
            return True
        return bool(re.search(r"\b(?:simp_all|omega|False\.elim|dup_prop_hyps)\b", joined))

    @property
    def mut_self_returns_pair(self) -> bool:
        if self.effect != "mut-self" or not self.mut_self_var:
            return False
        return_type = self.ret_type.strip()
        stripped_type = (self.mut_self_type or "").strip()
        if not return_type or return_type == "Unit" or not stripped_type or return_type == stripped_type:
            return False
        parts = split_product_type(return_type)
        if len(parts) >= 2 and parts[-1].strip().strip("()") == stripped_type.strip("()"):
            return False
        return True

    @staticmethod
    def _strip_balanced_parens(lean_type: str) -> str:
        s = lean_type.strip()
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
    def _is_indexed_pred_type(cls, lean_type: str) -> bool:
        """Return True when `ty` is a 2-argument `(Nat → α → Bool)` index-and-item predicate type."""
        s = cls._strip_balanced_parens(lean_type)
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

    def _resolve_list_append_fn(self, symbol: Symbol | None, target_type: str, env: dict[str, str]) -> str | None:
        """Return Lean callee name if `sym` is a 2-explicit-param list algorithm and `tgt_ty` is not text or nominal `SeqLike`."""
        if symbol is None or symbol.kind != "algorithm":
            return None
        explicit_param_list = [param for param in symbol.params if not param.implicit and not param.instance and not is_proof_param(param)]
        if len(explicit_param_list) != 2:
            return None
        if target_type == "String" or is_string_like_type(target_type, env):
            return None
        target_refined = self.registry.find_refined_type(target_type) if target_type else None
        if target_refined is not None and (target_refined.refined_base or "String") == "String":
            return None
        if seq_like_elem_type(target_type, self.registry) is not None:
            return None
        return self.expr._function_name_for(symbol)

    def _compile_remove_last_rhs(self, var_expr: str, v_type: str, symbol: Symbol | None, env: dict[str, str]) -> str:
        """Compile `remove <var>'s last item` via a resolved 2-arg indexed `mut-self` removal algorithm when available."""
        if symbol is not None and symbol.kind == "algorithm" and symbol.effect == "mut-self":
            explicit_param_list = [param for param in symbol.params if not param.implicit and not param.instance and not is_proof_param(param)]
            if (
                len(explicit_param_list) == 2
                and self._is_indexed_pred_type(explicit_param_list[1].type)
                and self._resolve_list_append_fn(symbol, v_type, env) is not None
            ):
                fn = self.expr._function_name_for(symbol)
                call = f"({fn} {var_expr} (fun idx _ => idx == {var_expr}.length - 1))"
                ret_type_str = symbol.return_type.strip()
                self_type = explicit_param_list[0].type.strip()
                if "×" in ret_type_str or (ret_type_str not in ("", "Unit", self_type)):
                    return f"{call}.2"
                return call
        return f"{var_expr}.dropLast"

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
        sanitized = sanitize_ident(var_name)
        for k, v in env.items():
            if not k.startswith("_") and k != var_name and sanitize_ident(k) == sanitized:
                return v
        return env.get(var_name, sanitized)

    def _self_pair_default(self, env: dict[str, str]) -> str | None:
        """For void-fallthrough functions returning `T × List Err` or `T` where first non-context param has type `T`, return the updated self value."""
        if not self.non_ctx_params:
            return None
        first_param = self.non_ctx_params[0]
        if " × List " in self.ret_type:
            lhs_type = self.ret_type.split(" × ", 1)[0].strip()
            if first_param.type == lhs_type:
                self_expr = self._lookup_env_var(env, first_param.name)
                errs_expr = env.get("_last_errors", "[]")
                return f"({self_expr}, {errs_expr})"
        elif self.ret_type and first_param.type == self.ret_type.strip():
            return self._lookup_env_var(env, first_param.name)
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
        candidates: list[tuple[str, str]] = []
        seen: set[str] = set()
        for param in self.non_ctx_params:
            if param.name not in seen:
                candidates.append((param.name, param.type))
                seen.add(param.name)
        if self.state_struct_var and self.state_struct_var not in seen:
            candidates.append((self.state_struct_var, self.state_struct_type or env.get(f"_ty_{self.state_struct_var}", "")))
            seen.add(self.state_struct_var)
        used: set[str] = set()
        matched: list[str] = []
        for slot_type in slot_types:
            clean_stmt = slot_type.strip()
            hit: str | None = None
            for name, param_type in candidates:
                if name in used or not param_type:
                    continue
                if param_type.strip() == clean_stmt or param_type.strip().split(".")[-1] == clean_stmt.split(".")[-1]:
                    hit = name
                    break
            if hit is None:
                return None
            used.add(hit)
            matched.append(env.get(hit, sanitize_ident(hit)))
        return matched

    def _wrap_return(self, val_expr: str | None, env: dict[str, str], *, expr_tokens: list[Tok] | None = None, line: int = 0) -> str:
        ret_parts = split_product_type(self.ret_type) if self.ret_type else []
        assemble_prod = (
            val_expr is not None
            and len(ret_parts) >= 2
            and self.effect not in ("mut-pos", "state-machine", "parse")
            and not self._is_top_level_tuple_expr(val_expr, len(ret_parts))
        )
        effective_return_type = ret_parts[0] if assemble_prod else self.ret_type
        if val_expr is not None:
            if expr_tokens is not None and effective_return_type and effective_return_type not in ("Unit", ""):
                src_type_check = self.expr._infer_tokens_type(expr_tokens, env, line) or self._infer_expr_type(expr_tokens, env, None)
                if assemble_prod and src_type_check and "×" in src_type_check:
                    assemble_prod = False
                    effective_return_type = self.ret_type
                dst_ref = self.registry.find_refined_type(effective_return_type)
                if dst_ref is not None and (dst_ref.refined_base or "String") == "String":
                    src_type = src_type_check
                    if src_type.split(".")[-1] != dst_ref.refined_type:
                        src_ref = self.registry.find_refined_type(src_type)
                        base_expr = f"({val_expr}).val" if src_ref is not None else val_expr
                        all_proof = next((header_p for header_p in self.proof_params if ".all " in header_p.type), None)
                        if all_proof is not None:
                            header_p = all_proof
                            callees: list[str] = []
                            for token in expr_tokens:
                                if token.kind == "ref":
                                    cs = self.registry.resolve_token(token, line, required=False)
                                    if cs is not None and cs.spec == self.registry.current_spec and cs.kind == "algorithm":
                                        if cs.local_name not in callees:
                                            callees.append(cs.local_name)
                            pred_roots = self.registry.extract_local_pred_names(header_p.type) + [self.registry.ref_for_lean(dst_ref)]
                            _, full_preds = _refinement_simp_items(self.registry, pred_roots)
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
                                f"⟨{base_expr}, by "
                                f"simp only [{', '.join(simp_items)}] at {header_p.name} ⊢; "
                                f"rintro _ ⟨byte, byteMem, rfl⟩; "
                                f"rw [Bikeshed2Lean.char_ofNat_uint8_toNat]; "
                                f"have byteValid := {header_p.name} byte byteMem; "
                                f"simp at byteValid; omega⟩"
                            )
                        else:
                            val_expr = _coerce_rhs_to_type(val_expr, expr_tokens, effective_return_type, env, self.expr, line)
                else:
                    val_expr = _coerce_rhs_to_type(val_expr, expr_tokens, effective_return_type, env, self.expr, line)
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
            pos_expr = self._lookup_env_var(env, self.mut_pos_var)
            if val_expr is None:
                return pos_expr
            return f"({val_expr}, {pos_expr})"
        if self.effect == "mut-self":
            assert self.mut_self_var is not None
            self_expr = self._lookup_env_var(env, self.mut_self_var)
            if val_expr is not None:
                if self.mut_self_returns_pair:
                    return f"({val_expr}, {self_expr})"
                return val_expr
            return self_expr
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

    def _full_return_type(self) -> str:
        if self.effect == "option":
            ret_type_str = f"({self.ret_type})" if " " in self.ret_type else self.ret_type
            return f"Option {ret_type_str}"
        if self.effect == "except":
            err = self.error_type or "Unit"
            err_type_str = f"({err})" if " " in err else err
            ret_type_str = f"({self.ret_type})" if " " in self.ret_type else self.ret_type
            return f"Except {err_type_str} {ret_type_str}"
        if self.effect == "mut-pos":
            if self.ret_type in ("", "Unit"):
                return "Nat"
            return f"{self.ret_type} × Nat"
        if self.mut_self_returns_pair:
            assert self.mut_self_type is not None
            return_type = self.ret_type.strip()
            stripped_type = self.mut_self_type.strip()
            val_type_str = f"({return_type})" if " " in return_type else return_type
            self_type_str = f"({stripped_type})" if " " in stripped_type else stripped_type
            return f"{val_type_str} × {self_type_str}"
        return self.ret_type

    def _is_dead_none_let(self, stmt: Stmt, rest: list[Stmt]) -> str | None:
        """Return the variable name if `stmt` is an untyped `let x := none` unconditionally overwritten by an immediately following `if`/`else`."""
        vars_: list[str] = stmt.data.get("vars", [])
        var_types: dict[str, str] = stmt.data.get("var_types", {})
        if len(vars_) != 1 or var_types.get(vars_[0]):
            return None
        expr_tokens: list[Tok] = stmt.data.get("expr", [])
        text = " ".join(token.val.lower() for token in expr_tokens if token.kind in ("text", "ref")).strip(" .")
        if text not in ("null", "nothing"):
            return None
        v = vars_[0]
        if (
            rest
            and rest[0].kind == "if"
            and rest[0].data["then"]
            and rest[0].data["else"]
            and not _cond_mentions_var(rest[0].data["cond"], v)
            and self._branch_sets_var_first(rest[0].data["then"], v)
            and self._branch_sets_var_first(rest[0].data["else"], v)
        ):
            return v
        return None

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

        excluded_vars = {sanitize_ident(v) for v in exclude_vars}
        muts: set[str] = set()

        def record_let_alias(stmt: Stmt) -> None:
            var_names: list[str] = stmt.data.get("vars", [])
            if len(var_names) != 1:
                return
            var0 = sanitize_ident(var_names[0])
            expr_tokens: list[Tok] = stmt.data.get("expr", [])
            slot_alias = _resolve_this_slot(expr_tokens, self.registry, stmt.line)
            if slot_alias is not None and not slot_alias[1]:
                aliases[var0] = sanitize_ident(slot_alias[0])
            elif (
                len(expr_tokens) >= 3
                and expr_tokens[0].kind == "var"
                and expr_tokens[1].kind == "text"
                and expr_tokens[1].val.lstrip().startswith("'s")
                and expr_tokens[2].kind == "ref"
            ):
                field_symbol = self.registry.resolve_token(expr_tokens[2], stmt.line, required=False)
                if field_symbol is not None and field_symbol.field_name:
                    aliases[var0] = sanitize_ident(expr_tokens[0].val)

        def block_muts(sub: list[Stmt]) -> set[str]:
            return {
                sanitize_ident(v)
                for v in _split_top_vars(
                    sub,
                    self.registry,
                    state_struct_var=self.state_struct_var,
                    state_struct_type=self.state_struct_type,
                )
            }

        def scan(seq: list[Stmt], visible: set[str], end_falls_through: bool) -> None:
            cur_visible = set(visible)
            activate_after: dict[int, set[str]] = {}
            for idx, stmt in enumerate(seq):
                k = stmt.kind
                has_cont = (idx < len(seq) - 1) or end_falls_through
                if k == "let":
                    if self.effect == "parse":
                        dead_var = self._is_dead_none_let(stmt, seq[idx + 1 :])
                        if dead_var is not None:
                            # Stay invisible during the immediately following initializing `if`/`else`,
                            # then become visible so later loops/branches can promote `let mut` after the join.
                            activate_after.setdefault(idx + 1, set()).add(sanitize_ident(dead_var))
                            continue
                    record_let_alias(stmt)
                    for v in stmt.data.get("vars", []):
                        cur_visible.add(sanitize_ident(v))
                elif k == "switch_assign":
                    for v in stmt.data.get("vars", []):
                        cur_visible.add(sanitize_ident(v))
                elif k == "foreach":
                    body: list[Stmt] = stmt.data["body"]
                    if not _has_skip_or_lookahead(body):
                        lean_var = sanitize_ident(stmt.data["var"])
                        body_muts = block_muts(body)
                        if not (body_muts & excluded_vars):
                            muts.update(v for v in body_muts if v in cur_visible and v != lean_var)
                elif k == "foreach_map":
                    body = stmt.data["body"]
                    key_var, val_var = sanitize_ident(stmt.data["key_var"]), sanitize_ident(stmt.data["val_var"])
                    body_muts = block_muts(body)
                    if not (body_muts & excluded_vars):
                        muts.update(v for v in body_muts if v in cur_visible and v not in (key_var, val_var))
                elif k == "if":
                    for arm in (stmt.data["then"], stmt.data["else"]):
                        if not arm:
                            continue
                        arm_falls = has_cont and not self._always_exits(arm)
                        if arm_falls:
                            muts.update(v for v in block_muts(arm) if v in cur_visible)
                        scan(arm, cur_visible, arm_falls)
                elif k == "switch":
                    for arm_dict in stmt.data["arms"]:
                        arm = arm_dict["body"]
                        if not arm:
                            continue
                        arm_falls = has_cont and not self._always_exits(arm)
                        if arm_falls:
                            muts.update(v for v in block_muts(arm) if v in cur_visible)
                        scan(arm, cur_visible, arm_falls)
                if idx in activate_after:
                    cur_visible.update(activate_after[idx])

        scan(stmts, declared, falls_through_end)

        # Propagate alias writebacks (`alias` mutated -> backing `obj` / `slot` must also be mutable).
        changed = True
        while changed:
            changed = False
            for a_var, target_var in aliases.items():
                if a_var in muts and target_var not in muts:
                    muts.add(target_var)
                    changed = True

        return {v for v in muts if v not in excluded_vars}

    def _init_do_scope(
        self,
        stmts: list[Stmt],
        env: dict[str, str],
        *,
        ordered_vars: list[str] | None = None,
        exclude_vars: frozenset[str] = frozenset(),
        falls_through_end: bool = False,
        in_loop_ret: str | None = None,
        loop_state_vars: list[str] | None = None,
        term_vars: frozenset[str] = frozenset(),
    ) -> tuple[list[str], _DoContext]:
        """Compute `scope_muts`, initial `let mut x := x` lines for in-scope vars, and `_DoContext` for a `do` scope."""
        scope_muts = frozenset(
            self._find_do_mut_vars(
                stmts,
                env,
                exclude_vars=exclude_vars,
                falls_through_end=falls_through_end,
            )
        )
        sanitized_to_lean_var: dict[str, str] = {}
        for k, val in env.items():
            if not k.startswith("_") and re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", val):
                sanitized_to_lean_var.setdefault(sanitize_ident(k), val)
                sanitized_to_lean_var.setdefault(val, val)
        var_order = list(ordered_vars or ())
        for k in sorted(scope_muts):
            if k not in var_order:
                var_order.append(k)
        init_mut_lines: list[str] = []
        active_muts: set[str] = set()
        for v in var_order:
            if v in scope_muts and v in sanitized_to_lean_var:
                lean_var = sanitized_to_lean_var[v]
                if lean_var not in active_muts:
                    init_mut_lines.append(f"let mut {lean_var} := {lean_var}")
                    active_muts.add(lean_var)
        return init_mut_lines, _DoContext(
            scope_muts=scope_muts,
            active_muts=frozenset(active_muts),
            term_vars=term_vars,
            in_loop_ret=in_loop_ret,
            loop_state_vars=loop_state_vars,
        )

    def _emit_assign(
        self,
        raw_var: str,
        lean_v: str,
        rhs: str,
        do_ctx: _DoContext,
        lines: list[str],
        *,
        ty_ann: str = "",
        force_let: bool = False,
    ) -> _DoContext:
        """Emit `x := rhs`, `let mut x := rhs`, or `let x := rhs` according to `_DoContext`."""
        if not force_let:
            if lean_v in do_ctx.active_muts:
                lines.append(f"{lean_v} := {rhs}")
                return do_ctx
            if lean_v in do_ctx.scope_muts or sanitize_ident(raw_var) in do_ctx.scope_muts:
                lines.append(f"let mut {lean_v}{ty_ann} := {rhs}")
                return replace(do_ctx, active_muts=do_ctx.active_muts | {lean_v})
        lines.append(f"let {lean_v}{ty_ann} := {rhs}")
        return do_ctx

    def _emit_tuple_assign(
        self,
        slots: list[tuple[str | None, str]],
        rhs_expr: str,
        do_ctx: _DoContext,
        lines: list[str],
    ) -> _DoContext:
        """Emit tuple destructuring into a mix of new `let`/`let mut` bindings and active `let mut` vars."""
        non_wild = [(raw, lean_var) for raw, lean_var in slots if raw is not None]
        if non_wild and all(lean_var in do_ctx.active_muts for _, lean_var in non_wild):
            patterns = [lean_var if raw is not None else "_" for raw, lean_var in slots]
            lines.append(f"({', '.join(patterns)}) := {rhs_expr}")
            return do_ctx
        patterns = []
        post_assigns: list[tuple[str, str]] = []
        new_muts: list[str] = []
        for raw, lean_var in slots:
            if raw is None:
                patterns.append("_")
            elif lean_var in do_ctx.active_muts:
                temp_var = f"next{lean_var[0].upper()}{lean_var[1:]}"
                patterns.append(temp_var)
                post_assigns.append((lean_var, temp_var))
            else:
                patterns.append(lean_var)
                if lean_var in do_ctx.scope_muts or sanitize_ident(raw) in do_ctx.scope_muts:
                    new_muts.append(lean_var)
        lines.append(f"let ({', '.join(patterns)}) := {rhs_expr}")
        for lean_var, temp_var in post_assigns:
            lines.append(f"{lean_var} := {temp_var}")
        new_active = set(do_ctx.active_muts)
        for lean_var in new_muts:
            lines.append(f"let mut {lean_var} := {lean_var}")
            new_active.add(lean_var)
        return replace(do_ctx, active_muts=frozenset(new_active))

    def _invalidate_mutated_env(self, env: dict[str, str], mutated_vars: set[str]) -> dict[str, str]:
        """Invalidate tracked struct-field values and direct invariant hyps for vars mutated in a branch/loop."""
        if not mutated_vars:
            return dict(env)
        next_env = dict(env)
        for v in mutated_vars:
            sanitized_var = sanitize_ident(v)
            next_env[f"_inv_stale_{sanitized_var}"] = "1"
            prefix = f"_field_val_{sanitized_var}_"
            for k in [key for key in next_env if key.startswith(prefix)]:
                next_env.pop(k, None)
        return next_env

    def _emit_if_else_lines(
        self,
        if_header: str,
        then_lines: list[str],
        else_lines: list[str] | None,
        *,
        is_else_if_stmt: bool = False,
    ) -> list[str]:
        """Format `if ... then ... [else [if] ...]` with clean `else if` collapsing."""
        out = [if_header]
        out.extend("  " + lean_line for lean_line in (then_lines or ["pure ()"]))
        if else_lines is None:
            return out
        if is_else_if_stmt and else_lines and else_lines[0].startswith("if "):
            out.append("else " + else_lines[0])
            out.extend(else_lines[1:])
        else:
            out.append("else")
            out.extend("  " + lean_line for lean_line in (else_lines or ["pure ()"]))
        return out

    @staticmethod
    def _emit_option_match(
        scrutinee: str,
        none_lines: list[str],
        some_pat: str,
        some_lines: list[str],
        *,
        some_first: bool = False,
    ) -> list[str]:
        """Format a two-arm `match <scrutinee> with` on `Option`."""
        arms = [(f"some {some_pat}", some_lines), ("none", none_lines)] if some_first else [("none", none_lines), (f"some {some_pat}", some_lines)]
        out = [f"match {scrutinee} with"]
        for pat, body_lines in arms:
            out.append(f"| {pat} =>")
            out.extend("  " + lean_line for lean_line in (body_lines or ["pure ()"]))
        return out

    def _compile_append_rhs(
        self,
        target_expr: str,
        target_type: str,
        val_expr: str,
        expr_tokens: list[Tok],
        symbol: Symbol | None,
        env: dict[str, str],
        line: int,
        *,
        is_prepend: bool,
    ) -> str:
        """Compile the updated RHS expression for `Append`/`Prepend` (shared across pure and `ParseM`)."""
        string_like_map = env_string_like_map(env)
        target_is_string_like = target_type in string_like_map
        target_refined = self.registry.find_refined_type(target_type) if target_type else None
        if target_refined is not None and (target_refined.refined_base or "String") == "String":
            return self._compile_refined_append(target_expr, val_expr, expr_tokens, target_refined, env, line, is_prepend=is_prepend)
        if (list_fn := self._resolve_list_append_fn(symbol, target_type, env)) is not None:
            if self.effect == "parse":
                return f"({list_fn} {target_expr} ({val_expr}))"
            return f"{list_fn} {target_expr} {val_expr}"
        if target_type == "String" or target_is_string_like:
            expected_elem_type = string_like_map[target_type] if target_is_string_like else "Char"
            val_is_char = len(expr_tokens) == 1 and expr_tokens[0].kind == "cp"
            if not val_is_char and len(expr_tokens) == 1 and expr_tokens[0].kind == "var":
                val_is_char = env.get(f"_ty_{expr_tokens[0].val}", "") == expected_elem_type
            if not val_is_char and any(token.kind in ("text", "ref") and ("code point" in token.val.lower() or "code unit" in token.val.lower()) for token in expr_tokens):
                val_is_char = True
            if not val_is_char and env.get("_ty__that_elem") == expected_elem_type and val_expr == env.get("_that_elem"):
                val_is_char = True
            if not val_is_char and not target_is_string_like and self.expr._infer_tokens_type(expr_tokens, env, line) == "Char":
                val_is_char = True
            if target_is_string_like:
                if val_is_char:
                    return f"(StringLike.prepend ({val_expr}) {target_expr})" if is_prepend else f"(StringLike.push {target_expr} ({val_expr}))"
                return (
                    f"StringLike.ofChars (StringLike.toChars ({val_expr}) ++ StringLike.toChars {target_expr})"
                    if is_prepend
                    else f"StringLike.ofChars (StringLike.toChars {target_expr} ++ StringLike.toChars ({val_expr}))"
                )
            if val_is_char:
                return f"(String.singleton ({val_expr}) ++ {target_expr})" if is_prepend else f"({target_expr}.push ({val_expr}))"
            return f"(({val_expr}) ++ {target_expr})" if is_prepend else f"({target_expr} ++ ({val_expr}))"
        seq_elem = seq_like_elem_type(target_type, self.registry)
        if seq_elem is not None:
            if uint_of_nat(seq_elem) is not None:
                val_type = self.expr._infer_tokens_type(expr_tokens, env, line)
                if val_type in ("Nat", "Option Nat"):
                    val_expr = _coerce_rhs_to_type(val_expr, expr_tokens, seq_elem, env, self.expr, line)
            return f"(Bikeshed2Lean.SeqLike.prepend ({val_expr}) {target_expr})" if is_prepend else f"(Bikeshed2Lean.SeqLike.push {target_expr} ({val_expr}))"
        elem_type = list_elem_type(target_type, self.registry)
        if elem_type and uint_of_nat(elem_type) is not None:
            val_type = self.expr._infer_tokens_type(expr_tokens, env, line)
            if val_type in ("Nat", "Option Nat"):
                val_expr = _coerce_rhs_to_type(val_expr, expr_tokens, elem_type, env, self.expr, line)
        return f"(({val_expr}) :: {target_expr})" if is_prepend else f"({target_expr} ++ [{val_expr}])"

    def _compile_mut_op_rhs(self, stmt: Stmt, env: dict[str, str]) -> tuple[str, str, str]:
        """Compile a collection mutation statement into `(raw_var, new_lean_var, rhs_expr)` (shared across pure and `ParseM`)."""
        k = stmt.kind
        line = stmt.line
        if k == "remove_last":
            v = stmt.data["target"]
            var_expr = env.get(v, sanitize_ident(v))
            return v, sanitize_ident(v), self._compile_remove_last_rhs(var_expr, env.get(f"_ty_{v}", ""), stmt.data.get("sym"), env)
        if k == "remove_first":
            v = stmt.data["target"]
            var_expr = env.get(v, sanitize_ident(v))
            n = stmt.data["n"]
            lean_type = env.get(f"_ty_{v}", "")
            var_refined = self.registry.find_refined_type(lean_type) if lean_type else None
            if var_refined is not None and (var_refined.refined_base or "String") == "String":
                rhs = self._compile_refined_drop(var_expr, int(n), var_refined)
            elif lean_type == "String" or is_string_like_type(lean_type, env):
                rhs = of_chars_expr(f"{to_chars_expr(var_expr, lean_type, env)}.drop {n}", lean_type, env)
            else:
                rhs = f"{var_expr}.drop {n}"
            return v, sanitize_ident(v), rhs
        if k == "remove_trim":
            v = stmt.data["target"]
            var_expr = env.get(v, sanitize_ident(v))
            pred_symbol = self.registry.resolve_token(stmt.data["refs"][0], line, required=True)
            assert pred_symbol is not None
            lean_type = env.get(f"_ty_{v}", "")
            pred_fn = self.expr._function_name_for(pred_symbol)
            rhs = (
                of_chars_expr(f"Bikeshed2Lean.trimList {pred_fn} {to_chars_expr(var_expr, lean_type, env)}", lean_type, env)
                if (lean_type == "String" or is_string_like_type(lean_type, env))
                else f"Bikeshed2Lean.trimList {pred_fn} {var_expr}"
            )
            return v, sanitize_ident(v), rhs
        if k == "remove_all":
            v = stmt.data["target"]
            var_expr = env.get(v, sanitize_ident(v))
            pred_var = stmt.data.get("pred_var")
            refs = stmt.data.get("refs", [])
            lean_type = env.get(f"_ty_{v}", "")
            if pred_var:
                pred_fn = env.get(pred_var, sanitize_ident(pred_var))
            elif refs:
                pred_symbol = self.registry.resolve_token(refs[0], line, required=True)
                assert pred_symbol is not None
                pred_fn = self.expr._function_name_for(pred_symbol)
            else:
                raise CompileError(f"Missing predicate in Remove all on '{v}'", source=self.source, line=line)
            if lean_type == "String" or is_string_like_type(lean_type, env):
                rhs = of_chars_expr(f"{to_chars_expr(var_expr, lean_type, env)}.filter (fun char => !({pred_fn} char))", lean_type, env)
            elif pred_var and self._is_indexed_pred_type(env.get(f"_ty_{pred_var}", "")):
                rhs = f"Bikeshed2Lean.filterIdx (fun idx item => !({pred_fn} idx item)) {var_expr}"
            else:
                rhs = f"{var_expr}.filter (fun item => !({pred_fn} item))"
            return v, sanitize_ident(v), rhs
        if k == "empty_list":
            target_tokens: list[Tok] = stmt.data["target"]
            slot_hit = _resolve_this_slot(target_tokens, self.registry, line)
            if slot_hit is not None:
                target_tokens = [Tok("var", slot_hit[0])] + slot_hit[1]
            if len(target_tokens) >= 2 and target_tokens[0].kind == "var" and target_tokens[1].kind == "text" and target_tokens[1].val.lstrip().startswith("'s"):
                v = target_tokens[0].val
                var_expr = env.get(v, sanitize_ident(v))
                field_ref = next((token for token in target_tokens[1:] if token.kind == "ref"), None)
                field_name = None
                field_type = ""
                if field_ref is not None:
                    field_symbol = self.registry.resolve_token(field_ref, line, required=False)
                    if field_symbol is not None and field_symbol.field_name:
                        field_name = field_symbol.field_name
                        field_type = field_symbol.type or field_symbol.return_type
                if field_name is None:
                    field_name = sanitize_ident(" ".join(token.val for token in target_tokens[1:] if token.kind in ("text", "ref")).replace("'s", "").strip())
                empty_expr = "[]" if (not field_type or field_type.startswith("List ")) else f"({{}} : {field_type})"
                return v, sanitize_ident(v), f"{{ {var_expr} with {field_name} := {empty_expr} }}"
            v = next((token.val for token in target_tokens if token.kind == "var"), "")
            if not v:
                raise CompileError(f"Expected `<var>` in Empty: {tokens_to_str(target_tokens)}", source=self.source, line=line)
            v_type = env.get(f"_ty_{v}", "")
            rhs = "[]" if (not v_type or v_type.startswith("List ")) else f"({{}} : {v_type})"
            return v, sanitize_ident(v), rhs
        if k == "swap":
            a_tokens: list[Tok] = stmt.data["a"]
            b_tokens: list[Tok] = stmt.data["b"]
            v = next((token.val for token in a_tokens if token.kind == "var"), "")
            if not v:
                raise CompileError(f"Expected `<var>` in Swap: {tokens_to_str(a_tokens)}", source=self.source, line=line)
            var_expr = env.get(v, sanitize_ident(v))
            assert_idx = self._extract_bracket_index_expr(a_tokens, env, line)
            index_binder = self._extract_bracket_index_expr(b_tokens, env, line)
            return v, sanitize_ident(v), f"Bikeshed2Lean.swapAt {var_expr} ({assert_idx}) ({index_binder})"
        if k == "replace_at":
            v = stmt.data["target"]
            var_expr = env.get(v, sanitize_ident(v))
            idx_val = int(stmt.data["index"])
            val_expr = self.expr.compile_expr(stmt.data["val"], env, line)
            lean_type = env.get(f"_ty_{v}", "")
            rhs = (
                f"String.ofList (Bikeshed2Lean.replaceAt {var_expr}.toList {idx_val} {val_expr})"
                if lean_type == "String"
                else f"Bikeshed2Lean.replaceAt {var_expr} {idx_val} {val_expr}"
            )
            return v, sanitize_ident(v), rhs
        raise CompileError(f"Unsupported mut op '{k}'", source=self.source, line=line)

    def _compile_seq_iter_info(self, seq_tokens: list[Tok], env: dict[str, str], line: int) -> tuple[str, str]:
        """Compile a `for each` sequence expression into `(iter_expr, elem_ty)` (shared across pure and `ParseM`)."""
        seq_expr = self.expr.compile_expr(seq_tokens, env, line)
        seq_type = self.expr._infer_tokens_type(seq_tokens, env, line)
        seq_refined = self.registry.find_refined_type(seq_type)
        if seq_type == "String" or (len(seq_tokens) == 1 and seq_tokens[0].kind == "var" and env.get(f"_ty_{seq_tokens[0].val}") == "String"):
            return f"{seq_expr}.toList", "Char"
        if seq_refined is not None and (seq_refined.refined_base or "String") == "String":
            return f"{seq_expr}.toList", "Char"
        seq_like_elem = seq_like_elem_type(seq_type, self.registry)
        if seq_like_elem is not None:
            return f"Bikeshed2Lean.SeqLike.toList ({seq_expr})", seq_like_elem
        if seq_type.startswith("List "):
            return seq_expr, seq_type[5:].strip()
        return seq_expr, ""

    def compile_body(
        self,
        stmts: list[Stmt],
        init_env: dict[str, str],
        init_types: dict[str, str],
    ) -> list[str]:
        env = dict(init_env)
        for k, lean_type in init_types.items():
            env[f"_ty_{k}"] = lean_type
            env[f"_ty_{sanitize_ident(k)}"] = lean_type
        # Set `_given_value` when a second non-context param exists (WebIDL setter convention)
        if len(self.non_ctx_params) >= 2 and "_given_value" not in env:
            env["_given_value"] = self.non_ctx_params[1].name
        if self.effect == "state-machine":
            return self._compile_step_seq(stmts, env, env_dirty=True)
        is_parse = self.effect == "parse"
        falls_through_end = self.effect in ("mut-self", "mut-pos")
        exclude_vars = (
            frozenset(sanitize_ident(v) for v in self._find_bound_var_in_stmts(stmts))
            if is_parse
            else frozenset()
        )
        ordered_env_vars: list[str] = [param.name for param in self.non_ctx_params]
        if self.state_struct_var:
            state_struct_sanitized = sanitize_ident(self.state_struct_var)
            if state_struct_sanitized not in ordered_env_vars:
                ordered_env_vars.append(state_struct_sanitized)
        init_mut_lines, do_ctx = self._init_do_scope(
            stmts,
            env,
            ordered_vars=ordered_env_vars,
            exclude_vars=exclude_vars,
            falls_through_end=falls_through_end,
        )
        body_lines = self._compile_seq(stmts, env, do_ctx=do_ctx)
        if is_parse:
            return init_mut_lines + body_lines
        return ["Id.run do"] + ["  " + lean_line for lean_line in init_mut_lines + body_lines]

    def _emit_mid_assert(self, stmt: Stmt, env: dict[str, str]) -> tuple[list[str], dict[str, str]]:
        """Compile a mid-algorithm `Stmt('assert')` into an inline verified `have` witness (fail-closed)."""
        info = compile_assert_prop(stmt.data["toks"], env, self.expr, self.registry, stmt.line, self.source)
        hyp_name = "assertProof"
        next_env = dict(env)
        if info.kind == "set_family_excl":
            var_expr: str = info.meta["var_expr"]
            fam_symbol: Symbol = info.meta["fam_sym"]
            pred_symbol: Symbol = info.meta["pred_sym"]
            fam_name = self.registry.ref_for_lean(fam_symbol)
            roots: list[str] = [self.registry.ref_for_lean(pred_symbol)]
            for ctor in fam_symbol.ctors or []:
                if ctor.pred:
                    matched_symbol = self.registry.by_lean_name.get(ctor.pred) or self.registry.by_local_name.get(ctor.pred)
                    roots.append(self.registry.ref_for_lean(matched_symbol) if matched_symbol is not None else ctor.pred)
            _, full_preds = _refinement_simp_items(self.registry, roots)
            simp_list = [f"{fam_name}.contains"] + full_preds
            lines = [
                f"have {hyp_name} : {info.prop} := by",
                "  intro char charMem",
                f"  cases {var_expr} <;> simp [{', '.join(simp_list)}] at charMem ⊢ <;> omega",
            ]
            next_env[f"_set_excludes_non_pred_{var_expr}"] = hyp_name
            next_env[f"_set_excludes_pred_fn_{var_expr}"] = self.registry.ref_for_lean(pred_symbol)
            return lines, next_env
        if info.kind == "refined":
            ref_symbol: Symbol = info.meta["ref_sym"]
            expr_s: str = info.meta["expr"]
            next_env[f"_refined_hyp_{expr_s}"] = hyp_name
            next_env[f"_refined_ty_{expr_s}"] = ref_symbol.refined_type or ""
        elif info.kind == "nonempty":
            next_env[f"_nonempty_hyp_{info.meta['expr']}"] = f"(by simpa using {hyp_name})"
        # General mid-algorithm assertion: fail-closed in Lean if unprovable (`S.is<Ctor>` are `@[simp]`)
        simp_defs: list[str] = []
        invariant_defs: list[str] = []
        for symbol in self.registry.local_symbols.values():
            if symbol.kind == "struct" and symbol.invariant_fn:
                if symbol.invariant_fn in info.prop:
                    simp_defs.append(symbol.invariant_fn)
                elif symbol.invariant_fn not in invariant_defs:
                    invariant_defs.append(symbol.invariant_fn)
            elif symbol.kind in ("predicate", "alias") and symbol.local_name in info.prop:
                simp_defs.append(symbol.local_name)
        extra = f" [{', '.join(simp_defs)}]" if simp_defs else ""
        need_named = info.kind in ("refined", "nonempty")
        binder = f" {hyp_name}" if need_named else ""
        if invariant_defs:
            extra_inv = f" [{', '.join(simp_defs + invariant_defs)}]"
            lines = [f"have{binder} : {info.prop} := by first | (simp_all +zetaDelta{extra}; done) | (simp_all +zetaDelta{extra_inv}; done)"]
        else:
            lines = [f"have{binder} : {info.prop} := by simp_all +zetaDelta{extra}"]
        return lines, next_env

    def _apply_dite_branches(
        self,
        info: dict[str, Any],
        hyp_name: str,
        then_env: dict[str, str],
        else_env: dict[str, str],
    ) -> None:
        """Record branch-local refinement / non-empty / set-exclusion facts from `if h_name : ...`."""
        dite_kind = info.get("kind")
        if dite_kind == "refined":
            lhs_expr = info["lhs_e"]
            ref_symbol: Symbol = info["ref_sym"]
            refined_type = ref_symbol.refined_type or ""
            target_env = else_env if info.get("neg") else then_env
            if info.get("neg"):
                target_env[f"_refined_hyp_{lhs_expr}"] = f"(by simpa using {hyp_name})"
            else:
                target_env[f"_refined_hyp_{lhs_expr}"] = hyp_name
            target_env[f"_refined_ty_{lhs_expr}"] = refined_type
        elif dite_kind == "narrow_value_type":
            lhs_expr = info["lhs_e"]
            value_type = info["value_type"]
            target_env = else_env if info.get("neg") else then_env
            target_env[f"_narrowed_vt_{lhs_expr}"] = value_type
        elif dite_kind == "empty_str":
            lhs_expr = info["lhs_e"]
            # If `neg` (`lhs != ""`), then-branch is non-empty; else else-branch is non-empty!
            ne_env = then_env if info.get("neg") else else_env
            ne_env[f"_nonempty_hyp_{lhs_expr}"] = f"(by simpa using {hyp_name})"
        elif dite_kind == "set_excl":
            item_expr = info["item_e"]
            set_expr = info["set_e"]
            # Non-membership branch guarantees `!(set.contains item)` -> satisfies excluded pred!
            non_mem_env = then_env if info.get("neg") else else_env
            non_mem_env[f"_char_excl_hyp_{item_expr}"] = hyp_name
            non_mem_env[f"_char_excl_set_{item_expr}"] = set_expr

    def _compile_refined_append(
        self,
        target_expr: str,
        val_expr: str,
        expr_tokens: list[Tok],
        target_refined: Symbol,
        env: dict[str, str],
        line: int,
        *,
        is_prepend: bool,
    ) -> str:
        """Construct a proof-carrying append/prepend on a refinement struct `R` over `String`."""
        outer_simps, full_simps = _refinement_simp_items(self.registry, [self.registry.ref_for_lean(target_refined)])
        char_only_simps = [simp_item for simp_item in full_simps if simp_item != self.registry.ref_for_lean(target_refined) and simp_item != "Bikeshed2Lean.StringLike.toChars_string"]
        outer_simps_str = ", ".join(outer_simps)
        char_simps_str = ", ".join(char_only_simps + ["Bool.and_eq_true", "decide_eq_true_eq"])
        val_type = self.expr._infer_tokens_type(expr_tokens, env, line) or self._infer_expr_type(expr_tokens, env, None)
        val_refined = self.registry.find_refined_type(val_type)

        # Case 1: Appending another value of the same refinement type `R`
        if val_refined is not None and val_refined.refined_type == target_refined.refined_type:
            concat_expr = f"({val_expr}).val ++ ({target_expr}).val" if is_prepend else f"({target_expr}).val ++ ({val_expr}).val"
            pair = "⟨valValid, targetValid⟩" if is_prepend else "⟨targetValid, valValid⟩"
            return (
                f"⟨{concat_expr}, by "
                f"have targetValid := ({target_expr}).valid; have valValid := ({val_expr}).valid; "
                f"simp only [{outer_simps_str}, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; "
                f"exact {pair}⟩"
            )

        # Case 2: Appending a `String` variable with an in-scope refinement proof
        if f"_refined_hyp_{val_expr}" in env:
            val_hyp = env[f"_refined_hyp_{val_expr}"]
            concat_expr = f"({val_expr}) ++ ({target_expr}).val" if is_prepend else f"({target_expr}).val ++ ({val_expr})"
            pair = "⟨valValid, targetValid⟩" if is_prepend else "⟨targetValid, valValid⟩"
            return (
                f"⟨{concat_expr}, by "
                f"have targetValid := ({target_expr}).valid; have valValid := {val_hyp}; "
                f"simp only [{outer_simps_str}, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid valValid ⊢; "
                f"exact {pair}⟩"
            )

        # Case 3: Appending a constant `String` literal (`"..."`)
        if val_expr.startswith('"') and val_expr.endswith('"'):
            concat_expr = f"{val_expr} ++ ({target_expr}).val" if is_prepend else f"({target_expr}).val ++ {val_expr}"
            pair = "⟨by decide, targetValid⟩" if is_prepend else "⟨targetValid, by decide⟩"
            return (
                f"⟨{concat_expr}, by "
                f"have targetValid := ({target_expr}).valid; "
                f"simp only [{outer_simps_str}, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid ⊢; "
                f"exact {pair}⟩"
            )

        # Case 4: Appending a `Char` (literal or excluded-set variable)
        val_is_char = val_type == "Char" or (len(expr_tokens) == 1 and expr_tokens[0].kind == "cp")
        if val_is_char:
            concat_expr = f"(String.singleton ({val_expr}) ++ ({target_expr}).val)" if is_prepend else f"({target_expr}).val.push ({val_expr})"
            list_rewrite = "String.toList_append, String.toList_singleton" if is_prepend else "String.toList_push"
            if f"_char_excl_hyp_{val_expr}" in env:
                set_expr = env[f"_char_excl_set_{val_expr}"]
                assert_hyp = env[f"_set_excludes_non_pred_{set_expr}"]
                char_proof = f"exact Decidable.byContradiction fun notValid => by have inSet := {assert_hyp} ({val_expr}) (by simp [notValid]); simp_all"
            else:
                char_proof = "decide"
            if is_prepend:
                return (
                    f"⟨{concat_expr}, by "
                    f"have targetValid := ({target_expr}).valid; "
                    f"simp only [{outer_simps_str}, {list_rewrite}, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at targetValid ⊢; "
                    f"refine ⟨?_, targetValid⟩; {char_proof}⟩"
                )
            return (
                f"⟨{concat_expr}, by "
                f"have targetValid := ({target_expr}).valid; "
                f"simp only [{outer_simps_str}, {list_rewrite}, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at targetValid ⊢; "
                f"refine ⟨targetValid, ?_⟩; {char_proof}⟩"
            )

        # Case 5: Concatenation involving `Bikeshed2Lean.natToDecList` and/or string literals
        if "Bikeshed2Lean.natToDecList" in val_expr:
            concat_expr = f"({val_expr}) ++ ({target_expr}).val" if is_prepend else f"({target_expr}).val ++ ({val_expr})"
            return (
                f"⟨{concat_expr}, by "
                f"have targetValid := ({target_expr}).valid; "
                f"simp only [{outer_simps_str}, String.toList_append, String.toList_ofList, List.all_append, Bool.and_eq_true] at targetValid ⊢; "
                f"repeat (first | exact targetValid | decide | (apply And.intro) | "
                f"(rw [List.all_eq_true]; intro char charMem; have charBound := Bikeshed2Lean.natToDecList_toNat_le _ char charMem; simp only [{char_simps_str}]; omega))⟩"
            )

        # Case 6: Fallback (e.g. `val_e` is a `String` expression whose chars satisfy the refinement via `simp_all`)
        concat_expr = f"({val_expr}) ++ ({target_expr}).val" if is_prepend else f"({target_expr}).val ++ ({val_expr})"
        pair = "⟨by simp_all, targetValid⟩" if is_prepend else "⟨targetValid, by simp_all⟩"
        return (
            f"⟨{concat_expr}, by "
            f"have targetValid := ({target_expr}).valid; "
            f"simp only [{outer_simps_str}, String.toList_append, List.all_append, Bool.and_eq_true] at targetValid ⊢; "
            f"exact {pair}⟩"
        )

    def _compile_refined_drop(self, var_expr: str, n: int, ref_symbol: Symbol) -> str:
        """Construct a proof-carrying `.drop n` on a refinement struct `R` over `String`."""
        outer_simps, _ = _refinement_simp_items(self.registry, [self.registry.ref_for_lean(ref_symbol)])
        outer_simps_str = ", ".join(outer_simps)
        ref_type = self.registry.ref_for_lean_refined(ref_symbol)
        return (
            f"(⟨String.ofList ({var_expr}.val.toList.drop {n}), by "
            f"have valueValid := ({var_expr}).valid; "
            f"simp only [{outer_simps_str}, String.toList_ofList] at valueValid ⊢; "
            f"exact Bikeshed2Lean.all_drop _ _ {n} valueValid⟩ : {ref_type})"
        )

    def _enter_match_arm_ctx(
        self,
        arm_stmts: list[Stmt],
        arm_env: dict[str, str],
        bound_var: str | None,
        do_ctx: _DoContext,
    ) -> tuple[list[str], _DoContext]:
        """Compute updated `_DoContext` and optional `let mut` promotion for a `match` arm binding `bound_var`."""
        exclude_vars = do_ctx.term_vars
        if self.effect == "parse":
            exclude_vars = exclude_vars | frozenset(sanitize_ident(v) for v in self._find_bound_var_in_stmts(arm_stmts))
        local_muts = self._find_do_mut_vars(
            arm_stmts,
            arm_env,
            exclude_vars=exclude_vars,
            falls_through_end=(do_ctx.is_subblock or do_ctx.in_for_loop or self.effect in ("mut-self", "mut-pos")),
        )
        sub_scope = do_ctx.scope_muts | frozenset(local_muts)
        sub_active = set(do_ctx.active_muts)
        pre_mut_lines: list[str] = []
        if bound_var is not None and bound_var in sub_scope and bound_var not in sub_active:
            pre_mut_lines.append(f"let mut {bound_var} := {bound_var}")
            sub_active.add(bound_var)
        return pre_mut_lines, replace(do_ctx, scope_muts=sub_scope, active_muts=frozenset(sub_active))

    def _format_while_recurse(self, env: dict[str, str]) -> str:
        """Emit the tail-recursive call back to the enclosing `let rec` `while` loop."""
        assert self._while_rec is not None
        loop_fn, mvars, _, _ = self._while_rec
        args_s = " ".join(env.get(v, sanitize_ident(v)) for v in mvars)
        if self.effect == "parse":
            if self._while_bound_invariant is not None:
                args_s += " (by (try simp_all +zetaDelta); try omega)"
            return f"{loop_fn} {args_s}"
        if self._while_skip_invariant is not None:
            skip_pred, skip_seq, skip_pos, _ = self._while_skip_invariant
            last_skip = env.get(f"_last_skip_prev_{skip_pos}")
            if last_skip:
                args_s += f" (fun inBounds => Bikeshed2Lean.collectWhile_stop ({skip_pred}) {skip_seq} {last_skip} inBounds)"
        return f"return {loop_fn} {args_s}"

    def _format_return_stmt(self, value_expr: str, do_ctx: _DoContext, *, parenthesize: bool = False) -> str:
        """Wrap `value_expr` for `return` / `throw` inside top-level, `while`, `for`, or `LoopStep` contexts."""
        wrapped = f"({value_expr})" if parenthesize else value_expr
        if self._while_rec is not None:
            _, _, direct_ret, _ = self._while_rec
            result_expr = wrapped if direct_ret else f"Bikeshed2Lean.LoopOutcome.earlyReturn ({value_expr})"
            return f"return {result_expr}"
        if do_ctx.in_loop_ret is not None:
            return f"return Bikeshed2Lean.LoopStep.ret ({value_expr})"
        return f"return {wrapped}"

    def _compile_seq(
        self,
        stmts: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
    ) -> list[str]:
        if not stmts:
            if do_ctx.end_return_vars is not None:
                tuple_expr = self._state_tuple(do_ctx.end_return_vars, env)
                if do_ctx.end_subtype_proof:
                    return [f"pure ⟨{tuple_expr}, by (try simp_all +zetaDelta); try omega⟩"]
                return [f"pure {tuple_expr}"]
            if do_ctx.is_subblock or do_ctx.in_for_loop:
                return []
            if self._while_rec is not None:
                return [self._format_while_recurse(env)]
            if do_ctx.in_loop_ret is not None and do_ctx.loop_state_vars is not None:
                state_tuple = self._state_tuple(do_ctx.loop_state_vars, env)
                if env.get("_skip_loop") == "1":
                    return [f"return Bikeshed2Lean.LoopStep.continue_ ({state_tuple}, {env.get('_skip_n', '0')})"]
                return [f"return Bikeshed2Lean.LoopStep.continue_ {state_tuple}"]
            if self.effect == "parse":
                return ["pure ()"]
            if self.effect == "mut-self" and self.mut_self_var:
                ret_expr = self._lookup_env_var(env, self.mut_self_var)
            elif self.effect == "mut-pos" and self.mut_pos_var:
                ret_expr = self._lookup_env_var(env, self.mut_pos_var)
            else:
                ret_expr = self._wrap_return(None, env)
            return [f"return {ret_expr}"]

        stmt = stmts[0]
        rest = stmts[1:]
        k = stmt.kind
        line = stmt.line

        if k == "record_error":
            return [f"Bikeshed2Lean.MonadParse.recordError .{stmt.data['ctor']}"] + self._compile_seq(rest, env, do_ctx=do_ctx)

        if k == "return":
            expr_tokens = stmt.data.get("expr")
            if self.effect == "parse":
                if expr_tokens is None:
                    val_expr = "()"
                else:
                    if self._find_call_with_effect(expr_tokens, "parse", line) is not None:
                        parse_call = self.expr.compile_expr(expr_tokens, env, line)
                        return [
                            f"let parseResult := {parse_call}",
                            "Bikeshed2Lean.recordErrors parseResult.errors",
                            "match parseResult.value with",
                            "| none => Bikeshed2Lean.MonadParse.fail",
                            f"| some value => {self._format_return_stmt('value', do_ctx)}",
                        ]
                    val_expr = self.expr.compile_expr(expr_tokens, env, line)
                    if self.ret_type and self.ret_type not in ("Unit", ""):
                        val_expr = _coerce_rhs_to_type(val_expr, expr_tokens, self.ret_type, env, self.expr, line)
                return [self._format_return_stmt(val_expr, do_ctx, parenthesize=True)]
            val_expr_opt = self._compile_expr_with_int_hint(expr_tokens, env, line) if expr_tokens else None
            if (
                val_expr_opt is not None
                and expr_tokens
                and len(expr_tokens) == 1
                and expr_tokens[0].kind == "var"
                and env.get(f"_cu_acc_{expr_tokens[0].val}") == "1"
                and self.ret_type == "String"
            ):
                val_expr_opt = f"(Bikeshed2Lean.fromUTF16CodeUnits {val_expr_opt})"
            wrapped = self._wrap_return(val_expr_opt, env, expr_tokens=expr_tokens, line=line)
            return [self._format_return_stmt(wrapped, do_ctx)]

        if k in ("return_failure", "throw"):
            if self.effect == "parse":
                return ["Bikeshed2Lean.MonadParse.fail"]
            return [self._format_return_stmt(self._wrap_failure(env), do_ctx)]

        if k == "skip_items":
            next_env = dict(env)
            prev_n = int(env.get("_skip_n", "0"))
            next_env["_skip_n"] = str(prev_n + int(stmt.data.get("n", 1)))
            return self._compile_seq(rest, next_env, do_ctx=do_ctx)

        if k == "continue":
            if do_ctx.in_for_loop:
                return ["continue"]
            if self._while_rec is not None:
                return [self._format_while_recurse(env)]
            if do_ctx.loop_state_vars is None:
                raise CompileError("`continue` outside loop.", source=self.source, line=line)
            state_tuple = self._state_tuple(do_ctx.loop_state_vars, env)
            if env.get("_skip_loop") == "1":
                return [f"return Bikeshed2Lean.LoopStep.continue_ ({state_tuple}, {env.get('_skip_n', '0')})"]
            return [f"return Bikeshed2Lean.LoopStep.continue_ {state_tuple}"]

        if k == "break":
            if do_ctx.in_for_loop:
                return ["break"]
            if self._while_rec is not None:
                _, mvars, direct_ret, return_type = self._while_rec
                if self.effect == "parse" and direct_ret:
                    return [f"return {self._state_tuple(mvars, env)}"]
                break_expr = f"(Bikeshed2Lean.LoopOutcome.completed {self._state_tuple(mvars, env)} : Bikeshed2Lean.LoopOutcome _ ({return_type}))"
                return [f"return {break_expr}"]
            if do_ctx.loop_state_vars is None:
                raise CompileError("`break` outside loop.", source=self.source, line=line)
            state_tuple = self._state_tuple(do_ctx.loop_state_vars, env)
            if env.get("_skip_loop") == "1":
                return [f"return Bikeshed2Lean.LoopStep.stop ({state_tuple}, 0)"]
            return [f"return Bikeshed2Lean.LoopStep.stop {state_tuple}"]

        if k == "assert":
            assert_lines, next_env = self._emit_mid_assert(stmt, env)
            return assert_lines + self._compile_seq(rest, next_env, do_ctx=do_ctx)

        if k == "let":
            return self._compile_let(stmt, rest, env, do_ctx=do_ctx)

        if k == "set":
            return self._compile_set(stmt, rest, env, do_ctx=do_ctx)

        if k in ("append", "prepend"):
            return self._compile_append(stmt, rest, env, do_ctx=do_ctx, is_prepend=(k == "prepend"))

        if k in ("inc", "dec"):
            return self._compile_inc_dec(stmt, rest, env, is_inc=(k == "inc"), do_ctx=do_ctx)

        if k in ("remove_first", "remove_last", "remove_trim", "remove_all", "empty_list", "replace_at", "swap"):
            return self._compile_mut_op(stmt, rest, env, do_ctx=do_ctx)

        if k == "call_stmt":
            return self._compile_call_stmt(stmt, rest, env, do_ctx=do_ctx)

        if k == "if":
            return self._compile_if(stmt, rest, env, do_ctx=do_ctx)

        if k == "switch":
            return self._compile_switch(stmt, rest, env, do_ctx=do_ctx)

        if k == "switch_assign":
            return self._compile_switch_assign(stmt, rest, env, do_ctx=do_ctx)

        if k == "foreach":
            return self._compile_foreach(stmt, rest, env, do_ctx=do_ctx)

        if k == "foreach_map":
            return self._compile_foreach_map(stmt, rest, env, do_ctx=do_ctx)

        if k == "while":
            return self._compile_while(stmt, rest, env, do_ctx=do_ctx)

        raise CompileError(f"Unsupported statement kind '{k}'.", source=self.source, line=line)

    def _compile_expr_with_int_hint(self, tokens: list[Tok], env: dict[str, str], line: int, *, force_int: bool = False) -> str:
        if force_int:
            next_env = dict(env)
            next_env["_int_arith"] = "1"
            return self.expr.compile_expr(tokens, next_env, line)
        return self.expr.compile_expr(tokens, env, line)

    def _infer_expr_type(self, tokens: list[Tok], env: dict[str, str], explicit_type: str | None) -> str:
        if explicit_type:
            return explicit_type
        text = re.sub(r"^(?:the|a|an)\s+", "", " ".join(token.val.lower() for token in tokens if token.kind == "text").strip())
        full_text = re.sub(r"^(?:the|a|an)\s+", "", " ".join(token.val.lower() for token in tokens if token.kind in ("text", "ref")).strip())
        if "position variable" in full_text or "pointer for" in full_text or "smallest index" in text:
            return "Nat"
        if "converted to" in full_text:
            conv_type = self.expr._resolve_converted_target_type(ExprCompiler._tokens_after_regex(tokens, r"\bconverted\s+to\b"), 0)
            if conv_type and not is_bare_type_ctor(conv_type, self.registry):
                return conv_type
        if text in ("true", "false"):
            return "Bool"
        if "empty string" in full_text:
            return_type = env.get("_ret_ty", "")
            return return_type if is_string_like_type(return_type, env) else "String"
        if text in ("« »", "«»", "empty list", "empty set", "empty ordered set", "empty map", "empty ordered map"):
            return "List"
        if len(tokens) == 1 and tokens[0].kind == "code":
            return "String"
        if len(tokens) == 1 and tokens[0].kind == "cp":
            return "Char"
        if len(tokens) == 1 and tokens[0].kind == "byte":
            return "UInt8"
        if len(tokens) == 1 and tokens[0].kind == "text" and tokens[0].val.isdigit():
            return "Nat"
        if len(tokens) == 1 and tokens[0].kind == "var":
            return env.get(f"_ty_{tokens[0].val}", "")
        for token in tokens:
            if token.kind == "ref":
                symbol = self.registry.resolve_token(token, 0, required=False)
                if symbol is not None:
                    if symbol.kind == "struct":
                        return self.registry.ref_for_lean(symbol)
                    if symbol.kind in ("algorithm", "predicate", "lookup-table", "alias") and symbol.return_type:
                        arg_tys: list[str] = []
                        arg_exprs: list[str] = []
                        for x in tokens:
                            if x is token:
                                continue
                            if x.kind in ("var", "code", "cp", "byte"):
                                arg_tys.append(self.expr._infer_tokens_type([x], env, 0))
                                arg_exprs.append(self.expr._var_expr(x.val, env) if x.kind == "var" else x.val)
                            elif x.kind == "text":
                                for byte_match in re.findall(r"\b(true|false)\b", x.val.lower()):
                                    arg_tys.append("Bool")
                                    arg_exprs.append(byte_match)
                        arg_tys = self.expr._promote_string_like_arg_types(symbol, arg_tys, arg_exprs, env)
                        return instantiate_symbol_return_type(symbol, arg_tys, arg_exprs)
        return ""

    def _compile_let(
        self,
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
    ) -> list[str]:
        vars_: list[str] = stmt.data["vars"]
        var_types: dict[str, str] = stmt.data.get("var_types", {})
        expr_tokens: list[Tok] = stmt.data["expr"]
        line = stmt.line
        next_env = dict(env)
        full_text = " ".join(token.val.lower() for token in expr_tokens if token.kind in ("text", "ref"))

        # Local pointer declaration in `ParseM`: `Let pointer be a pointer for <seq>`
        if self.effect == "parse" and len(vars_) == 1 and vars_[0] == "pointer" and "pointer for" in full_text:
            seq_v = next((token.val for token in expr_tokens if token.kind == "var"), "input")
            seq_expr = env.get(seq_v, sanitize_ident(seq_v))
            seq_type = env.get(f"_ty_{seq_v}", "String")
            chars_var = "inputChars"
            chars_expr = f"{seq_expr}.toList" if seq_type == "String" else seq_expr
            chars_type = "List Char" if seq_type == "String" else (seq_type if seq_type else "")
            chars_ann = f" : {chars_type}" if chars_type else ""
            pointer_var = "pointer"
            next_env["_local_ptr_cs"] = chars_var
            next_env["_local_ptr_cs_expr"] = chars_expr
            self._refresh_local_ptr(next_env, pointer_var)
            lines = [f"let {chars_var}{chars_ann} := {chars_expr}"]
            next_ctx = self._emit_assign("pointer", pointer_var, "0", do_ctx, lines, ty_ann=" : Int")
            lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
            return lines

        # Check if RHS calls a `mut-pos` function (e.g. `result of collecting ... given position`)
        mut_pos_symbol = self._find_call_with_effect(expr_tokens, "mut-pos", line)
        if mut_pos_symbol is not None and len(vars_) == 1:
            return self._compile_mut_pos_let(vars_[0], expr_tokens, mut_pos_symbol, rest, env, line, do_ctx=do_ctx)

        # Check if RHS calls a `mut-queue` (`QueueConsumer`) function
        mut_queue_symbol = self._find_call_with_effect(expr_tokens, "mut-queue", line)
        if mut_queue_symbol is not None and len(vars_) == 1:
            return self._compile_mut_queue_let(vars_[0], expr_tokens, rest, env, line, do_ctx=do_ctx)

        # Check if RHS calls a `state-machine` (e.g. `Let parsed be the result of running the machine parser on ...`)
        sm_symbol = next(
            (
                resolved_symbol
                for token in expr_tokens
                if token.kind == "ref"
                and (resolved_symbol := self.registry.resolve_token(token, line, required=False)) is not None
                and (resolved_symbol.kind == "state-machine" or resolved_symbol.effect == "state-machine")
            ),
            None,
        )
        if sm_symbol is not None and len(vars_) == 1:
            if (sm_symbol.unit_meta or {}).get("has_inv_witness"):
                sm_call, _ = self._compile_named_state_machine_call(sm_symbol, expr_tokens, env, line)
            else:
                sm_call = self.expr.compile_expr(expr_tokens, env, line)
            machine_result_var = "machineResult"
            env_field = (sm_symbol.unit_meta or {}).get("primary_env_field") or "record"
            lean_var = sanitize_ident(vars_[0])
            next_env["_last_errors"] = f"{machine_result_var}.errors"
            lines = [f"let {machine_result_var} := {sm_call}"]
            # If the very next statement is `If <v> is failure, then return failure / throw ...`, branch cleanly!
            if (
                rest
                and rest[0].kind == "if"
                and not rest[0].data["else"]
                and len(rest[0].data["then"]) == 1
                and rest[0].data["then"][0].kind in ("return_failure", "throw")
                and _cond_mentions_var(rest[0].data["cond"], vars_[0])
            ):
                fail_expr = self._wrap_failure(next_env)
                next_env[vars_[0]] = lean_var
                lines.append(f"if !{machine_result_var}.succeeded then")
                lines.append(
                    "  Bikeshed2Lean.MonadParse.fail"
                    if self.effect == "parse"
                    else f"  {self._format_return_stmt(fail_expr, do_ctx)}"
                )
                next_ctx = self._emit_assign(vars_[0], lean_var, f"{machine_result_var}.env.{env_field}", do_ctx, lines)
                lines.extend(self._compile_seq(rest[1:], next_env, do_ctx=next_ctx))
                return lines
            next_env[vars_[0]] = lean_var
            next_ctx = self._emit_assign(vars_[0], lean_var, f"if {machine_result_var}.succeeded then some {machine_result_var}.env.{env_field} else none", do_ctx, lines)
            lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
            return lines

        # Check if RHS calls a `parse`-effect sub-parser (propagates errors in `ParseM`, unwraps failure into `match`)
        parse_symbol = self._find_call_with_effect(expr_tokens, "parse", line)
        if parse_symbol is not None and len(vars_) == 1:
            parse_call = self.expr.compile_expr(expr_tokens, env, line)
            parse_result_var = "parseResult"
            lean_var = sanitize_ident(vars_[0])
            next_env["_last_errors"] = f"{parse_result_var}.errors"
            lines = [f"let {parse_result_var} := {parse_call}"]
            if self.effect == "parse":
                lines.append(f"Bikeshed2Lean.recordErrors {parse_result_var}.errors")
            # If the next statement checks `If <v> is failure, then ...`, unwrap directly into `match`!
            fuse_parse_if = (
                bool(rest)
                and rest[0].kind == "if"
                and not rest[0].data["else"]
                and _cond_mentions_var(rest[0].data["cond"], vars_[0])
                and (
                    (
                        self.effect == "parse"
                        and self._always_exits(rest[0].data["then"])
                        and any(s.kind == "return_failure" for s in rest[0].data["then"])
                    )
                    or (
                        len(rest[0].data["then"]) == 1
                        and rest[0].data["then"][0].kind in ("return", "return_failure", "throw")
                    )
                )
            )
            if fuse_parse_if:
                none_lines = self._compile_seq(rest[0].data["then"], dict(next_env), do_ctx=do_ctx)
                if lean_var in do_ctx.active_muts:
                    lean_var = f"parsed{lean_var[0].upper()}{lean_var[1:]}"
                next_env[vars_[0]] = lean_var
                if parse_symbol.return_type:
                    next_env[f"_ty_{vars_[0]}"] = parse_symbol.return_type
                    next_env[f"_ty_{lean_var}"] = parse_symbol.return_type
                lines.append(f"match {parse_result_var}.value with")
                lines.append(f"| none => {self._indent_expr(none_lines, '  ')}")
                lines.append(f"| some {lean_var} =>")
                parse_pre_mut_lines, sub_do_ctx = self._enter_match_arm_ctx(rest[1:], next_env, lean_var, do_ctx)
                sub = parse_pre_mut_lines + self._compile_seq(rest[1:], next_env, do_ctx=sub_do_ctx)
                lines.extend("  " + lean_line for lean_line in (sub or ["pure ()"]))
                return lines
            next_env[vars_[0]] = lean_var
            if parse_symbol.return_type:
                next_env[f"_ty_{vars_[0]}"] = f"Option {parse_symbol.return_type}"
                next_env[f"_ty_{lean_var}"] = f"Option {parse_symbol.return_type}"
            next_ctx = self._emit_assign(vars_[0], lean_var, f"{parse_result_var}.value", do_ctx, lines)
            lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
            return lines

        # Option-returning call in `ParseM` followed immediately by `If <v> is [not] failure, ...`
        if self.effect == "parse" and len(vars_) == 1:
            opt_symbol = self._find_call_with_effect(expr_tokens, "option", line)
            if opt_symbol is not None:
                call_expr = self.expr.compile_expr(expr_tokens, env, line)
                lean_var = sanitize_ident(vars_[0])
                opt_ret_type = self._infer_expr_type(expr_tokens, env, None) or opt_symbol.return_type
                if opt_ret_type.startswith("Option "):
                    opt_ret_type = opt_ret_type[len("Option ") :].strip()
                if (
                    rest
                    and rest[0].kind == "if"
                    and not rest[0].data["else"]
                    and self._always_exits(rest[0].data["then"])
                    and _cond_mentions_var(rest[0].data["cond"], vars_[0])
                ):
                    if lean_var in do_ctx.active_muts:
                        lean_var = f"parsed{lean_var[0].upper()}{lean_var[1:]}"
                    cond_is_not_fail = _cond_has_text(rest[0].data["cond"], "not")
                    if cond_is_not_fail or any(s.kind == "return_failure" for s in rest[0].data["then"]):
                        some_stmts, none_stmts = (rest[0].data["then"], rest[1:]) if cond_is_not_fail else (rest[1:], rest[0].data["then"])
                        env_some = dict(next_env)
                        env_some[vars_[0]] = lean_var
                        if opt_ret_type:
                            env_some[f"_ty_{vars_[0]}"] = opt_ret_type
                            env_some[f"_ty_{lean_var}"] = opt_ret_type
                        some_pre, some_ctx = self._enter_match_arm_ctx(some_stmts, env_some, lean_var, do_ctx)
                        some_lines = some_pre + self._compile_seq(some_stmts, env_some, do_ctx=some_ctx)
                        none_lines = self._compile_seq(none_stmts, dict(next_env), do_ctx=do_ctx)
                        return self._emit_option_match(call_expr, none_lines, lean_var, some_lines, some_first=cond_is_not_fail)
                next_env[vars_[0]] = lean_var
                if opt_ret_type:
                    next_env[f"_ty_{vars_[0]}"] = f"Option {opt_ret_type}"
                    next_env[f"_ty_{lean_var}"] = f"Option {opt_ret_type}"
                lines = []
                next_ctx = self._emit_assign(vars_[0], lean_var, call_expr, do_ctx, lines)
                lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
                return lines

        # Check if RHS is `result of dequeuing from <queue>` / `dequeue from <queue>`
        rhs_text_lower = " ".join(token.val.lower() for token in expr_tokens if token.kind in ("text", "ref"))
        if ("dequeuing" in rhs_text_lower or "dequeue" in rhs_text_lower) and len(vars_) == 1:
            queue_vars = [token.val for token in expr_tokens if token.kind == "var"]
            if queue_vars:
                queue_var = queue_vars[-1]
                queue_expr = env.get(queue_var, sanitize_ident(queue_var))
                queue_type = env.get(f"_ty_{queue_var}", "")
                elem_type = queue_type[5:].strip() if queue_type.startswith("List ") else ""
                item_v = sanitize_ident(vars_[0])
                queue_sanitized = sanitize_ident(queue_var)
                queue_used = (
                    ((do_ctx.is_subblock or do_ctx.in_for_loop) and queue_sanitized in do_ctx.active_muts)
                    or _stmts_mention_var(rest, queue_var)
                    or (do_ctx.loop_state_vars is not None and queue_var in do_ctx.loop_state_vars)
                )
                if queue_used:
                    next_queue = f"rest{queue_sanitized[0].upper()}{queue_sanitized[1:]}" if queue_sanitized == item_v else queue_sanitized
                else:
                    next_queue = "_"
                next_env[vars_[0]] = item_v
                if queue_used:
                    next_env[queue_var] = next_queue
                if elem_type:
                    next_env[f"_ty_{vars_[0]}"] = f"Option {elem_type}"
                    next_env[f"_ty_{item_v}"] = f"Option {elem_type}"
                    if queue_used:
                        next_env[f"_ty_{next_queue}"] = queue_type
                lines = []
                next_ctx = self._emit_tuple_assign(
                    [(vars_[0], item_v), (queue_var if queue_used else None, next_queue)],
                    f"match {queue_expr} with | [] => (none, []) | head :: tail => (some head, tail)",
                    do_ctx,
                    lines,
                )
                lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
                return lines

        # Check if RHS calls a tuple-returning function whose trailing slots update in-scope vars/state
        if len(vars_) == 1 and not var_types.get(vars_[0]):
            call_symbol = self._find_primary_call_symbol(expr_tokens, line)
            if call_symbol is not None:
                unpacked = self._try_compile_tuple_unpack(
                    call_symbol,
                    expr_tokens,
                    vars_[0],
                    rest,
                    env,
                    line,
                    do_ctx=do_ctx,
                )
                if unpacked is not None:
                    return unpacked

        # Check if any declared variable is compared with `< 0` in `rest` -> use `Int` arithmetic!
        uses_negative = self._vars_compared_below_zero(set(vars_), rest)
        force_int = uses_negative or any(lean_type == "Int" for lean_type in var_types.values())
        rhs_expr = self._compile_expr_with_int_hint(expr_tokens, env, line, force_int=force_int)

        # Record struct-field alias (`Let f be x's field`) or slot alias (`Let x be this's slot`) for write-back!
        if len(vars_) == 1:
            var0 = vars_[0]
            slot_alias = _resolve_this_slot(expr_tokens, self.registry, line)
            if slot_alias is not None and not slot_alias[1]:
                next_env[f"_var_alias_{var0}"] = slot_alias[0]
            elif (
                len(expr_tokens) >= 3
                and expr_tokens[0].kind == "var"
                and expr_tokens[1].kind == "text"
                and expr_tokens[1].val.lstrip().startswith("'s")
                and expr_tokens[2].kind == "ref"
            ):
                field_symbol = self.registry.resolve_token(expr_tokens[2], line, required=False)
                if field_symbol is not None and field_symbol.field_name:
                    obj_v = expr_tokens[0].val
                    obj_expr = env.get(obj_v, sanitize_ident(obj_v))
                    f_type = field_symbol.type or field_symbol.return_type
                    sum_symbol = self.registry.find_sum_type(f_type)
                    # Flow-sensitive narrowing: if `<obj>'s <sum-field>` is known non-opaque/list via proof params, narrow with `match`!
                    if (
                        sum_symbol is not None
                        and sum_symbol.ctors
                        and len(sum_symbol.ctors) == 2
                        and any(re.search(rf"\b{re.escape(obj_expr)}\b", proof_param.type) for proof_param in self.proof_params)
                    ):
                        list_ctor = next((ctor for ctor in sum_symbol.ctors if ctor.is_list), None)
                        other_ctor = next((ctor for ctor in sum_symbol.ctors if not ctor.is_list), None)
                        if list_ctor is not None and other_ctor is not None:
                            lean_v = sanitize_ident(var0)
                            if lean_v in do_ctx.active_muts:
                                lean_v = f"narrowed{lean_v[0].upper()}{lean_v[1:]}"
                            match_hyp = "caseProof"
                            other_pat = f".{other_ctor.ctor} _" if other_ctor.payload_type else f".{other_ctor.ctor}"
                            impossible_proof = self.expr.impossible_sum_branch_proof(sum_symbol, f"{obj_expr}.{field_symbol.field_name}", env)
                            next_env[var0] = lean_v
                            next_env[f"_alias_{var0}"] = f"{obj_v}:{field_symbol.field_name}:.{list_ctor.ctor}"
                            if list_ctor.payload_type:
                                next_env[f"_ty_{var0}"] = list_ctor.payload_type
                                next_env[f"_ty_{lean_v}"] = list_ctor.payload_type
                            pre_mut_lines, sub_do_ctx = self._enter_match_arm_ctx(rest, next_env, lean_v, do_ctx)
                            sub = pre_mut_lines + self._compile_seq(rest, next_env, do_ctx=sub_do_ctx)
                            match_lines = [
                                f"match {match_hyp} : {obj_expr}.{field_symbol.field_name} with",
                                f"| {other_pat} => {impossible_proof}",
                                f"| .{list_ctor.ctor} {lean_v} =>",
                            ]
                            match_lines.extend("  " + lean_line for lean_line in sub)
                            return match_lines
                    next_env[f"_alias_{var0}"] = f"{obj_v}:{field_symbol.field_name}"

        let_lines: list[str] = []
        next_ctx = do_ctx
        skipped_dead_none = False
        for v in vars_:
            lean_v = sanitize_ident(v)
            v_type = "Int" if force_int else (
                self._infer_expr_type(expr_tokens, env, var_types.get(v))
                or self.expr._infer_tokens_type(expr_tokens, env, line)
            )
            if self.effect == "parse":
                # Infer type for `let x := none` from subsequent assignments in `rest`.
                # If the next `if`/`else` unconditionally assigns `x` before any read on both branches,
                # give `x` the unwrapped inner type `T` (so `let x := none` drops cleanly as dead).
                skip_dead_none = False
                if rhs_expr == "none" and not v_type:
                    inferred_opt = self._infer_null_var_type(v, rest, next_env, line)
                    if inferred_opt:
                        if self._is_dead_none_let(stmt, rest) == v:
                            v_type = inferred_opt
                            skip_dead_none = True
                            skipped_dead_none = True
                        else:
                            v_type = f"Option {inferred_opt}"
                if rhs_expr == "[]" and v_type in ("", "List"):
                    inferred_elem = self._infer_empty_list_elem_type(v, rest, next_env, line)
                    if inferred_elem:
                        v_type = f"List {inferred_elem}"
                if skip_dead_none:
                    next_env[v] = lean_v
                    if v_type:
                        next_env[f"_ty_{v}"] = v_type
                        next_env[f"_ty_{lean_v}"] = v_type
                    continue
            if rhs_expr in ('""', "StringLike.empty") and _var_appends_code_units(v, rest):
                acc_type = self.ret_type if (self.ret_type and self.ret_type != "String") else "List UInt16"
                init_empty = (
                    f"(Bikeshed2Lean.SeqLike.empty : {acc_type})"
                    if seq_like_elem_type(acc_type, self.registry) is not None
                    else "[]"
                )
                next_ctx = self._emit_assign(v, lean_v, init_empty, next_ctx, let_lines, ty_ann=f" : {acc_type}")
                next_env[v] = lean_v
                next_env[f"_ty_{v}"] = acc_type
                next_env[f"_ty_{lean_v}"] = acc_type
                next_env[f"_cu_acc_{v}"] = "1"
                continue
            # Refinement-type string accumulator (`let output : Refined := ⟨"", rfl⟩`)
            ret_ref = self.registry.find_refined_type(self.ret_type) if self.ret_type else None
            exp_ref = self.registry.find_refined_type(v_type) if v_type else None
            if rhs_expr in ('""', "StringLike.empty") and (
                (exp_ref is not None and (exp_ref.refined_base or "String") == "String")
                or (
                    ret_ref is not None
                    and (ret_ref.refined_base or "String") == "String"
                    and self._stmts_return_var(rest, v)
                )
            ):
                acc_return_type = v_type if exp_ref is not None else self.ret_type
                next_ctx = self._emit_assign(v, lean_v, '⟨"", rfl⟩', next_ctx, let_lines, ty_ann=f" : {acc_return_type}")
                next_env[v] = lean_v
                next_env[f"_ty_{v}"] = acc_return_type
                next_env[f"_ty_{lean_v}"] = acc_return_type
                continue
            if rhs_expr.isdigit() and self._var_checked_null(v, rest):
                next_ctx = self._emit_assign(v, lean_v, f"some {rhs_expr}", next_ctx, let_lines, ty_ann=" : Option Nat")
                next_env[v] = lean_v
                next_env[f"_ty_{v}"] = "Option Nat"
                next_env[f"_ty_{lean_v}"] = "Option Nat"
                continue
            type_annotation = f" : {v_type}" if v_type and v_type not in ("List", "") and rhs_expr in ("[]", "none", "StringLike.empty") else (" : Int" if force_int else "")
            next_ctx = self._emit_assign(v, lean_v, rhs_expr, next_ctx, let_lines, ty_ann=type_annotation)
            next_env[v] = lean_v
            if v_type:
                next_env[f"_ty_{v}"] = v_type
                next_env[f"_ty_{lean_v}"] = v_type
        sub = self._compile_seq(rest, next_env, do_ctx=next_ctx)
        if self.effect == "parse" and not skipped_dead_none and len(vars_) == 1 and rhs_expr == "none":
            initial_lean_var = next_env[vars_[0]]
            if not any(re.search(rf"\b{re.escape(initial_lean_var)}\b", lean_line) for lean_line in sub):
                return sub
        let_lines.extend(sub)
        return let_lines

    @staticmethod
    def _stmts_return_var(stmts: list[Stmt], var_name: str) -> bool:
        for stmt in stmts:
            if stmt.kind == "return":
                elem_type = stmt.data.get("expr") or []
                if len(elem_type) == 1 and elem_type[0].kind == "var" and elem_type[0].val == var_name:
                    return True
            elif stmt.kind == "if" and (
                ImperativeCompiler._stmts_return_var(stmt.data["then"], var_name)
                or ImperativeCompiler._stmts_return_var(stmt.data["else"], var_name)
            ):
                return True
            elif stmt.kind == "switch" and any(
                ImperativeCompiler._stmts_return_var(arm["body"], var_name) for arm in stmt.data["arms"]
            ):
                return True
            elif stmt.kind in ("while", "foreach", "foreach_map") and ImperativeCompiler._stmts_return_var(stmt.data["body"], var_name):
                return True
        return False

    def _emit_alias_writeback(
        self,
        var_name: str,
        new_val_expr: str,
        next_env: dict[str, str],
        lines: list[str],
        do_ctx: _DoContext,
    ) -> _DoContext:
        """If `var_name` aliases a struct field (`_alias_v = obj:fld[:.ctor]`) or another var (`_var_alias_v = orig`), write back."""
        # Shadowing `var_name` invalidates any direct parameter invariant hypothesis on its initial value;
        # keep `_inv_hyp_<v>` in `env2` so `_inv_proof()` can still derive the updated invariant from it.
        next_env[f"_inv_stale_{sanitize_ident(var_name)}"] = "1"
        field_alias = next_env.get(f"_alias_{var_name}")
        if field_alias and ":" in field_alias:
            parts = field_alias.split(":")
            obj_var, field_name = parts[0], parts[1]
            ctor_wrap = parts[2] if len(parts) >= 3 else ""
            obj_expr = next_env.get(obj_var, sanitize_ident(obj_var))
            new_obj = sanitize_ident(obj_var)
            val_expr = f"{ctor_wrap} {new_val_expr}" if ctor_wrap else new_val_expr
            do_ctx = self._emit_assign(obj_var, new_obj, f"{{ {obj_expr} with {field_name} := {val_expr} }}", do_ctx, lines)
            next_env[obj_var] = new_obj
            next_env[f"_inv_stale_{sanitize_ident(obj_var)}"] = "1"
        var_alias = next_env.get(f"_var_alias_{var_name}")
        if var_alias:
            alias_lean_var = sanitize_ident(var_alias)
            if alias_lean_var in do_ctx.active_muts:
                lines.append(f"{alias_lean_var} := {new_val_expr}")
                next_env[var_alias] = alias_lean_var
            else:
                next_env[var_alias] = new_val_expr
            next_env[f"_inv_stale_{alias_lean_var}"] = "1"
        return do_ctx

    def _find_call_with_effect(self, tokens: list[Tok], effect: str, line: int) -> Symbol | None:
        for token in tokens:
            if token.kind == "ref":
                symbol = self.registry.resolve_token(token, line, required=False)
                if symbol is not None and symbol.effect == effect:
                    return symbol
        return None

    def _find_primary_call_symbol(self, tokens: list[Tok], line: int) -> Symbol | None:
        """Find the primary called algorithm/member symbol in `toks`, if any."""
        clean = [token for token in tokens if token.kind != "text" or token.val.strip(" .")]
        while clean and clean[0].kind == "text":
            char = re.sub(r"^(?:the|a|an)(?:\s+|$)", "", clean[0].val, flags=re.I).strip()
            if char != clean[0].val:
                clean = ([Tok("text", char)] if char else []) + clean[1:]
            else:
                break
        pos_call = self.expr._match_member_call_prefix(clean, line)
        if pos_call is not None:
            _, member_symbol, _ = pos_call
            if member_symbol.kind in ("algorithm", "predicate", "lookup-table", "alias"):
                return member_symbol
            return None
        for idx, token in enumerate(clean):
            if token.kind == "ref":
                if any(x.kind != "text" for x in clean[:idx]):
                    break
                prefix_clause = " ".join(x.val.lower() for x in clean[:idx] if x.kind == "text").strip()
                if prefix_clause and not re.match(r"^(?:result\s+of(?:\s+running(?:\s+the)?)?|running(?:\s+the)?|value\s+of)$", prefix_clause):
                    break
                resolved_symbol = self.registry.resolve_token(token, line, required=False)
                if resolved_symbol is not None and resolved_symbol.kind in ("algorithm", "predicate", "lookup-table", "alias"):
                    return resolved_symbol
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
            v_type = env.get(f"_ty_{var_name}", "").strip()
            if v_type and any(
                v_type == rp.strip() or v_type.split(".")[-1] == rp.strip().split(".")[-1]
                for rp in ret_parts[1:]
            ):
                return True
        return False

    def _stmts_index_var(self, stmts: list[Stmt], var_name: str) -> bool:
        for stmt in stmts:
            for val in stmt.data.values():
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
        call_symbol: Symbol,
        expr_tokens: list[Tok],
        bind_var: str | None,
        rest: list[Stmt],
        env: dict[str, str],
        line: int,
        *,
        do_ctx: _DoContext,
    ) -> list[str] | None:
        """Unpack a tuple-returning call `R × T_1 × ... × T_k`, updating in-scope mutable vars matching `T_1..T_k`."""
        if call_symbol.effect in ("mut-pos", "mut-queue", "state-machine", "parse"):
            return None
        return_type = (
            self.expr._infer_tokens_type(expr_tokens, env, line)
            or self._infer_expr_type(expr_tokens, env, None)
            or call_symbol.return_type
        )
        ret_parts = split_product_type(return_type) if return_type else []
        if len(ret_parts) < 2:
            return None
        if bind_var is not None and self._stmts_index_var(rest, bind_var):
            return None

        # Candidate mutable variables passed in `expr_toks` (plus active state struct if any)
        candidate_vars: list[str] = []
        for token in expr_tokens:
            if token.kind == "var" and token.val in env and token.val not in candidate_vars:
                candidate_vars.append(token.val)
        if self.state_struct_var and self.state_struct_var in env and self.state_struct_var not in candidate_vars:
            candidate_vars.append(self.state_struct_var)

        used_candidates: set[str] = set()
        slot_matches: list[str | None] = []
        for slot_type in ret_parts[1:]:
            clean_stmt = slot_type.strip()
            hit: str | None = None
            for case_var in candidate_vars:
                if case_var in used_candidates:
                    continue
                checked_type = env.get(f"_ty_{case_var}", "").strip()
                if not checked_type:
                    continue
                if checked_type == clean_stmt or checked_type.split(".")[-1] == clean_stmt.split(".")[-1]:
                    hit = case_var
                    break
            if hit is not None:
                used_candidates.add(hit)
            slot_matches.append(hit)

        # Require at least one matched mutable var (otherwise `bind_var` probably wants the raw tuple!)
        if not any(match is not None for match in slot_matches):
            return None

        call_expr = self.expr.compile_expr(expr_tokens, env, line)
        next_env = dict(env)
        slots: list[tuple[str | None, str]] = []
        used_names: set[str] = set()
        # Slot 0: primary return value
        if bind_var is not None and (
            do_ctx.is_subblock
            or do_ctx.in_for_loop
            or self._var_is_live_after(bind_var, rest, env, do_ctx.loop_state_vars)
        ):
            lean_var = sanitize_ident(bind_var)
            slots.append((bind_var, lean_var))
            used_names.add(lean_var)
            next_env[bind_var] = lean_var
            next_env[f"_ty_{bind_var}"] = ret_parts[0]
            next_env[f"_ty_{lean_var}"] = ret_parts[0]
        else:
            slots.append((None, "_"))

        # Trailing slots: updated state / queue variables
        lines: list[str] = []
        writebacks: list[tuple[str, str]] = []
        for mut_var in slot_matches:
            live_mut_var = mut_var is not None and (
                ((do_ctx.is_subblock or do_ctx.in_for_loop) and sanitize_ident(mut_var) in do_ctx.active_muts)
                or self._var_is_live_after(mut_var, rest, env, do_ctx.loop_state_vars)
            )
            if mut_var is not None and live_mut_var:
                next_var = sanitize_ident(mut_var)
                if next_var in used_names:
                    next_var = f"next{next_var[0].upper()}{next_var[1:]}"
                slots.append((mut_var, next_var))
                used_names.add(next_var)
                next_env[mut_var] = next_var
                if env.get(f"_ty_{mut_var}"):
                    next_env[f"_ty_{next_var}"] = env[f"_ty_{mut_var}"]
                writebacks.append((mut_var, next_var))
            else:
                slots.append((None, "_"))

        next_ctx = self._emit_tuple_assign(slots, call_expr, do_ctx, lines)
        for mut_var, next_var in writebacks:
            next_ctx = self._emit_alias_writeback(mut_var, next_var, next_env, lines, next_ctx)
        lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
        return lines

    def _compile_mut_pos_let(
        self,
        var_name: str,
        expr_tokens: list[Tok],
        symbol: Symbol,
        rest: list[Stmt],
        env: dict[str, str],
        line: int,
        *,
        do_ctx: _DoContext,
    ) -> list[str]:
        """Compile `Let <var> be the result of <mut-pos-call> ... given <pos>` updating `pos`."""
        var_names = [token.val for token in expr_tokens if token.kind == "var"]
        pos_var = var_names[-1] if var_names else "position"
        seq_var = var_names[-2] if len(var_names) >= 2 else "input"
        pred_expr = self._extract_inline_char_pred(expr_tokens, env, line)
        fn = self.expr._function_name_for(symbol)
        seq_expr = env.get(seq_var, sanitize_ident(seq_var))
        pos_expr = env.get(pos_var, sanitize_ident(pos_var))

        res_v = sanitize_ident(var_name)
        pos_base = sanitize_ident(pos_var)
        is_collect_while = bool(symbol.unit_meta and symbol.unit_meta.get("collect_while"))
        collect_while_pred = pred_expr or (symbol.unit_meta.get("fixed_pred") if symbol.unit_meta else None)
        if is_collect_while and collect_while_pred and self._while_rec is not None:
            # Keep pre-call `pos_e` distinct from post-call `new_pos` so `progressLe`/`progressLt` can reference both.
            cand_pos = f"next{pos_base[0].upper()}{pos_base[1:]}"
            new_pos = f"after{pos_base[0].upper()}{pos_base[1:]}" if pos_expr == cand_pos else cand_pos
        else:
            new_pos = pos_base
        next_env = dict(env)
        next_env[var_name] = res_v
        next_env[pos_var] = new_pos
        seq_type = env.get(f"_ty_{seq_var}", "")
        if symbol.return_type:
            explicit_param_list = explicit_params(symbol.params)
            arg_tys = (["", seq_type, "Nat"] if len(explicit_param_list) == 3 else [seq_type, "Nat"]) if seq_type else []
            res_type = instantiate_symbol_return_type(symbol, arg_tys)
            next_env[f"_ty_{var_name}"] = res_type
            next_env[f"_ty_{res_v}"] = res_type

        if pred_expr is not None:
            call = f"{fn} ({pred_expr}) {seq_expr} {pos_expr}"
        else:
            call = f"{fn} {seq_expr} {pos_expr}"

        next_ctx = do_ctx
        if is_collect_while and collect_while_pred and self._while_rec is not None:
            seq_list_expr = to_chars_expr(seq_expr, seq_type, env)
            lines = [f"let collected := {call}"]
            next_ctx = self._emit_assign(var_name, res_v, "collected.1", do_ctx, lines)
            lines.extend([
                f"let {new_pos} := collected.2",
                f"have : {pos_expr} ≤ {new_pos} := Bikeshed2Lean.collectWhile_ge ({collect_while_pred}) {seq_list_expr} {pos_expr}",
            ])
            if self._while_skip_invariant is not None:
                skip_pred, skip_seq, skip_pos, invariant_name = self._while_skip_invariant
                if pos_var == skip_pos and collect_while_pred == f"fun char => !({skip_pred} char)":
                    lines.append(
                        f"have : {pos_expr} < {new_pos} := Bikeshed2Lean.collectWhile_gt_of_pred ({collect_while_pred}) {skip_seq} {pos_expr} loopCondition (by simp [{invariant_name} loopCondition])"
                    )
        else:
            pos_used = (
                ((do_ctx.is_subblock or do_ctx.in_for_loop) and pos_base in do_ctx.active_muts)
                or _stmts_mention_var(rest, pos_var)
                or (do_ctx.loop_state_vars is not None and pos_var in do_ctx.loop_state_vars)
                or (self.effect == "mut-pos" and pos_var == self.mut_pos_var)
            )
            lines = []
            next_ctx = self._emit_tuple_assign(
                [(var_name, res_v), (pos_var if pos_used else None, new_pos)],
                call,
                do_ctx,
                lines,
            )
        lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
        return lines

    def _extract_inline_char_pred(self, tokens: list[Tok], env: dict[str, str], line: int) -> str | None:
        """Extract `that are [not] [equal to] <cp/var/set-ref>` into `fun char => ...`."""
        text = " ".join(token.val.lower() for token in tokens if token.kind == "text")
        if "that are" not in text:
            return None
        after = self.expr._tokens_after_regex(tokens, r"\bthat\s+are\b")
        # Stop at `from <var>` / `within <var>`
        before_from = self.expr._tokens_before_regex(after, r"\b(?:from|within)\b")
        negated = any(token.kind == "text" and re.search(r"\bnot\b", token.val, flags=re.I) for token in before_from)
        is_eq = any(
            token.kind in ("text", "ref") and re.search(r"\bequal\s+to\b|\bequal$", token.val, flags=re.I)
            for token in before_from
        )
        # Check for `<var>`, `<cp>`, or `<set-ref>`
        for token in before_from:
            if token.kind == "var":
                var_expr = env.get(token.val, sanitize_ident(token.val))
                if is_eq:
                    return f"fun char => char != {var_expr}" if negated else f"fun char => char == {var_expr}"
                return (
                    f"fun char => !(Bikeshed2Lean.isIdentical (char) ({var_expr}))"
                    if negated
                    else f"fun char => (Bikeshed2Lean.isIdentical (char) ({var_expr}))"
                )
            if token.kind == "cp":
                code_point_val = int(token.meta["int"])
                if env_char_like_set(env):
                    if is_eq:
                        return f"fun char => CharLike.toNat char != 0x{code_point_val:04X}" if negated else f"fun char => CharLike.toNat char == 0x{code_point_val:04X}"
                    return (
                        f"fun char => !(Bikeshed2Lean.isIdentical (CharLike.toNat char) (0x{code_point_val:04X}))"
                        if negated
                        else f"fun char => (Bikeshed2Lean.isIdentical (CharLike.toNat char) (0x{code_point_val:04X}))"
                    )
                cond_expr = lean_char(code_point_val)
                if is_eq:
                    return f"fun char => char != {cond_expr}" if negated else f"fun char => char == {cond_expr}"
                return (
                    f"fun char => !(Bikeshed2Lean.isIdentical (char) ({cond_expr}))"
                    if negated
                    else f"fun char => (Bikeshed2Lean.isIdentical (char) ({cond_expr}))"
                )
            if token.kind == "ref":
                ref_symbol = self.registry.resolve_token(token, line, required=False)
                if ref_symbol is not None and ref_symbol.kind in ("set", "predicate"):
                    pred_fn = self.expr._function_name_for(ref_symbol)
                    return f"fun char => !({pred_fn} char)" if negated else pred_fn
        return None

    def _compile_mut_queue_let(
        self,
        var_name: str,
        expr_tokens: list[Tok],
        rest: list[Stmt],
        env: dict[str, str],
        line: int,
        *,
        do_ctx: _DoContext,
    ) -> list[str]:
        """Compile a `QueueConsumer` (`effect=mut-queue`) step, binding output, optional error, remaining queue, and progress proof."""
        var_names = [token.val for token in expr_tokens if token.kind == "var"]
        if len(var_names) < 3:
            raise CompileError(
                f"Expected 3 `<var>`s (queue, consumer, output) in mut-queue call: {tokens_to_str(expr_tokens)}",
                source=self.source,
                line=line,
            )
        queue_var, cons_var, out_var = var_names[0], var_names[1], var_names[2]
        queue_expr = env.get(queue_var, sanitize_ident(queue_var))
        cons_expr = env.get(cons_var, sanitize_ident(cons_var))
        out_expr = env.get(out_var, sanitize_ident(out_var))
        result_var = "queueResult"
        new_out = sanitize_ident(out_var)
        next_err_var = sanitize_ident(var_name)
        next_queue = sanitize_ident(queue_var)
        next_env = dict(env)
        next_env[out_var] = new_out
        next_env[var_name] = next_err_var
        next_env[queue_var] = next_queue
        next_env[f"_ty_{var_name}"] = "Option Nat"
        next_env[f"_ty_{next_err_var}"] = "Option Nat"
        # Unpack both progress conjuncts anonymously BEFORE shadowing `q_e` so `decreasing_by` sees pre-step progress with zero unused-variable warnings.
        lines = [
            f"let {result_var} := ({cons_expr}).run {queue_expr}",
            f"have := (({cons_expr}).progress {queue_expr}).1",
            f"have := (({cons_expr}).progress {queue_expr}).2",
        ]
        next_ctx = self._emit_assign(out_var, new_out, f"{out_expr} ++ {result_var}.1", do_ctx, lines)
        next_ctx = self._emit_assign(var_name, next_err_var, f"{result_var}.2.1", next_ctx, lines)
        next_ctx = self._emit_assign(queue_var, next_queue, f"{result_var}.2.2", next_ctx, lines)
        lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
        return lines

    def _var_checked_null(self, var_name: str, stmts: list[Stmt]) -> bool:
        def _cond_checks_null(cond: Any) -> bool:
            if isinstance(cond, tuple) and len(cond) == 2:
                tag, val = cond
                if tag == "raw":
                    for idx, token in enumerate(val):
                        if isinstance(token, Tok) and token.kind == "var" and token.val == var_name:
                            next_tok = val[idx + 1] if idx + 1 < len(val) else None
                            if isinstance(next_tok, Tok) and next_tok.kind == "text":
                                if re.match(r"^\s*is\s+(?:not\s+)?(?:null|non-null)\b", next_tok.val, flags=re.I):
                                    return True
                                if re.match(r"^\s*is(?:\s+not)?\s*$", next_tok.val, flags=re.I):
                                    after_tok = val[idx + 2] if idx + 2 < len(val) else None
                                    if isinstance(after_tok, Tok) and after_tok.val.strip().lower() in ("null", "non-null"):
                                        return True
                elif tag in ("and", "or"):
                    return any(_cond_checks_null(s) for s in val)
            return False

        for stmt in stmts:
            if stmt.kind == "while":
                if _cond_checks_null(stmt.data["cond"]) or self._var_checked_null(var_name, stmt.data["body"]):
                    return True
            elif stmt.kind == "if":
                if _cond_checks_null(stmt.data["cond"]) or self._var_checked_null(var_name, stmt.data["then"]) or self._var_checked_null(var_name, stmt.data["else"]):
                    return True
            elif stmt.kind in ("foreach", "foreach_map"):
                if self._var_checked_null(var_name, stmt.data["body"]):
                    return True
        return False

    def _vars_compared_below_zero(self, target_vars: set[str], stmts: list[Stmt]) -> bool:
        for stmt in stmts:
            if stmt.kind == "if":
                cond = stmt.data["cond"]
                if isinstance(cond, tuple) and cond[0] == "raw":
                    cond_tokens: list[Tok] = cond[1]
                    text = " ".join(token.val.lower() for token in cond_tokens if token.kind == "text")
                    if "less than 0" in text and any(token.kind == "var" and token.val in target_vars for token in cond_tokens):
                        return True
                if self._vars_compared_below_zero(target_vars, stmt.data["then"]) or self._vars_compared_below_zero(target_vars, stmt.data["else"]):
                    return True
            elif stmt.kind in ("while", "foreach", "foreach_map"):
                if self._vars_compared_below_zero(target_vars, stmt.data["body"]):
                    return True
        return False

    def _compile_set(
        self,
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
    ) -> list[str]:
        target_tokens: list[Tok] = stmt.data["target"]
        expr_tokens: list[Tok] = stmt.data["expr"]
        line = stmt.line

        # Check if RHS calls a `mut-queue` (`QueueConsumer`) function (e.g. `Set err to result of running consumer with q, enc, out`)
        mut_queue_symbol = self._find_call_with_effect(expr_tokens, "mut-queue", line)
        if mut_queue_symbol is not None and len(target_tokens) == 1 and target_tokens[0].kind == "var":
            return self._compile_mut_queue_let(
                target_tokens[0].val,
                expr_tokens,
                rest,
                env,
                line,
                do_ctx=do_ctx,
            )

        rhs_expr = self.expr.compile_expr(expr_tokens, env, line)

        # Bare state-struct field assignment (`Set <a>state field</a> to <expr>`)
        if len(target_tokens) == 1 and target_tokens[0].kind == "ref":
            field_symbol = self.registry.resolve_token(target_tokens[0], line, required=False)
            state_var = env.get("_state_struct_var")
            state_type = env.get("_state_struct_type", "")
            if (
                field_symbol is not None
                and field_symbol.field_name
                and state_var
                and field_symbol.member_of
                and field_symbol.member_of.split(".")[-1] == state_type.split(".")[-1]
            ):
                state_expr = env.get(state_var, sanitize_ident(state_var))
                field_type = field_symbol.type or field_symbol.return_type
                coerced_rhs = _coerce_rhs_to_type(rhs_expr, expr_tokens, field_type, env, self.expr, line)
                next_state = sanitize_ident(state_var)
                next_env = dict(env)
                next_env[state_var] = next_state
                next_env[f"_field_val_{next_state}_{field_symbol.field_name}"] = coerced_rhs
                lines: list[str] = []
                next_ctx = self._emit_assign(state_var, next_state, f"{{ {state_expr} with {field_symbol.field_name} := {coerced_rhs} }}", do_ctx, lines)
                lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
                return lines

        # Normalize `<a>this</a>'s <slot-ref>[...]` into `[Tok("var", slot_var)] + tail`
        slot_hit = _resolve_this_slot(target_tokens, self.registry, line)
        if slot_hit is not None:
            target_tokens = [Tok("var", slot_hit[0])] + slot_hit[1]

        # Struct field assignment: `<obj>'s <field-ref>`
        if len(target_tokens) >= 2 and target_tokens[0].kind == "var" and target_tokens[1].kind == "text" and target_tokens[1].val.lstrip().startswith("'s"):
            obj_var = target_tokens[0].val
            obj_expr = env.get(obj_var, sanitize_ident(obj_var))
            field_ref = next((token for token in target_tokens[1:] if token.kind == "ref"), None)
            field_name = None
            field_type = ""
            if field_ref is not None:
                field_symbol = self.registry.resolve_token(field_ref, line, required=False)
                if field_symbol is not None and field_symbol.field_name:
                    field_name = field_symbol.field_name
                    field_type = field_symbol.type or field_symbol.return_type
            if field_name is None:
                raw_field = " ".join(token.val for token in target_tokens[1:] if token.kind in ("text", "ref")).replace("'s", "").strip()
                field_name = sanitize_ident(raw_field)
            coerced_rhs = _coerce_rhs_to_type(rhs_expr, expr_tokens, field_type, env, self.expr, line)
            new_v = sanitize_ident(obj_var)
            next_env = dict(env)
            next_env[obj_var] = new_v
            next_env[f"_field_val_{new_v}_{field_name}"] = coerced_rhs
            lines = []
            next_ctx = self._emit_assign(obj_var, new_v, f"{{ {obj_expr} with {field_name} := {coerced_rhs} }}", do_ctx, lines)
            next_ctx = self._emit_alias_writeback(obj_var, new_v, next_env, lines, next_ctx)
            lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
            return lines

        # Indexed list assignment (`<arr>[<idx>]`) vs map assignment (`<map>[<key>]`)
        if len(target_tokens) >= 2 and target_tokens[0].kind == "var" and target_tokens[1].kind == "text" and "[" in target_tokens[1].val:
            arr_var = target_tokens[0].val
            arr_expr = env.get(arr_var, sanitize_ident(arr_var))
            arr_type = env.get(f"_ty_{arr_var}", "")
            is_indexed_list = self.effect == "parse" or (arr_type.startswith("List ") and "×" not in arr_type)
            if is_indexed_list and target_tokens[1].val.startswith("["):
                idx_expr = self._extract_bracket_index_expr(target_tokens, env, line)
                elem_type = arr_type[5:].strip() if arr_type.startswith("List ") else ""
                list_rhs = _coerce_rhs_to_type(rhs_expr, expr_tokens, elem_type, env, self.expr, line) if elem_type else rhs_expr
                new_v = sanitize_ident(arr_var)
                next_env = dict(env)
                next_env[arr_var] = new_v
                lines = []
                next_ctx = self._emit_assign(arr_var, new_v, f"{arr_expr}.set ({idx_expr}) ({list_rhs})", do_ctx, lines)
                next_ctx = self._emit_alias_writeback(arr_var, new_v, next_env, lines, next_ctx)
                lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
                return lines
            if len(target_tokens) >= 3:
                key_expr = self.expr.compile_expr([target_tokens[2]], env, line)
                new_v = sanitize_ident(arr_var)
                next_env = dict(env)
                next_env[arr_var] = new_v
                lines = []
                next_ctx = self._emit_assign(
                    arr_var,
                    new_v,
                    f"if {arr_expr}.any (fun entry => entry.1 == {key_expr}) then {arr_expr}.map (fun entry => if entry.1 == {key_expr} then ({key_expr}, {rhs_expr}) else entry) else {arr_expr} ++ [({key_expr}, {rhs_expr})]",
                    do_ctx,
                    lines,
                )
                next_ctx = self._emit_alias_writeback(arr_var, new_v, next_env, lines, next_ctx)
                lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
                return lines

        v = next((token.val for token in target_tokens if token.kind == "var"), None)
        if v is None:
            raise CompileError(f"Expected `<var>` on LHS of Set: {tokens_to_str(target_tokens)}", source=self.source, line=line)
        target_type = env.get(f"_ty_{v}", "")
        # In `ParseM`, fuse `set v := opt_expr; if v is failure/null then <exit>` into `match opt_expr with | none => <exit> | some v => ...`
        if self.effect == "parse":
            rhs_type = self.expr._infer_tokens_type(expr_tokens, env, line)
            if (
                rhs_type.startswith("Option ")
                and rest
                and rest[0].kind == "if"
                and not rest[0].data["else"]
                and self._always_exits(rest[0].data["then"])
                and _cond_mentions_var(rest[0].data["cond"], v)
            ):
                chk_env = dict(env)
                chk_env[v] = "__chk__"
                chk_cond = self.expr.compile_cond(rest[0].data["cond"], chk_env, rest[0].line)
                if chk_cond.strip() in ("(__chk__.isNone)", "__chk__.isNone"):
                    new_v = sanitize_ident(v)
                    inner_type = rhs_type[len("Option ") :].strip()
                    eff_inner = target_type if (target_type and not target_type.startswith("Option ")) else inner_type
                    fail_lines = self._compile_seq(rest[0].data["then"], dict(env), do_ctx=do_ctx)
                    next_env = dict(env)
                    pre_lines: list[str] = []
                    if new_v in do_ctx.active_muts:
                        bound_v = f"unwrapped{new_v[0].upper()}{new_v[1:]}"
                        assign_rhs = f"some {bound_v}" if target_type.startswith("Option ") else bound_v
                        pre_lines.append(f"{new_v} := {assign_rhs}")
                        next_env[v] = new_v
                        sub_ctx = do_ctx
                    else:
                        bound_v = new_v
                        next_env[v] = new_v
                        if eff_inner:
                            next_env[f"_ty_{v}"] = eff_inner
                            next_env[f"_ty_{new_v}"] = eff_inner
                        pre_lines, sub_ctx = self._enter_match_arm_ctx(rest[1:], next_env, bound_v, do_ctx)
                    sub = pre_lines + self._compile_seq(rest[1:], next_env, do_ctx=sub_ctx)
                    some_pat = f"({bound_v} : {eff_inner})" if (eff_inner and inner_type != eff_inner and "if " in inner_type) else bound_v
                    return self._emit_option_match(rhs_expr, fail_lines, some_pat, sub)
        rhs_expr = _coerce_rhs_to_type(rhs_expr, expr_tokens, target_type, env, self.expr, line)
        new_v = sanitize_ident(v)
        next_env = dict(env)
        next_env[v] = new_v
        if target_type:
            next_env[f"_ty_{new_v}"] = target_type
        else:
            inf_type = self.expr._infer_tokens_type(expr_tokens, env, line) or self._infer_expr_type(expr_tokens, env, None)
            if inf_type:
                next_env[f"_ty_{v}"] = inf_type
                next_env[f"_ty_{new_v}"] = inf_type
        lines = []
        next_ctx = self._emit_assign(v, new_v, rhs_expr, do_ctx, lines)
        next_ctx = self._emit_alias_writeback(v, new_v, next_env, lines, next_ctx)
        lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
        return lines

    def _compile_append(
        self,
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
        is_prepend: bool = False,
    ) -> list[str]:
        expr_tokens: list[Tok] = stmt.data["expr"]
        target_tokens: list[Tok] = stmt.data["target"]
        symbol: Symbol | None = stmt.data.get("sym")
        line = stmt.line

        target_var = next((token.val for token in target_tokens if token.kind == "var"), None)
        if target_var is None:
            raise CompileError(f"Expected target `<var>` in Append/Prepend: {tokens_to_str(target_tokens)}", source=self.source, line=line)
        target_expr = env.get(target_var, sanitize_ident(target_var))
        target_type = env.get(f"_ty_{target_var}", "")
        val_expr = self.expr.compile_expr(expr_tokens, env, line)
        new_v = sanitize_ident(target_var)
        next_env = dict(env)
        next_env[target_var] = new_v

        rhs = self._compile_append_rhs(target_expr, target_type, val_expr, expr_tokens, symbol, env, line, is_prepend=is_prepend)
        lines: list[str] = []
        next_ctx = self._emit_assign(target_var, new_v, rhs, do_ctx, lines)
        next_ctx = self._emit_alias_writeback(target_var, new_v, next_env, lines, next_ctx)
        lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
        return lines

    def _compile_inc_dec(
        self,
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        is_inc: bool,
        do_ctx: _DoContext,
    ) -> list[str]:
        target_tokens: list[Tok] = stmt.data["target"]
        expr_tokens: list[Tok] = stmt.data["expr"]
        line = stmt.line
        delta = self.expr.compile_expr(expr_tokens, env, line)
        op = "+" if is_inc else "-"

        # Bare state-struct field inc/dec (`Increase <a>state field</a> by one`)
        if len(target_tokens) == 1 and target_tokens[0].kind == "ref":
            field_symbol = self.registry.resolve_token(target_tokens[0], line, required=False)
            state_var = env.get("_state_struct_var")
            state_type = env.get("_state_struct_type", "")
            if (
                field_symbol is not None
                and field_symbol.field_name
                and state_var
                and field_symbol.member_of
                and field_symbol.member_of.split(".")[-1] == state_type.split(".")[-1]
            ):
                state_expr = env.get(state_var, sanitize_ident(state_var))
                next_state = sanitize_ident(state_var)
                next_env = dict(env)
                next_env[state_var] = next_state
                lines: list[str] = []
                next_ctx = self._emit_assign(state_var, next_state, f"{{ {state_expr} with {field_symbol.field_name} := {state_expr}.{field_symbol.field_name} {op} {delta} }}", do_ctx, lines)
                lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
                return lines

        # Possessive struct field inc/dec (`Increase <obj>'s <field> by <delta>`)
        if len(target_tokens) >= 2 and target_tokens[0].kind == "var" and target_tokens[1].kind == "text" and target_tokens[1].val.lstrip().startswith("'s"):
            obj_var = target_tokens[0].val
            obj_expr = env.get(obj_var, sanitize_ident(obj_var))
            field_ref = next((token for token in target_tokens[1:] if token.kind == "ref"), None)
            field_name = None
            if field_ref is not None:
                field_symbol = self.registry.resolve_token(field_ref, line, required=False)
                if field_symbol is not None and field_symbol.field_name:
                    field_name = field_symbol.field_name
            if field_name is None:
                raw_field = " ".join(token.val for token in target_tokens[1:] if token.kind in ("text", "ref")).replace("'s", "").strip()
                field_name = sanitize_ident(raw_field)
            new_obj = sanitize_ident(obj_var)
            next_env = dict(env)
            next_env[obj_var] = new_obj
            lines = []
            next_ctx = self._emit_assign(obj_var, new_obj, f"{{ {obj_expr} with {field_name} := {obj_expr}.{field_name} {op} {delta} }}", do_ctx, lines)
            next_ctx = self._emit_alias_writeback(obj_var, new_obj, next_env, lines, next_ctx)
            lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
            return lines

        v = next((token.val for token in target_tokens if token.kind == "var"), None)
        if v is None:
            raise CompileError(f"Expected `<var>` in Increase/Decrease: {tokens_to_str(target_tokens)}", source=self.source, line=line)
        var_expr = env.get(v, sanitize_ident(v))
        new_v = sanitize_ident(v)
        next_env = dict(env)
        next_env[v] = new_v
        lines = []
        if self.effect == "parse" and v == "pointer" and "_local_ptr_cs" in next_env:
            next_ctx = self._emit_assign(v, new_v, f"{var_expr} {op} ({delta} : Int)", do_ctx, lines, ty_ann=" : Int")
            self._refresh_local_ptr(next_env, new_v)
        else:
            next_ctx = self._emit_assign(v, new_v, f"{var_expr} {op} {delta}", do_ctx, lines)
        lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
        return lines

    def _compile_mut_op(
        self,
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
    ) -> list[str]:
        v, new_v, rhs = self._compile_mut_op_rhs(stmt, env)
        next_env = dict(env)
        next_env[v] = new_v
        lines: list[str] = []
        next_ctx = self._emit_assign(v, new_v, rhs, do_ctx, lines)
        next_ctx = self._emit_alias_writeback(v, new_v, next_env, lines, next_ctx)
        lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
        return lines

    def _extract_bracket_index_expr(self, tokens: list[Tok], env: dict[str, str], line: int) -> str:
        inner = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens[1:]]
        if inner and inner[0].kind == "text":
            inner[0].val = inner[0].val.lstrip().lstrip("[").strip()
        if inner and inner[-1].kind == "text":
            inner[-1].val = inner[-1].val.rstrip().rstrip("]").strip()
        inner = [token for token in inner if token.kind != "text" or token.val]
        idx_expr = self.expr.compile_expr(inner, env, line)
        idx_type = self.expr._infer_tokens_type(inner, env, line)
        if idx_type == "Option Nat":
            return f"({idx_expr}.getD 0)"
        return idx_expr

    def _compile_call_stmt(
        self,
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
    ) -> list[str]:
        symbol: Symbol = stmt.data["sym"]
        tokens: list[Tok] = stmt.data["toks"]
        line = stmt.line
        var_names = [token.val for token in tokens if token.kind == "var"]
        fn = self.expr._function_name_for(symbol)
        next_env = dict(env)

        if symbol.effect == "mut-pos":
            # Void mut-pos call (e.g. `Skip filler within <input> given <position>` or `collect ... that are <pred> from <input> given <position>`)
            pos_var = var_names[-1]
            seq_var = var_names[-2] if len(var_names) >= 2 else var_names[0]
            seq_expr = env.get(seq_var, sanitize_ident(seq_var))
            pos_expr = env.get(pos_var, sanitize_ident(pos_var))
            pos_base = sanitize_ident(pos_var)
            skip_pred = symbol.unit_meta.get("collect_while_skip") if symbol.unit_meta else None
            if skip_pred:
                # Keep pre-skip `pos_e` distinct so `collectWhile_ge` and `collectWhile_stop` can reference both.
                cand_skip = f"{pos_base}AfterSkip"
                new_pos = f"next{pos_base[0].upper()}{pos_base[1:]}AfterSkip" if pos_expr == cand_skip else cand_skip
            else:
                new_pos = pos_base
            next_env[pos_var] = new_pos
            pred_expr = self._extract_inline_char_pred(tokens, env, line)
            raw_call = f"{fn} ({pred_expr}) {seq_expr} {pos_expr}" if pred_expr is not None else f"{fn} {seq_expr} {pos_expr}"
            call_expr = f"({raw_call}).2" if symbol.return_type not in ("", "Unit") else raw_call
            lines: list[str] = []
            next_ctx = self._emit_assign(pos_var, new_pos, call_expr, do_ctx, lines, force_let=bool(skip_pred))
            if skip_pred:
                seq_type = env.get(f"_ty_{seq_var}", "")
                seq_list_expr = to_chars_expr(seq_expr, seq_type, env)
                next_env[f"_last_skip_pred_{pos_var}"] = str(skip_pred)
                next_env[f"_last_skip_seq_{pos_var}"] = seq_list_expr
                next_env[f"_last_skip_prev_{pos_var}"] = pos_expr
                if self._while_rec is not None:
                    lines.append(
                        f"have : {pos_expr} ≤ {new_pos} := Bikeshed2Lean.collectWhile_ge ({skip_pred}) {seq_list_expr} {pos_expr}"
                    )
            lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
            return lines

        # State-machine call with named args: `<call> <input> with <e1> as <p1> and <e2> as <p2>`
        if symbol.kind == "state-machine" or symbol.effect == "state-machine":
            call_expr, target_var = self._compile_named_state_machine_call(symbol, tokens, env, line)
            machine_result_var = "machineResult"
            env_field = (symbol.unit_meta or {}).get("primary_env_field") or (target_var or "record")
            lines = [f"let {machine_result_var} := {call_expr}"]
            next_env["_last_errors"] = f"{machine_result_var}.errors"
            next_ctx = do_ctx
            if target_var:
                next_target = sanitize_ident(target_var)
                next_ctx = self._emit_assign(target_var, next_target, f"{machine_result_var}.env.{env_field}", next_ctx, lines)
                next_env[target_var] = next_target
                next_ctx = self._emit_alias_writeback(target_var, next_target, next_env, lines, next_ctx)
            elif self.non_ctx_params:
                p0 = self.non_ctx_params[0].name
                next_target = sanitize_ident(p0)
                next_ctx = self._emit_assign(p0, next_target, f"{machine_result_var}.env.{env_field}", next_ctx, lines)
                next_env[p0] = next_target
            lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
            return lines

        # `<op-ref> <val_expr> to <tgt_var>` (e.g. `Push <expr> to <queue>`, `Restore <item> to <queue>`)
        to_split = _split_at_last_to(tokens[1:])
        if to_split is not None:
            val_tokens, target_tokens = to_split
            target_vars = [token.val for token in target_tokens if token.kind == "var"]
            if len(target_vars) == 1 and val_tokens:
                call_target_var = target_vars[0]
                target_expr = env.get(call_target_var, sanitize_ident(call_target_var))
                target_type = env.get(f"_ty_{call_target_var}", "")
                val_expr = self.expr.compile_expr(val_tokens, env, line)
                if val_expr == "none":
                    elem_type = list_elem_type(target_type, self.registry)
                    if not elem_type and target_type:
                        t_parts = target_type.strip().split()
                        if len(t_parts) == 2:
                            elem_type = t_parts[1]
                    if elem_type:
                        elem_type_str = f"({elem_type})" if " " in elem_type else elem_type
                        val_expr = f"none : Option {elem_type_str}"
                explicit_param_list = [param for param in symbol.params if not param.implicit and not param.instance and not is_proof_param(param)]
                if (
                    symbol.effect != "mut-self"
                    and len(explicit_param_list) == 2
                    and target_type
                    and explicit_param_list[1].type.strip().split(".")[-1] == target_type.strip().split(".")[-1]
                    and explicit_param_list[0].type.strip().split(".")[-1] != target_type.strip().split(".")[-1]
                ):
                    call_expr = f"{fn} ({val_expr}) {target_expr}"
                else:
                    call_expr = f"{fn} {target_expr} ({val_expr})"
                new_v = sanitize_ident(call_target_var)
                next_env[call_target_var] = new_v
                lines = []
                next_ctx = self._emit_assign(call_target_var, new_v, call_expr, do_ctx, lines)
                next_ctx = self._emit_alias_writeback(call_target_var, new_v, next_env, lines, next_ctx)
                lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
                return lines

        # Tuple-returning imperative call (e.g. `read N items from <queue>`, `process a queue with ...`)
        unpacked = self._try_compile_tuple_unpack(
            symbol,
            tokens,
            None,
            rest,
            env,
            line,
            do_ctx=do_ctx,
        )
        if unpacked is not None:
            return unpacked

        # `mut-self` call targeting `this's <slot>` or `<var>`
        if symbol.effect == "mut-self":
            call_target_var = var_names[0] if var_names else None
            if call_target_var is None:
                for token_idx in range(len(tokens)):
                    slot_hit = _resolve_this_slot(tokens[token_idx:], self.registry, line)
                    if slot_hit is not None:
                        call_target_var = slot_hit[0]
                        break
            if call_target_var is not None:
                call_expr = self.expr.compile_expr(tokens, env, line)
                new_v = sanitize_ident(call_target_var)
                next_env[call_target_var] = new_v
                lines = []
                next_ctx = self._emit_assign(call_target_var, new_v, call_expr, do_ctx, lines)
                next_ctx = self._emit_alias_writeback(call_target_var, new_v, next_env, lines, next_ctx)
                lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
                return lines

        if len(var_names) >= 1:
            call_text = " ".join(token.val.lower() for token in tokens if token.kind == "text")
            if re.search(r"\bto\b", call_text) and len(var_names) >= 2:
                call_target_var = var_names[-1]
                val_expr = env.get(var_names[0], sanitize_ident(var_names[0]))
                target_expr = env.get(call_target_var, sanitize_ident(call_target_var))
                call_expr = f"{fn} {target_expr} {val_expr}"
            else:
                call_target_var = var_names[0]
                call_expr = self.expr.compile_expr(tokens, env, line)
            new_v = sanitize_ident(call_target_var)
            next_env[call_target_var] = new_v
            lines = []
            next_ctx = self._emit_assign(call_target_var, new_v, call_expr, do_ctx, lines)
            next_ctx = self._emit_alias_writeback(call_target_var, new_v, next_env, lines, next_ctx)
            lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
            return lines

        raise CompileError(f"Unsupported call statement for '{symbol.local_name}': {tokens_to_str(tokens)}", source=self.source, line=line)

    def _compile_named_state_machine_call(
        self,
        symbol: Symbol,
        tokens: list[Tok],
        env: dict[str, str],
        line: int,
    ) -> tuple[str, str | None]:
        """Compile `<sm-ref> <input_expr> with <v1> as <p1> and <v2> as <p2>` using `sym.params` defaults."""
        unit_meta = symbol.unit_meta or {}
        has_invariant = bool(unit_meta.get("has_inv_witness"))
        fn = str(unit_meta["inv_driver_name"]) if has_invariant else self.expr._function_name_for(symbol)
        # Drop up through the `<sm-ref>` token
        state_machine_idx = next(
            (
                i
                for i, token in enumerate(tokens)
                if token.kind == "ref"
                and (resolved_symbol := self.registry.resolve_token(token, line, required=False)) is not None
                and resolved_symbol.id == symbol.id
            ),
            0,
        )
        rest = list(tokens[state_machine_idx + 1 :])
        if rest and rest[0].kind == "text":
            stripped_on = re.sub(r"^(?:on|with)(?:\s+|$)", "", rest[0].val.lstrip(), flags=re.I)
            if stripped_on != rest[0].val.lstrip():
                if stripped_on:
                    rest[0] = Tok("text", stripped_on)
                else:
                    rest.pop(0)
        # Split on `with` into `(input_toks, named_toks)`
        with_idx = next((i for i, token in enumerate(rest) if token.kind == "text" and re.search(r"\bwith\b", token.val, flags=re.I)), None)
        if with_idx is not None:
            with_match = re.search(r",?\s*\bwith\b(?:\s+|$)", rest[with_idx].val, flags=re.I)
            assert with_match is not None
            pre = rest[with_idx].val[: with_match.start()].strip().rstrip(",").strip()
            post = rest[with_idx].val[with_match.end() :].strip()
            input_tokens = rest[:with_idx] + ([Tok("text", pre)] if pre else [])
            named_tokens = ([Tok("text", post)] if post else []) + rest[with_idx + 1 :]
        else:
            input_tokens = rest
            named_tokens = []

        input_expr = self.expr.compile_expr(input_tokens, env, line)
        # Parse `<val> as <param-ref-or-text>` pairs separated by `and` / `,`
        named_vals: dict[str, str] = {}
        named_raw_vars: dict[str, str] = {}
        target_var: str | None = None
        if named_tokens:
            pairs: list[list[Tok]] = []
            cur: list[Tok] = []
            for token in named_tokens:
                if token.kind == "text":
                    parts = re.split(r"(?:,\s*(?:and(?:\s+|$))?|(?:\s+|^)\band\b(?:\s+|$))", token.val, flags=re.I)
                    for param_idx, part in enumerate(parts):
                        if param_idx > 0 and cur:
                            pairs.append(cur)
                            cur = []
                        if part.strip():
                            cur.append(Tok("text", part.strip()))
                else:
                    cur.append(token)
            if cur:
                pairs.append(cur)
            for pair in pairs:
                val_tokens = self.expr._tokens_before_regex(pair, r"\bas\b")
                p_tokens = self.expr._tokens_after_regex(pair, r"\bas\b")
                if val_tokens and p_tokens:
                    param_raw = " ".join(x.val for x in p_tokens if x.kind in ("text", "ref", "var")).strip()
                    named_param_key = sanitize_ident(param_raw).lower()
                    val_expr = self.expr.compile_expr(val_tokens, env, line)
                    named_vals[named_param_key] = val_expr
                    slot_hit = _resolve_this_slot(val_tokens, self.registry, line)
                    if slot_hit is not None and not slot_hit[1]:
                        target_var = slot_hit[0]
                        named_raw_vars[named_param_key] = slot_hit[0]
                    elif len(val_tokens) == 1 and val_tokens[0].kind == "var":
                        target_var = val_tokens[0].val
                        named_raw_vars[named_param_key] = val_tokens[0].val

        # Assemble arguments in `sym.params` order: [inj_expr] [ctx_params] [invariants] [input] [named optional params] [named non-default proof params]
        context_names = {context_param.name for context_param in symbol.context_params}
        args: list[str] = []
        if has_invariant:
            inj_expr = unit_meta.get("inv_default_inj_expr")
            if inj_expr:
                args.append(str(inj_expr))
        for context_param in symbol.context_params:
            if context_param.name in env:
                args.append(env[context_param.name])
        if has_invariant:
            args.append(env.get("_inv_w_var", "invariants"))
        explicit_param_list = [param for param in symbol.params if not param.implicit and not param.instance and not is_proof_param(param) and param.name not in context_names]
        param_map: dict[str, str] = {}
        type_map: dict[str, str] = {}
        opt_param_vals: dict[str, str] = {}
        use_named_opt = symbol.manual is None and any(param.default is not None for param in explicit_param_list[1:])
        for param_idx, param in enumerate(explicit_param_list):
            if param_idx == 0:
                args.append(input_expr)
                param_map[param.name] = input_expr
                type_map[param.name] = param.type
                opt_param_vals[param.name] = input_expr
                continue
            param_key = param.name.lower()
            if param_key in named_vals:
                val_expr_raw = named_vals[param_key]
                if param.type.startswith("Option ") and not val_expr_raw.startswith("some ") and not val_expr_raw.startswith("(some ") and val_expr_raw != "none":
                    val_expr_opt = f"some {val_expr_raw}" if re.match(r"^[A-Za-z_][A-Za-z0-9_.']*$", val_expr_raw) else f"some ({val_expr_raw})"
                    val_expr_pos = f"(some ({val_expr_raw}))"
                else:
                    val_expr_opt = val_expr_raw
                    val_expr_pos = val_expr_raw
                param_map[param.name] = val_expr_pos
                type_map[param.name] = param.type
                opt_param_vals[param.name] = val_expr_opt
                is_default_val = param.default is not None and val_expr_opt.strip() == param.default.strip()
                if use_named_opt:
                    if not is_default_val:
                        args.append(f"({param.name} := {val_expr_opt})")
                else:
                    args.append(val_expr_pos)
            elif param.default is not None:
                param_map[param.name] = param.default
                type_map[param.name] = param.type
                opt_param_vals[param.name] = param.default
                if not use_named_opt:
                    args.append(param.default)
            elif param.type.startswith("Option "):
                param_map[param.name] = "none"
                type_map[param.name] = param.type
                opt_param_vals[param.name] = "none"
                args.append(f"({param.name} := none)" if use_named_opt else "none")
            else:
                param_map[param.name] = "default"
                type_map[param.name] = param.type
                opt_param_vals[param.name] = "default"
                args.append(f"({param.name} := default)" if use_named_opt else "default")
        if has_invariant:
            pre_params: list[ParamSpec] = list(unit_meta.get("inv_pre_params") or [])
            state_assert_simp_defs: list[str] = list(unit_meta.get("inv_sa_simp_defs") or [])
            inv_state_assert_fn: str = str(unit_meta.get("inv_sa_fn") or (state_assert_simp_defs[0] if state_assert_simp_defs else ""))
            inv_state_assert_states: set[str] = set(unit_meta.get("inv_sa_states") or [])
            inv_state_assert_props: dict[str, str] = dict(unit_meta.get("inv_sa_state_props") or {})
            invariant_opt_state_param: str = str(unit_meta.get("inv_opt_state_param") or "")
            invariant_struct_preds: list[str] = list(unit_meta.get("inv_struct_preds") or [])
            invariant_struct_fn: str = str(unit_meta.get("inv_struct_fn") or "")
            invariant_direct_preds: list[str] = list(unit_meta.get("inv_direct_preds") or [])
            invariant_struct_deps: list[str] = list(unit_meta.get("inv_struct_deps") or [])
            invariant_hyps: list[str] = [v for k, v in env.items() if k.startswith("_inv_hyp_")]
            use_named_proofs = use_named_opt or any(proof_param.default is not None for proof_param in pre_params)

            def _emit_proof(proof_param: ParamSpec, proof_expr: str) -> None:
                if use_named_proofs:
                    cleaned = proof_expr[1:-1] if (proof_expr.startswith("(by ") and proof_expr.endswith(")")) else proof_expr
                    args.append(f"({proof_param.name} := {cleaned})")
                else:
                    args.append(proof_expr)

            def _extract_state_ctor(val: str) -> str | None:
                s = val.strip()
                while s.startswith("(") and s.endswith(")"):
                    s = s[1:-1].strip()
                ctor_match = re.match(r"^some\s+\(?(?:[A-Za-z_][A-Za-z0-9_']*\.)?\.?([A-Za-z_][A-Za-z0-9_']*)\)?$", s)
                return ctor_match.group(1) if ctor_match else None

            def _is_concrete_simp_arg(val: str) -> bool:
                s = val.strip()
                while s.startswith("(") and s.endswith(")"):
                    s = s[1:-1].strip()
                return s == "none" or s.startswith("some ") or s in ("true", "false")

            def _entry_auto_trivial() -> bool:
                if not invariant_opt_state_param:
                    return False
                state_val = opt_param_vals.get(invariant_opt_state_param, "")
                if state_val.strip() == "none":
                    return True
                ctor = _extract_state_ctor(state_val)
                if ctor is None:
                    return False
                if ctor not in inv_state_assert_states:
                    return True
                state_assert_prop = inv_state_assert_props.get(ctor, "")
                equiv_match = re.match(
                    r"^([A-Za-z_][A-Za-z0-9_.']*)\s+env\.([A-Za-z_][A-Za-z0-9_']*)\s*=\s*(true|false)$",
                    state_assert_prop.strip(),
                )
                if equiv_match:
                    param_name, env_field, _ = equiv_match.groups()
                    pred_symbol = self.registry.by_local_name.get(param_name) or self.registry.by_lean_name.get(param_name)
                    single_field = (pred_symbol.unit_meta or {}).get("single_field_pred") if pred_symbol is not None else None
                    if single_field:
                        passed_val = opt_param_vals.get(env_field, "")
                        var_match = re.match(r"^some\s+\(?([A-Za-z_][A-Za-z0-9_']*)\)?$", passed_val.strip())
                        var_name_str = (
                            var_match.group(1)
                            if var_match
                            else (passed_val.strip() if re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", passed_val.strip()) else "")
                        )
                        if var_name_str and env.get(f"_field_val_{var_name_str}_{single_field}", "").startswith("."):
                            return True
                return False

            def _entry_proof() -> str:
                entry_arms: list[str] = []
                if inv_state_assert_fn:
                    entry_arms.append(f"(simp_all +zetaDelta [{inv_state_assert_fn}]; done)")
                    if invariant_struct_preds:
                        entry_arms.append(f"(simp_all +zetaDelta [{inv_state_assert_fn}, {', '.join(invariant_struct_preds)}]; done)")
                if state_assert_simp_defs and state_assert_simp_defs != [inv_state_assert_fn]:
                    entry_arms.append(f"(simp_all +zetaDelta [{', '.join(state_assert_simp_defs)}]; done)")
                entry_arms.append("decide")
                return f"(by first | {' | '.join(entry_arms)})"

            def _inv_proof() -> str:
                anchor = "".join(f"have := {h}; " for h in invariant_hyps)
                inv_arms: list[str] = ["(simp_all +zetaDelta; done)"]
                if invariant_struct_fn:
                    inv_arms.append(f"(simp_all +zetaDelta [{invariant_struct_fn}]; done)")
                    if invariant_direct_preds:
                        direct_list = [invariant_struct_fn] + [pred_def for pred_def in invariant_direct_preds if pred_def != invariant_struct_fn]
                        inv_arms.append(f"(simp_all +zetaDelta [{', '.join(direct_list)}]; done)")
                if invariant_struct_deps and invariant_struct_deps != [invariant_struct_fn]:
                    inv_arms.append(f"(simp_all +zetaDelta [{', '.join(invariant_struct_deps)}]; done)")
                return f"(by {anchor}first | {' | '.join(inv_arms)})"

            for proof_param in pre_params:
                goal = proof_param.type
                for param_name, aexpr in param_map.items():
                    goal = re.sub(rf"\b{re.escape(param_name)}\b", aexpr, goal)
                if goal.startswith("Option.elim none "):
                    if proof_param.default != "by trivial":
                        _emit_proof(proof_param, "trivial")
                    continue
                if proof_param.default == "by simp":
                    referenced = [param_name for param_name in opt_param_vals if re.search(rf"\b{re.escape(param_name)}\b", proof_param.type)]
                    if referenced and all(_is_concrete_simp_arg(opt_param_vals[param_name]) for param_name in referenced):
                        continue
                if proof_param.name == "entryStateValid":
                    if proof_param.default == "by trivial" and _entry_auto_trivial():
                        continue
                    if inv_state_assert_fn or state_assert_simp_defs:
                        _emit_proof(proof_param, _entry_proof())
                        continue
                if goal.startswith("Option.elim (some ("):
                    some_var_match = re.match(r"^Option\.elim\s+\(some\s+\(([A-Za-z_][A-Za-z0-9_']*)\)\)", goal)
                    if some_var_match and f"_inv_hyp_{some_var_match.group(1)}" in env and f"_inv_stale_{some_var_match.group(1)}" not in env:
                        _emit_proof(proof_param, env[f"_inv_hyp_{some_var_match.group(1)}"])
                    elif invariant_struct_fn and invariant_struct_fn in proof_param.type:
                        _emit_proof(proof_param, _inv_proof())
                    else:
                        _emit_proof(proof_param, self.expr.synthesize_call_proof_arg(proof_param.type, param_map, type_map, env))
                elif invariant_struct_fn and invariant_struct_fn in proof_param.type:
                    _emit_proof(proof_param, _inv_proof())
                else:
                    _emit_proof(proof_param, self.expr.synthesize_call_proof_arg(proof_param.type, param_map, type_map, env))
        return f"({fn} {' '.join(args)})", target_var

    def _try_compile_option_none_if(
        self,
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
    ) -> list[str] | None:
        """Unwrap `Option T` via `match v with | none => <then> | some v' => <rest>` when `If <v> is <none-const>, <exit>`."""
        cond = stmt.data["cond"]
        then_body: list[Stmt] = stmt.data["then"]
        else_body: list[Stmt] = stmt.data["else"]
        if else_body or not rest or not then_body:
            return None
        if then_body[-1].kind not in ("return", "return_failure", "throw", "break", "continue"):
            return None
        if not (isinstance(cond, tuple) and len(cond) == 2 and cond[0] == "raw"):
            return None
        cond_tokens: list[Tok] = cond[1]
        # Must be a single `<var> is <none-ref-or-null>` clause (no `and`/`or`)
        if any(token.kind == "text" and re.search(r"\b(?:and|or)\b", token.val, flags=re.I) for token in cond_tokens):
            return None
        if not (len(cond_tokens) >= 2 and cond_tokens[0].kind == "var" and cond_tokens[1].kind == "text" and re.match(r"^\s*is\b", cond_tokens[1].val, flags=re.I)):
            return None
        if re.match(r"^\s*is\s+not\b", cond_tokens[1].val, flags=re.I):
            return None
        v = cond_tokens[0].val
        v_type = env.get(f"_ty_{v}", "")
        if not v_type.startswith("Option "):
            return None
        rhs_tokens = ExprCompiler._tokens_after_regex(cond_tokens, r"\bis\b")
        rhs_refs = [token for token in rhs_tokens if token.kind == "ref"]
        rhs_text = " ".join(token.val.lower() for token in rhs_tokens if token.kind == "text").strip(" .")
        is_none = False
        if rhs_text in ("null", "nothing") and not rhs_refs:
            is_none = True
        elif self.effect == "parse" and rhs_text == "failure" and not rhs_refs:
            is_none = True
        elif len(rhs_refs) == 1 and not any(token.kind in ("var", "code", "cp", "byte") for token in rhs_tokens):
            resolved_symbol = self.registry.resolve_token(rhs_refs[0], stmt.line, required=False)
            if (resolved_symbol is not None and resolved_symbol.manual == "none") or (
                self.effect == "parse" and rhs_refs[0].val.strip().lower() in ("null", "nothing", "failure")
            ):
                is_none = True
        if not is_none and self.effect == "parse":
            var_expr_check = env.get(v, sanitize_ident(v))
            compiled_cond = self.expr.compile_cond(cond, env, stmt.line).strip()
            if compiled_cond in (f"({var_expr_check}.isNone)", f"{var_expr_check}.isNone"):
                is_none = True
        if not is_none:
            return None

        var_expr = env.get(v, sanitize_ident(v))
        inner_type = v_type[len("Option ") :].strip()
        none_lines = self._compile_seq(then_body, dict(env), do_ctx=do_ctx)
        some_env = dict(env)
        some_do_ctx = do_ctx
        pre_mut_lines: list[str] = []
        if (
            _stmts_mention_var(rest, v)
            or (do_ctx.loop_state_vars is not None and v in do_ctx.loop_state_vars)
            or (do_ctx.end_return_vars is not None and v in do_ctx.end_return_vars)
        ):
            unwrapped = sanitize_ident(v)
            if unwrapped in do_ctx.active_muts:
                unwrapped = f"unwrapped{unwrapped[0].upper()}{unwrapped[1:]}"
            some_env[v] = unwrapped
            some_env[f"_ty_{v}"] = inner_type
            some_env[f"_ty_{unwrapped}"] = inner_type
            some_pat = unwrapped
            pre_mut_lines, some_do_ctx = self._enter_match_arm_ctx(rest, some_env, unwrapped, do_ctx)
        else:
            some_pat = "_"
        some_lines = pre_mut_lines + self._compile_seq(rest, some_env, do_ctx=some_do_ctx)
        return self._emit_option_match(var_expr, none_lines, some_pat, some_lines)

    @staticmethod
    def _stmts_use_payload(stmts: list[Stmt]) -> bool:
        """Return True if `stmts` contains any possessive `'s` access (potentially reading a matched variant's payload)."""
        for stmt in stmts:
            for val in stmt.data.values():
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
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
    ) -> list[str] | None:
        """Emit `match <var> with | .<ctor> [<payload>] => ... | _ => ...` for inductive/variant constructor guards."""
        cond = stmt.data["cond"]
        then_body: list[Stmt] = stmt.data["then"]
        else_body: list[Stmt] = stmt.data["else"]
        if not (isinstance(cond, tuple) and len(cond) == 2 and cond[0] == "raw"):
            return None
        cond_tokens: list[Tok] = cond[1]
        # Exclude compound `and` conditions (`or` is allowed inside `one or more`)
        if any(token.kind == "text" and re.search(r"\band\b", token.val, flags=re.I) for token in cond_tokens):
            return None
        if not (len(cond_tokens) >= 2 and cond_tokens[0].kind == "var" and cond_tokens[1].kind == "text" and re.match(r"^\s*is(?:\s+not)?\b", cond_tokens[1].val, flags=re.I)):
            return None
        negated = bool(re.match(r"^\s*is\s+not\b", cond_tokens[1].val, flags=re.I))
        v = cond_tokens[0].val
        var_expr = env.get(v, sanitize_ident(v))
        v_type = env.get(f"_ty_{v}", "")
        if not v_type or v_type.startswith("Option ") or v_type.startswith("List "):
            return None

        rhs_tokens = ExprCompiler._tokens_after_regex(cond_tokens, r"\bis(?:\s+not)?\b")
        rhs_refs = [token for token in rhs_tokens if token.kind == "ref"]
        rhs_full = " ".join(token.val.lower() for token in rhs_tokens if token.kind in ("text", "ref")).strip(" .")

        ctor_name: str | None = None
        payload_mode: str = "none"  # none | payload | rebind
        payload_type: str = ""

        # Case 1: `<var> is [not] one or more <noun>` (list-payload variant of a non-List inductive)
        if re.match(r"^one\s+or\s+more\b", rhs_full):
            sum_symbol = self.registry.find_sum_type(v_type)
            if sum_symbol is not None and sum_symbol.ctors:
                list_ctor = next((ctor for ctor in sum_symbol.ctors if ctor.is_list), None)
                if list_ctor is not None:
                    ctor_name = list_ctor.ctor
                    payload_type = list_ctor.payload_type or ""
                    payload_mode = "rebind"
            if ctor_name is None:
                noun = re.sub(r"^one\s+or\s+more\s+", "", rhs_full).strip()
                ctor_name = sanitize_ident(noun.split()[0]) if noun else "items"
                ty_parts = v_type.split()
                payload_type = f"List {ty_parts[1]}" if len(ty_parts) >= 2 else ""
                payload_mode = "rebind"
        # Case 2: `<var> is [not] [a|an] <ctor-ref>`
        elif len(rhs_refs) == 1 and not any(token.kind in ("var", "code", "cp", "byte") for token in rhs_tokens):
            resolved_symbol = self.registry.resolve_token(rhs_refs[0], stmt.line, required=False)
            if resolved_symbol is not None and resolved_symbol.ctor:
                is_param_inductive = (" " in v_type) or (resolved_symbol.value_type is not None)
                if is_param_inductive:
                    ctor_name = resolved_symbol.ctor
                    if resolved_symbol.value_type:
                        payload_mode = "payload"
                        payload_type = resolved_symbol.value_type

        if ctor_name is None:
            return None

        then_exits = self._always_exits(then_body)
        muts_in = {
            sanitize_ident(v)
            for v in _split_top_vars(
                then_body + else_body,
                self.registry,
                state_struct_var=self.state_struct_var,
                state_struct_type=self.state_struct_type,
            )
        }
        # In `do`-blocks, compile non-tail variant `if` flat so subsequent statements are never duplicated or staircased,
        # except when a branch mutates a `termination_by` var or non-`let mut` live outer var, or tail-calls `ParseM` `while` via `continue`.
        flat_do = (
            bool(rest)
            and not (self._while_rec is not None and bool(muts_in & do_ctx.term_vars))
            and not self._has_non_mut_outer_mutation(then_body + else_body, env, do_ctx, live_rest=rest)
            and not (self.effect == "parse" and self._while_rec is not None and self._stmts_have_direct_continue(then_body + else_body))
            and not (not else_body and then_exits and len(rest) == 1 and rest[0].kind in ("return", "return_failure", "throw"))
        )
        if flat_do:
            then_stmts = then_body
            else_stmts = else_body
        else:
            then_stmts = then_body if (not rest or then_exits) else (then_body + rest)
            else_stmts = else_body if not rest else (else_body + rest)

        then_env = dict(env)
        else_env = dict(env)
        pat_str = f".{ctor_name}"
        if not negated:
            if payload_mode == "payload":
                if self._stmts_use_payload(then_stmts):
                    param_var = "payload"
                    pat_str = f".{ctor_name} {param_var}"
                    then_env[f"_payload_{var_expr}"] = param_var
                    then_env[f"_payload_ty_{var_expr}"] = payload_type
                    then_env["_last_matched_payload"] = param_var
                    then_env["_last_matched_payload_ty"] = payload_type
                    then_env["_last_matched_var"] = v
                    then_env["_last_matched_variant"] = ctor_name
                else:
                    pat_str = f".{ctor_name} _"
            elif payload_mode == "rebind":
                if _stmts_mention_var(then_stmts, v):
                    rebound_var = sanitize_ident(v)
                    active_vals = {val for k, val in env.items() if not k.startswith("_")} | set(do_ctx.active_muts)
                    if rebound_var == var_expr or rebound_var in do_ctx.active_muts:
                        # Avoid shadowing the matched scrutinee or an active `let mut` var.
                        candidate = sanitize_ident(ctor_name) if ctor_name else ""
                        if candidate and candidate != var_expr and candidate not in active_vals:
                            rebound_var = candidate
                        elif candidate:
                            rebound_var = f"matched{candidate[0].upper() + candidate[1:]}"
                        else:
                            rebound_var = "matchedPayload"
                    pat_str = f".{ctor_name} {rebound_var}"
                    then_env[v] = rebound_var
                    if payload_type:
                        then_env[f"_ty_{v}"] = payload_type
                        then_env[f"_ty_{rebound_var}"] = payload_type
                else:
                    pat_str = f".{ctor_name} _"
        else:
            if payload_mode in ("payload", "rebind"):
                pat_str = f".{ctor_name} _"

        if flat_do:
            then_local_muts = self._find_do_mut_vars(then_stmts, then_env, exclude_vars=do_ctx.term_vars, falls_through_end=True)
            else_local_muts = self._find_do_mut_vars(else_stmts, else_env, exclude_vars=do_ctx.term_vars, falls_through_end=True)
            then_lines = self._compile_seq(
                then_stmts,
                then_env,
                do_ctx=replace(do_ctx, is_subblock=True, end_return_vars=None, end_subtype_proof=False, scope_muts=do_ctx.scope_muts | frozenset(then_local_muts)),
            )
            else_lines = self._compile_seq(
                else_stmts,
                else_env,
                do_ctx=replace(do_ctx, is_subblock=True, end_return_vars=None, end_subtype_proof=False, scope_muts=do_ctx.scope_muts | frozenset(else_local_muts)),
            )
        else:
            then_lines = self._compile_seq(then_stmts, then_env, do_ctx=do_ctx)
            else_lines = self._compile_seq(else_stmts, else_env, do_ctx=do_ctx)
        if not then_lines:
            then_lines = ["pure ()"]
        if not else_lines:
            else_lines = ["pure ()"]
        if negated:
            out = [f"match {var_expr} with", f"| {pat_str} =>"]
            out.extend("  " + lean_line for lean_line in else_lines)
            out.append("| _ =>")
            out.extend("  " + lean_line for lean_line in then_lines)
        else:
            out = [f"match {var_expr} with", f"| {pat_str} =>"]
            out.extend("  " + lean_line for lean_line in then_lines)
            if len(else_lines) == 1 and else_lines[0] == "pure ()":
                out.append("| _ => pure ()")
            else:
                out.append("| _ =>")
                out.extend("  " + lean_line for lean_line in else_lines)
        if flat_do:
            out.extend(self._compile_seq(rest, self._invalidate_mutated_env(env, muts_in), do_ctx=do_ctx))
        return out

    def _compile_if(
        self,
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
    ) -> list[str]:
        option_match_lines = self._try_compile_option_none_if(stmt, rest, env, do_ctx=do_ctx)
        if option_match_lines is not None:
            return option_match_lines
        variant_match_lines = self._try_compile_variant_if(stmt, rest, env, do_ctx=do_ctx)
        if variant_match_lines is not None:
            return variant_match_lines
        cond_expr = self.expr.compile_cond(stmt.data["cond"], env, stmt.line)
        then_body: list[Stmt] = stmt.data["then"]
        else_body: list[Stmt] = stmt.data["else"]
        use_dite, dite_info = _extract_dite_refinements(stmt.data["cond"], env, self.expr, self.registry, stmt.line)
        has_branch_assert = any(s.kind == "assert" for s in then_body) or any(s.kind == "assert" for s in else_body)
        parse_force_dite = self.effect == "parse" and (self._while_rec is not None or do_ctx.end_subtype_proof)
        then_env = dict(env)
        else_env = dict(env)
        branch_hyp = self._pick_branch_cond_name(env) if (use_dite or has_branch_assert or parse_force_dite) else ""
        if dite_info:
            self._apply_dite_branches(dite_info, branch_hyp, then_env, else_env)

        def make_header(lean_lines: list[str], *, force_dite: bool = False) -> str:
            if branch_hyp and (force_dite or parse_force_dite or self._branches_need_cond_proof(branch_hyp, lean_lines)):
                return f"if {branch_hyp} : ({cond_expr}) then"
            return f"if {cond_expr} then"

        def sub_ctx_for(
            sub_stmts: list[Stmt],
            sub_env: dict[str, str],
            is_subblock_flag: bool,
            *,
            clear_end: bool | None = None,
        ) -> _DoContext:
            exclude_vars = do_ctx.term_vars
            if self.effect == "parse":
                exclude_vars = exclude_vars | frozenset(sanitize_ident(v) for v in self._find_bound_var_in_stmts(sub_stmts))
            local_muts = self._find_do_mut_vars(
                sub_stmts,
                sub_env,
                exclude_vars=exclude_vars,
                falls_through_end=is_subblock_flag or do_ctx.in_for_loop or self.effect in ("mut-self", "mut-pos"),
            )
            drop_end = is_subblock_flag if clear_end is None else clear_end
            return replace(
                do_ctx,
                is_subblock=is_subblock_flag,
                end_return_vars=None if drop_end else do_ctx.end_return_vars,
                end_subtype_proof=False if drop_end else do_ctx.end_subtype_proof,
                scope_muts=do_ctx.scope_muts | frozenset(local_muts),
            )

        raw_branch_muts = _split_top_vars(
            then_body + else_body,
            self.registry,
            state_struct_var=self.state_struct_var,
            state_struct_type=self.state_struct_type,
        )
        branch_muts = {sanitize_ident(v) for v in raw_branch_muts}
        # Inside a `while` `let rec loop`, keep CPS branching whenever a branch mutates a `termination_by` var
        # so `decreasing_by` retains exact branch equations rather than an opaque `let mut` join point.
        if self._while_rec is not None and (branch_muts & do_ctx.term_vars):
            then_stmts = then_body if (not rest or self._always_exits(then_body)) else (then_body + rest)
            else_stmts = else_body if not rest else (else_body + rest)
            then_lines = self._compile_seq(then_stmts, then_env, do_ctx=sub_ctx_for(then_stmts, then_env, do_ctx.is_subblock))
            else_lines = self._compile_seq(else_stmts, else_env, do_ctx=sub_ctx_for(else_stmts, else_env, do_ctx.is_subblock))
            is_else_if = not rest and len(else_body) == 1 and else_body[0].kind == "if"
            return self._emit_if_else_lines(make_header(then_lines + else_lines), then_lines, else_lines, is_else_if_stmt=is_else_if)

        # Inside `ParseM` `while` loops or subtype-proof joins, keep exiting `if` guards in `else` with
        # `branchCondition :` so `decreasing_by` and `boundProof` retain negated branch hypotheses.
        if parse_force_dite and rest and self._always_exits(then_body) and not self._always_exits(else_body) and branch_hyp:
            then_lines = self._compile_seq(then_body, then_env, do_ctx=sub_ctx_for(then_body, then_env, False, clear_end=True))
            else_stmts = else_body + rest
            else_lines = self._compile_seq(else_stmts, else_env, do_ctx=sub_ctx_for(else_stmts, else_env, do_ctx.is_subblock))
            return self._emit_if_else_lines(f"if {branch_hyp} : ({cond_expr}) then", then_lines, else_lines)

        # In `ParseM`, preserve subtype bound witnesses (`boundProof`) and non-mutable value joins
        # (e.g. dead-`none` dropped vars or `termination_by N - v` bound vars excluded from `let mut`).
        if (
            self.effect == "parse"
            and rest
            and not self._has_loop_ctrl_or_return(then_body)
            and not self._has_loop_ctrl_or_return(else_body)
        ):
            if_muts = sorted(v for v in raw_branch_muts if v in env)
            live_non_mut_vars = [
                v
                for v in if_muts
                if sanitize_ident(v) not in do_ctx.active_muts
                and (
                    _stmts_mention_var(rest, v)
                    or (do_ctx.loop_state_vars is not None and v in do_ctx.loop_state_vars)
                    or (do_ctx.end_return_vars is not None and v in do_ctx.end_return_vars)
                )
            ]
            sub_prop: str | None = None
            future_bounds = self._find_bound_var_in_stmts(rest)
            for mut_idx, mut_var in enumerate(live_non_mut_vars):
                if mut_var in future_bounds:
                    num_muts = len(live_non_mut_vars)
                    projection = "nextState" if num_muts == 1 else "nextState" + (".2" * mut_idx) + (".1" if mut_idx < num_muts - 1 else "")
                    sub_prop = f"{projection} ≤ {future_bounds[mut_var]}"
                    break
            if sub_prop is None and self._while_bound_invariant is not None:
                bound_var, bound_val, _ = self._while_bound_invariant
                if self._stmt_checks_var_with_fail(stmt, bound_var):
                    bound_var_expr = env.get(bound_var, sanitize_ident(bound_var))
                    sub_prop = f"{bound_var_expr} < {bound_val}"
            need_subtype = sub_prop is not None
            if need_subtype or live_non_mut_vars:
                join_exclude = do_ctx.term_vars | frozenset(sanitize_ident(v) for v in live_non_mut_vars)
                def compile_join_arm(arm_body: list[Stmt], arm_env: dict[str, str]) -> list[str]:
                    arm_muts = self._find_do_mut_vars(arm_body, arm_env, exclude_vars=join_exclude, falls_through_end=True)
                    arm_ctx = replace(
                        do_ctx,
                        is_subblock=False,
                        in_for_loop=False,
                        end_return_vars=live_non_mut_vars,
                        end_subtype_proof=need_subtype,
                        scope_muts=(do_ctx.scope_muts - join_exclude) | frozenset(arm_muts),
                    )
                    return self._compile_seq(arm_body, arm_env, do_ctx=arm_ctx)
                then_lines = compile_join_arm(then_body, then_env)
                else_lines = compile_join_arm(else_body, else_env)
                next_env = self._invalidate_mutated_env(env, branch_muts)
                new_names = [sanitize_ident(v) for v in live_non_mut_vars]
                for v, next_var in zip(live_non_mut_vars, new_names):
                    next_env[v] = next_var
                    if v == "pointer":
                        self._refresh_local_ptr(next_env, next_var)
                if_header = make_header(then_lines + else_lines, force_dite=need_subtype)
                pat = "()" if not live_non_mut_vars else (new_names[0] if len(new_names) == 1 else "(" + ", ".join(new_names) + ")")
                if need_subtype:
                    if not live_non_mut_vars:
                        subtype_str = f"{{ _nextState : Unit // {sub_prop} }}"
                    else:
                        mut_types = [env.get(f"_ty_{v}", "") for v in live_non_mut_vars]
                        if all(mut_type and not is_bare_type_ctor(mut_type, self.registry) for mut_type in mut_types):
                            tuple_type = " × ".join(f"({mut_type})" if " " in mut_type else mut_type for mut_type in mut_types)
                            subtype_str = f"{{ nextState : {tuple_type} // {sub_prop} }}"
                        else:
                            subtype_str = f"{{ nextState // {sub_prop} }}"
                    header_binding = f"let ⟨{pat}, boundProof⟩ : {subtype_str} ← {if_header}"
                else:
                    header_binding = f"let {pat} ← {if_header}"
                out = self._emit_if_else_lines(header_binding, then_lines, else_lines)
                next_active = set(do_ctx.active_muts)
                for next_var in new_names:
                    if next_var in do_ctx.scope_muts and next_var not in next_active:
                        out.append(f"let mut {next_var} := {next_var}")
                        next_active.add(next_var)
                out.extend(self._compile_seq(rest, next_env, do_ctx=replace(do_ctx, active_muts=frozenset(next_active))))
                return out

        # Dependent `if` guard whose `branchCondition` proof is referenced by `rest`:
        # Lean 4 `do` only binds `h : ¬c` inside an explicit `else`, not after a one-armed `if`.
        if rest and not else_body and self._always_exits(then_body) and branch_hyp:
            else_lines_check = self._compile_seq(rest, else_env, do_ctx=sub_ctx_for(rest, else_env, do_ctx.is_subblock))
            if self._branches_need_cond_proof(branch_hyp, else_lines_check):
                then_lines = self._compile_seq(then_body, then_env, do_ctx=sub_ctx_for(then_body, then_env, False, clear_end=True))
                return self._emit_if_else_lines(f"if {branch_hyp} : ({cond_expr}) then", then_lines, else_lines_check)

        # Non-tail `if` in `do`: emit branches inline (updating `let mut` vars) and continue to `rest` once,
        # keeping CPS whenever a branch mutates a live non-`let mut` outer var or tail-continues a `ParseM` `while`.
        if rest:
            if self._always_exits(then_body) and self._always_exits(else_body):
                then_lines = self._compile_seq(then_body, then_env, do_ctx=sub_ctx_for(then_body, then_env, False, clear_end=True))
                else_lines = self._compile_seq(else_body, else_env, do_ctx=sub_ctx_for(else_body, else_env, False, clear_end=True))
                return self._emit_if_else_lines(
                    make_header(then_lines + else_lines), then_lines, else_lines, is_else_if_stmt=(len(else_body) == 1 and else_body[0].kind == "if")
                )
            if self._has_non_mut_outer_mutation(then_body + else_body, env, do_ctx, live_rest=rest) or (
                self.effect == "parse" and self._while_rec is not None and self._stmts_have_direct_continue(then_body + else_body)
            ):
                then_stmts = then_body if self._always_exits(then_body) else (then_body + rest)
                else_stmts = else_body if self._always_exits(else_body) else (else_body + rest)
                then_lines = self._compile_seq(then_stmts, then_env, do_ctx=sub_ctx_for(then_stmts, then_env, do_ctx.is_subblock))
                else_lines = self._compile_seq(else_stmts, else_env, do_ctx=sub_ctx_for(else_stmts, else_env, do_ctx.is_subblock))
                return self._emit_if_else_lines(make_header(then_lines + else_lines), then_lines, else_lines)
            then_lines = self._compile_seq(then_body, then_env, do_ctx=sub_ctx_for(then_body, then_env, True))
            else_lines_opt: list[str] | None = (
                self._compile_seq(else_body, else_env, do_ctx=sub_ctx_for(else_body, else_env, True)) if else_body else None
            )
            is_else_if = bool(else_body) and len(else_body) == 1 and else_body[0].kind == "if"
            out = self._emit_if_else_lines(make_header(then_lines + (else_lines_opt or [])), then_lines, else_lines_opt, is_else_if_stmt=is_else_if)
            rest_env = self._invalidate_mutated_env(env, branch_muts)
            if not else_body and self._always_exits(then_body):
                for env_key, env_val in else_env.items():
                    if env_key.startswith("_narrowed_vt_"):
                        rest_env[env_key] = env_val
            out.extend(self._compile_seq(rest, rest_env, do_ctx=do_ctx))
            return out

        # Tail `if` in `do`:
        if (
            not else_body
            and (do_ctx.is_subblock or do_ctx.in_for_loop or not self._always_exits(then_body))
            and not self._has_non_mut_outer_mutation(then_body, env, do_ctx, live_rest=[])
        ):
            then_lines = self._compile_seq(then_body, then_env, do_ctx=sub_ctx_for(then_body, then_env, True))
            out = self._emit_if_else_lines(make_header(then_lines), then_lines, None)
            if not (do_ctx.is_subblock or do_ctx.in_for_loop) or do_ctx.end_return_vars is not None:
                out.extend(self._compile_seq([], self._invalidate_mutated_env(env, branch_muts), do_ctx=do_ctx))
            return out
        then_lines = self._compile_seq(then_body, then_env, do_ctx=sub_ctx_for(then_body, then_env, do_ctx.is_subblock))
        else_lines = self._compile_seq(else_body, else_env, do_ctx=sub_ctx_for(else_body, else_env, do_ctx.is_subblock))
        return self._emit_if_else_lines(
            make_header(then_lines + else_lines), then_lines, else_lines, is_else_if_stmt=(len(else_body) == 1 and else_body[0].kind == "if")
        )

    def _compile_switch_dt_cond(
        self,
        target_expr: str | None,
        target_tokens: list[Tok] | None,
        target_type: str,
        dt_spec: dict[str, Any],
        env: dict[str, str],
        line: int,
    ) -> str:
        dite_kind = dt_spec["kind"]
        if dite_kind == "range":
            assert target_expr is not None and target_tokens is not None
            low_token: list[Tok] = dt_spec["lo"]
            high_token: list[Tok] = dt_spec["hi"]
            if len(low_token) == 1 and len(high_token) == 1 and low_token[0].kind == "cp" and high_token[0].kind == "cp":
                low_val, high_val = int(low_token[0].meta["int"]), int(high_token[0].meta["int"])
                type_name = char_to_nat_expr(target_expr, target_type, env)
                return f"(0x{low_val:04X} ≤ {type_name} && {type_name} ≤ 0x{high_val:04X})"
            if len(low_token) == 1 and len(high_token) == 1 and low_token[0].kind == "byte" and high_token[0].kind == "byte":
                low_val, high_val = int(low_token[0].meta["int"]), int(high_token[0].meta["int"])
                if target_type == "UInt8":
                    return f"(0x{low_val:02X} ≤ {target_expr} && {target_expr} ≤ 0x{high_val:02X})"
                type_name = self.expr._coerce_nat_arith_operand(target_expr, target_tokens, env, line)
                return f"(0x{low_val:02X} ≤ {type_name} && {type_name} ≤ 0x{high_val:02X})"
            low_expr = self.expr.compile_expr(low_token, env, line)
            high_expr = self.expr.compile_expr(high_token, env, line)
            return f"({low_expr} ≤ {target_expr} && {target_expr} ≤ {high_expr})"
        dt_tokens: list[Tok] = dt_spec["toks"]
        if target_expr is None or target_tokens is None:
            return self.expr.compile_cond(("raw", dt_tokens), env, line)
        if len(dt_tokens) == 1 and dt_tokens[0].kind == "code":
            if target_type in ("String", "") or self.registry.find_refined_type(target_type) is not None:
                lhs = f"{target_expr}.val" if self.registry.find_refined_type(target_type) is not None else target_expr
                return f"(Bikeshed2Lean.isIdentical ({lhs}) ({lean_str(dt_tokens[0].val)}))"
            return f"(Bikeshed2Lean.isIdentical ({target_expr}) (.{sanitize_ident(dt_tokens[0].val.lower())}))"
        return self.expr._compile_single_is(target_expr, target_tokens, "is", dt_tokens, env, line)

    def _compile_switch_assign(
        self,
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
    ) -> list[str]:
        assign_vars: list[str] = stmt.data["vars"]
        target_tokens: list[Tok] | None = stmt.data["target"]
        arms: list[dict[str, Any]] = stmt.data["arms"]
        line = stmt.line
        target_expr = self.expr.compile_expr(target_tokens, env, line) if target_tokens else None
        target_type = self.expr._infer_tokens_type(target_tokens, env, line) if target_tokens else ""

        def fmt_arm_vals(vals: list[list[Tok]], arm_line: int) -> str:
            arm_exprs: list[str] = []
            for val_tokens in vals:
                if len(val_tokens) == 1 and val_tokens[0].kind == "byte":
                    arm_exprs.append(f"({val_tokens[0].val} : Nat)")
                else:
                    arm_exprs.append(self.expr.compile_expr(val_tokens, env, arm_line))
            return arm_exprs[0] if len(arm_exprs) == 1 else "(" + ", ".join(arm_exprs) + ")"

        # Build nested if-then-else expression (final arm becomes `else` if no explicit `otherwise`)
        otherwise_arm = next((arm for arm in arms if any(discriminant["kind"] == "otherwise" for discriminant in arm["dts"])), None)
        cond_arms = [arm for arm in arms if arm is not otherwise_arm]
        if otherwise_arm is not None:
            rhs_expr = fmt_arm_vals(otherwise_arm["vals"], otherwise_arm["line"])
        else:
            last_arm = cond_arms.pop()
            rhs_expr = fmt_arm_vals(last_arm["vals"], last_arm["line"])

        for arm in reversed(cond_arms):
            conds = [
                self._compile_switch_dt_cond(target_expr, target_tokens, target_type, discriminant, env, arm["line"])
                for discriminant in arm["dts"]
            ]
            cond_s = " || ".join(conds)
            val_type_str = fmt_arm_vals(arm["vals"], arm["line"])
            rhs_expr = f"if {cond_s} then {val_type_str} else {rhs_expr}"

        next_env = dict(env)
        slots: list[tuple[str | None, str]] = []
        first_vals = arms[0]["vals"]
        for i, v in enumerate(assign_vars):
            field_var = sanitize_ident(v)
            slots.append((v, field_var))
            next_env[v] = field_var
            var_value_type = first_vals[i]
            value_type = "Nat" if (len(var_value_type) == 1 and var_value_type[0].kind == "byte") else (self.expr._infer_tokens_type(var_value_type, env, line) or "Nat")
            next_env[f"_ty_{v}"] = value_type
            next_env[f"_ty_{field_var}"] = value_type
        lines: list[str] = []
        if len(slots) == 1:
            raw0, initial_field_var = slots[0]
            assert raw0 is not None
            next_ctx = self._emit_assign(raw0, initial_field_var, rhs_expr, do_ctx, lines)
        else:
            next_ctx = self._emit_tuple_assign(slots, rhs_expr, do_ctx, lines)
        lines.extend(self._compile_seq(rest, next_env, do_ctx=next_ctx))
        return lines

    def _compile_switch(
        self,
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
    ) -> list[str]:
        target_tokens: list[Tok] = stmt.data["target"]
        arms: list[dict[str, Any]] = stmt.data["arms"]
        line = stmt.line
        target_expr = self.expr.compile_expr(target_tokens, env, line)
        target_type = self.expr._infer_tokens_type(target_tokens, env, line)

        all_arm_stmts = [s for arm in arms for s in arm["body"]]
        arm_muts = {
            sanitize_ident(v)
            for v in _split_top_vars(
                all_arm_stmts,
                self.registry,
                state_struct_var=self.state_struct_var,
                state_struct_type=self.state_struct_type,
            )
        }
        flat_do = (
            bool(rest)
            and not (self._while_rec is not None and bool(arm_muts & do_ctx.term_vars))
            and not self._has_non_mut_outer_mutation(all_arm_stmts, env, do_ctx, live_rest=rest)
            and not (self.effect == "parse" and self._while_rec is not None and self._stmts_have_direct_continue(all_arm_stmts))
        )

        def compile_arm_body(arm_body: list[Stmt]) -> list[str]:
            if flat_do:
                loc = self._find_do_mut_vars(
                    arm_body,
                    env,
                    exclude_vars=do_ctx.term_vars,
                    falls_through_end=True,
                )
                body_lines = self._compile_seq(
                    arm_body,
                    dict(env),
                    do_ctx=replace(do_ctx, is_subblock=True, end_return_vars=None, end_subtype_proof=False, scope_muts=do_ctx.scope_muts | frozenset(loc)),
                )
                return body_lines or ["pure ()"]
            if self._always_exits(arm_body):
                return self._compile_seq(arm_body, dict(env), do_ctx=do_ctx)
            return self._compile_seq(arm_body + rest, dict(env), do_ctx=do_ctx)

        # Clean Lean `match` when switching on a non-String enum by constructor literal names (`"replacement"`, `"html"`, `"fatal"`)
        is_enum_match = (
            bool(target_type)
            and target_type not in ("String", "Char", "Nat", "Int")
            and uint_bound(target_type) is None
            and self.registry.find_refined_type(target_type) is None
            and all(
                all(
                    discriminant["kind"] == "otherwise"
                    or (discriminant["kind"] == "val" and len(discriminant["toks"]) == 1 and discriminant["toks"][0].kind == "code")
                    for discriminant in arm["dts"]
                )
                for arm in arms
            )
        )
        if is_enum_match:
            out = [f"match {target_expr} with"]
            for arm in arms:
                patterns: list[str] = []
                for discriminant in arm["dts"]:
                    if discriminant["kind"] == "otherwise":
                        patterns.append("_")
                    else:
                        patterns.append(f".{sanitize_ident(discriminant['toks'][0].val.lower())}")
                branch_lines = compile_arm_body(arm["body"])
                out.append(f"| {' | '.join(patterns)} =>")
                out.extend("  " + lean_line for lean_line in branch_lines)
            if flat_do:
                out.extend(self._compile_seq(rest, self._invalidate_mutated_env(env, arm_muts), do_ctx=do_ctx))
            return out

        # General `if ... then ... else if ... else ...` chain
        otherwise_arm = next((arm for arm in arms if any(discriminant["kind"] == "otherwise" for discriminant in arm["dts"])), None)
        cond_arms = [arm for arm in arms if arm is not otherwise_arm]
        if otherwise_arm is not None:
            cur_lines: list[str] | None = compile_arm_body(otherwise_arm["body"])
        elif flat_do or do_ctx.is_subblock or do_ctx.in_for_loop:
            cur_lines = None
        else:
            cur_lines = self._compile_seq(rest, dict(env), do_ctx=do_ctx)
        for assert_idx in range(len(cond_arms) - 1, -1, -1):
            arm = cond_arms[assert_idx]
            conds = [
                self._compile_switch_dt_cond(target_expr, target_tokens, target_type, discriminant, env, arm["line"])
                for discriminant in arm["dts"]
            ]
            cond_s = " || ".join(conds)
            then_lines = compile_arm_body(arm["body"])
            cur_lines = self._emit_if_else_lines(
                f"if {cond_s} then",
                then_lines,
                cur_lines,
                is_else_if_stmt=(assert_idx < len(cond_arms) - 1),
            )
        out = cur_lines or []
        if flat_do:
            out.extend(self._compile_seq(rest, self._invalidate_mutated_env(env, arm_muts), do_ctx=do_ctx))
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
        do_ctx: _DoContext,
    ) -> list[str]:
        """Compile a native Lean 4 `for <pat> in <seq> do` loop inside a `do`-block (`Id.run do` or `ParseM`)."""
        body_env.pop("_skip_loop", None)
        body_env.pop("_skip_n", None)
        exclude_vars = do_ctx.term_vars
        if self.effect == "parse":
            exclude_vars = exclude_vars | frozenset(sanitize_ident(v) for v in self._find_bound_var_in_stmts(body))
        inner_muts = self._find_do_mut_vars(body, body_env, exclude_vars=exclude_vars, falls_through_end=True)
        body_do_ctx = replace(
            do_ctx,
            in_for_loop=True,
            is_subblock=True,
            end_return_vars=None,
            end_subtype_proof=False,
            scope_muts=do_ctx.scope_muts | frozenset(inner_muts),
        )
        body_lines = self._compile_seq(body, body_env, do_ctx=body_do_ctx)
        out = [f"for {iter_pat} in {seq_expr} do"]
        out.extend("  " + lean_line for lean_line in (body_lines or ["pure ()"]))
        loop_muts = _split_top_vars(
            body,
            self.registry,
            state_struct_var=self.state_struct_var,
            state_struct_type=self.state_struct_type,
        )
        out.extend(self._compile_seq(rest, self._invalidate_mutated_env(env, loop_muts), do_ctx=do_ctx))
        return out

    def _prep_foreach_state(
        self,
        body: list[Stmt],
        env: dict[str, str],
        exclude_vars: set[str],
    ) -> tuple[list[str], str, dict[str, str]]:
        """Collect mutated outer vars and build `(mut_vars, state_binder, body_env)` for callback-style loops."""
        excluded_sanitized = {sanitize_ident(v) for v in exclude_vars}
        mut_vars = sorted(
            v
            for v in _split_top_vars(
                body,
                self.registry,
                state_struct_var=self.state_struct_var,
                state_struct_type=self.state_struct_type,
            )
            if (v in env or sanitize_ident(v) in env) and v not in exclude_vars and sanitize_ident(v) not in excluded_sanitized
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

    def _compile_foreach_callback(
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
        do_ctx: _DoContext,
    ) -> list[str]:
        """Lower a non-skip `foreach`/`foreach_map` via `forEachLoop` / `forEachLoopM` when mutating excluded outer vars."""
        is_parse = self.effect == "parse"
        mut_vars, state_binder, callback_env = self._prep_foreach_state(body, env, exclude_vars)
        callback_env.update(iter_bindings)
        callback_env.update(iter_types)
        callback_env.pop("_skip_loop", None)
        callback_env.pop("_skip_n", None)
        return_type = do_ctx.in_loop_ret or (self.ret_type if is_parse else self._full_return_type())
        prev_while = self._while_rec
        self._while_rec = None
        try:
            cb_exclude = frozenset(sanitize_ident(v) for v in self._find_bound_var_in_stmts(body)) if is_parse else frozenset()
            init_mut_lines, callback_do_ctx = self._init_do_scope(
                body,
                callback_env,
                ordered_vars=[sanitize_ident(v) for v in mut_vars],
                exclude_vars=cb_exclude,
                falls_through_end=True,
                in_loop_ret=return_type,
                loop_state_vars=mut_vars,
            )
            body_lines = init_mut_lines + self._compile_seq(body, callback_env, do_ctx=callback_do_ctx)
        finally:
            self._while_rec = prev_while
        if is_parse:
            out = [f"let loopResult ← Bikeshed2Lean.forEachLoopM ({seq_expr}) (fun {iter_pat} {state_binder} => do"]
        else:
            out = [f"let loopResult := Bikeshed2Lean.forEachLoop ({seq_expr}) (fun {iter_pat} {state_binder} => Id.run do"]
        out.extend("  " + lean_line for lean_line in body_lines)
        out.append(f") {self._state_tuple(mut_vars, env)}")
        return self._emit_loop_outcome_match(out, "loopResult", mut_vars, rest, env, do_ctx=do_ctx, refresh_ptr=is_parse)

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
            param_var = sanitize_ident(v)
            param_type = env.get(f"_ty_{v}", "")
            if param_type and not is_bare_type_ctor(param_type, self.registry):
                param_binders.append(f"({param_var} : {param_type})")
                param_types.append(param_type)
            else:
                param_binders.append(param_var)
                param_types.append("_")
            body_env[v] = param_var
            if param_type:
                body_env[f"_ty_{param_var}"] = param_type
            if refresh_ptr and v == "pointer":
                self._refresh_local_ptr(body_env, param_var)
        if len(param_types) > 1:
            parts = [f"({pt})" if (wrap_spaces and " " in pt) else pt for pt in param_types]
            state_type = " × ".join(parts)
        else:
            state_type = param_types[0]
        return param_binders, param_types, state_type, body_env

    def _compile_foreach(
        self,
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
    ) -> list[str]:
        loop_var: str = stmt.data["var"]
        seq_tokens: list[Tok] = stmt.data["seq"]
        body: list[Stmt] = stmt.data["body"]
        line = stmt.line

        seq_iter_expr, elem_type = self._compile_seq_iter_info(seq_tokens, env, line)
        lean_var = sanitize_ident(loop_var)
        use_skip = _has_skip_or_lookahead(body)

        if not use_skip:
            body_muts_san = {
                sanitize_ident(v)
                for v in _split_top_vars(
                    body,
                    self.registry,
                    state_struct_var=self.state_struct_var,
                    state_struct_type=self.state_struct_type,
                )
            }
            if (
                not (self._while_rec is not None and bool(body_muts_san & do_ctx.term_vars))
                and not self._has_non_mut_outer_mutation(body, env, do_ctx, exclude_locals={loop_var})
            ):
                if lean_var in do_ctx.active_muts:
                    lean_var = f"iter{lean_var[0].upper()}{lean_var[1:]}"
                body_env = dict(env)
                body_env[loop_var] = lean_var
                if elem_type:
                    body_env[f"_ty_{loop_var}"] = elem_type
                    body_env[f"_ty_{lean_var}"] = elem_type
                return self._compile_for_do_loop(lean_var, seq_iter_expr, body, body_env, rest, env, do_ctx=do_ctx)
            iter_tys = {f"_ty_{loop_var}": elem_type, f"_ty_{lean_var}": elem_type} if elem_type else {}
            return self._compile_foreach_callback(
                lean_var, seq_iter_expr, body, {loop_var: lean_var}, iter_tys, {loop_var}, rest, env, do_ctx=do_ctx
            )

        # Skip-count / lookahead loops use `Bikeshed2Lean.forEachSkipLoop` with a `LoopStep` `Id.run do` callback.
        mut_vars, state_binder, body_env = self._prep_foreach_state(body, env, {loop_var})
        body_env[loop_var] = lean_var
        if elem_type:
            body_env[f"_ty_{loop_var}"] = elem_type
            body_env[f"_ty_{lean_var}"] = elem_type
        body_env["_idx"] = "idx"
        body_env["_skip_loop"] = "1"
        body_env["_skip_n"] = "0"
        return_type = do_ctx.in_loop_ret or self._full_return_type()
        prev_while = self._while_rec
        self._while_rec = None
        try:
            init_mut_lines, callback_do_ctx = self._init_do_scope(
                body,
                body_env,
                ordered_vars=[sanitize_ident(v) for v in mut_vars],
                falls_through_end=True,
                in_loop_ret=return_type,
                loop_state_vars=mut_vars,
            )
            body_lines = init_mut_lines + self._compile_seq(body, body_env, do_ctx=callback_do_ctx)
        finally:
            self._while_rec = prev_while
        index_binder = "idx" if any(re.search(r"\bidx\b", lean_line) for lean_line in body_lines) else "_idx"
        out = [f"let loopResult := Bikeshed2Lean.forEachSkipLoop ({seq_iter_expr}) (fun {index_binder} {lean_var} {state_binder} => Id.run do"]
        out.extend("  " + lean_line for lean_line in body_lines)
        out.append(f") {self._state_tuple(mut_vars, env)}")
        return self._emit_loop_outcome_match(out, "loopResult", mut_vars, rest, env, do_ctx=do_ctx)

    def _compile_foreach_map(
        self,
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
    ) -> list[str]:
        key_raw: str = stmt.data["key_var"]
        val_raw: str = stmt.data["val_var"]
        body: list[Stmt] = stmt.data["body"]
        key_var = sanitize_ident(key_raw)
        val_var = sanitize_ident(val_raw)
        seq_expr = self.expr.compile_expr(stmt.data["seq"], env, stmt.line)
        body_muts_san = {
            sanitize_ident(v)
            for v in _split_top_vars(
                body,
                self.registry,
                state_struct_var=self.state_struct_var,
                state_struct_type=self.state_struct_type,
            )
        }
        if (
            not (self._while_rec is not None and bool(body_muts_san & do_ctx.term_vars))
            and not self._has_non_mut_outer_mutation(body, env, do_ctx, exclude_locals={key_raw, val_raw})
        ):
            if key_var in do_ctx.active_muts:
                key_var = f"iter{key_var[0].upper()}{key_var[1:]}"
            if val_var in do_ctx.active_muts:
                val_var = f"iter{val_var[0].upper()}{val_var[1:]}"
            body_env = dict(env)
            body_env[key_raw] = key_var
            body_env[val_raw] = val_var
            return self._compile_for_do_loop(f"({key_var}, {val_var})", seq_expr, body, body_env, rest, env, do_ctx=do_ctx)
        return self._compile_foreach_callback(
            f"({key_var}, {val_var})", seq_expr, body, {key_raw: key_var, val_raw: val_var}, {}, {key_raw, val_raw}, rest, env, do_ctx=do_ctx
        )

    def _build_loop_ok_pat(
        self,
        mut_vars: list[str],
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
        refresh_ptr: bool = False,
    ) -> tuple[str, list[tuple[str, str]], dict[str, str]]:
        """Build the post-loop binder pattern, active-`let mut` writebacks, and updated env."""
        next_env = dict(env)
        post_assigns: list[tuple[str, str]] = []
        loop_state_san = {sanitize_ident(x) for x in do_ctx.loop_state_vars} if do_ctx.loop_state_vars is not None else set()
        end_return_san = {sanitize_ident(x) for x in do_ctx.end_return_vars} if do_ctx.end_return_vars is not None else set()
        if not mut_vars:
            return "_", post_assigns, next_env
        patterns: list[str] = []
        for v in mut_vars:
            next_var = sanitize_ident(v)
            used = (
                ((do_ctx.is_subblock or do_ctx.in_for_loop) and next_var in do_ctx.active_muts)
                or _stmts_mention_var(rest, v)
                or next_var in loop_state_san
                or next_var in end_return_san
                or self._is_mut_pos_var(v)
                or self._is_mut_self_var(v)
            )
            if not used:
                patterns.append("_")
            elif next_var in do_ctx.active_muts:
                temp_var = f"after{next_var[0].upper()}{next_var[1:]}"
                patterns.append(temp_var)
                post_assigns.append((next_var, temp_var))
                next_env[v] = next_var
                if refresh_ptr and v == "pointer":
                    self._refresh_local_ptr(next_env, next_var)
            else:
                patterns.append(next_var)
                next_env[v] = next_var
                if refresh_ptr and v == "pointer":
                    self._refresh_local_ptr(next_env, next_var)
        ok_pat = patterns[0] if len(patterns) == 1 else "(" + ", ".join(patterns) + ")"
        return ok_pat, post_assigns, next_env

    def _emit_loop_outcome_match(
        self,
        out: list[str],
        scrutinee: str,
        mut_vars: list[str],
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
        refresh_ptr: bool = False,
    ) -> list[str]:
        """Match a `LoopOutcome` from `forEachSkipLoop`, `forEachLoopM`, or `let rec loop`, writing back any outer `let mut` vars."""
        ok_pat, post_assigns, next_env = self._build_loop_ok_pat(mut_vars, rest, env, do_ctx=do_ctx, refresh_ptr=refresh_ptr)
        out.append(f"match {scrutinee} with")
        if self._while_rec is not None:
            _, _, outer_direct, _ = self._while_rec
            early_ret_expr = "value" if outer_direct else "Bikeshed2Lean.LoopOutcome.earlyReturn value"
            out.append(f"| .earlyReturn value => return {early_ret_expr}")
        elif do_ctx.in_loop_ret is not None:
            out.append("| .earlyReturn value => return Bikeshed2Lean.LoopStep.ret value")
        else:
            out.append("| .earlyReturn value => return value")
        rest_lines = [f"{lean_var} := {temp_var}" for lean_var, temp_var in post_assigns] + self._compile_seq(rest, next_env, do_ctx=do_ctx)
        if not rest_lines:
            out.append(f"| .completed {ok_pat} => pure ()")
        elif len(rest_lines) == 1:
            out.append(f"| .completed {ok_pat} => {rest_lines[0]}")
        else:
            out.append(f"| .completed {ok_pat} =>")
            out.extend("  " + lean_line for lean_line in rest_lines)
        return out

    def _compile_while(
        self,
        stmt: Stmt,
        rest: list[Stmt],
        env: dict[str, str],
        *,
        do_ctx: _DoContext,
    ) -> list[str]:
        is_parse = self.effect == "parse"
        term: dict[str, Any] | None = stmt.data.get("termination")
        line = stmt.line
        if term is None:
            raise CompileError(
                '`While` loop is missing a termination measure; add a `Note: Termination: ...` or `<p class="note">Termination: ...</p>` note.',
                source=self.source,
                line=line,
            )

        body: list[Stmt] = stmt.data["body"]
        mut_vars = sorted(
            v
            for v in _split_top_vars(
                body,
                self.registry,
                state_struct_var=self.state_struct_var,
                state_struct_type=self.state_struct_type,
            )
            if v in env
        )
        if not mut_vars:
            raise CompileError("`While` loop mutates no state variables.", source=self.source, line=line)

        loop_fn = self._alloc_loop_name()
        param_binders, _, state_type, body_env = self._prep_while_params(mut_vars, env, wrap_spaces=is_parse, refresh_ptr=is_parse)
        body_env.pop("_skip_loop", None)
        body_env.pop("_skip_n", None)
        return_type = do_ctx.in_loop_ret or (self.ret_type if is_parse else self._full_return_type())
        cond_expr = self.expr.compile_cond(stmt.data["cond"], body_env, line)
        if is_parse:
            use_outcome = self._has_return_stmt(body)
            direct_ret = not use_outcome
        else:
            direct_ret = (
                (cond_expr == "true")
                and (not _has_break(body))
                and (not rest)
                and (self._while_rec is None)
                and (do_ctx.in_loop_ret is None)
                and (not do_ctx.is_subblock)
                and (not do_ctx.in_for_loop)
            )
            use_outcome = not direct_ret

        if not is_parse:
            indexed_elem = _extract_indexed_elem_from_cond(stmt.data["cond"], body_env, self.expr, line)
            if indexed_elem is not None:
                body_env["_that_elem"], body_env["_ty__that_elem"] = indexed_elem

        bound_invariant: tuple[str, int, str] | None = None
        local_ptr_guard: str | None = None
        skip_invariant: tuple[str, str, str, str] | None = None
        init_skip_proof: str | None = None
        if is_parse:
            # For `N - v` termination, thread `(boundProof : v ≤ N)` when `v < N` is not already in `cond_expr`.
            if term["kind"] == "sub" and term["var"] in body_env:
                bound_var_name = body_env[term["var"]]
                bound_val = int(term["bound"])
                if f"{bound_var_name} < {bound_val}" not in cond_expr:
                    hyp_name = "boundProof"
                    param_binders.append(f"({hyp_name} : {bound_var_name} ≤ {bound_val})")
                    bound_invariant = (term["var"], bound_val, hyp_name)
            if term["kind"] == "remaining_cps" and "_local_ptr_cs" in body_env and "pointer" in body_env:
                chars_len_target = body_env.get("_local_ptr_cs_expr") or body_env["_local_ptr_cs"]
                pointer_lean = body_env["pointer"]
                term_expr = f"((List.length {chars_len_target} : Int) - {pointer_lean}).toNat"
                local_ptr_guard = f"0 ≤ {pointer_lean} ∧ {pointer_lean} < (List.length {chars_len_target} : Int)"
            else:
                term_expr, _ = self._format_termination(term, body_env, line)
            decreasing_tactic = "all_goals ((try simp_all +zetaDelta); try omega)"
        else:
            # Check if this `While` loop is preceded AND ended by the same `collect_while_skip` call (invariant threading)
            last_skip = _last_mut_pos_skip_in_stmts(body)
            if last_skip is not None and term.get("kind") == "remaining_cps":
                last_pred, last_seq, last_pos = last_skip
                if env.get(f"_last_skip_pred_{last_pos}") == last_pred and last_pos in body_env:
                    seq_list_expr = env.get(f"_last_skip_seq_{last_pos}", to_chars_expr(last_seq, env.get(f"_ty_{last_seq}", ""), env))
                    pre_pos_expr = env.get(f"_last_skip_prev_{last_pos}", "0")
                    invariant_name = "skipInvariant"
                    pos_lean_name = body_env[last_pos]
                    param_binders.append(
                        f"({invariant_name} : ∀ inBounds : {pos_lean_name} < {seq_list_expr}.length, ({last_pred}) ({seq_list_expr}[{pos_lean_name}]) = false)"
                    )
                    skip_invariant = (last_pred, seq_list_expr, last_pos, invariant_name)
                    init_skip_proof = f"(fun inBounds => Bikeshed2Lean.collectWhile_stop ({last_pred}) {seq_list_expr} {pre_pos_expr} inBounds)"
            term_expr, decreasing_tactic = self._format_termination(
                term,
                body_env,
                line,
                uses_mut_pos=_stmts_call_mut_pos(body, self.registry),
            )

        term_var_set: set[str] = {
            sanitize_ident(v) for v in mut_vars if re.search(rf"\b{re.escape(sanitize_ident(v))}\b", term_expr)
        }
        if is_parse:
            term_var_set.update(sanitize_ident(v) for v in self._find_bound_var_in_stmts(body))
            if bound_invariant is not None:
                term_var_set.add(sanitize_ident(bound_invariant[0]))
        term_vars = frozenset(term_var_set)

        prev_while = self._while_rec
        prev_skip_invariant = self._while_skip_invariant
        prev_bound_invariant = self._while_bound_invariant
        self._while_rec = (loop_fn, mut_vars, direct_ret, return_type)
        self._while_skip_invariant = skip_invariant
        self._while_bound_invariant = bound_invariant
        self._while_depth += 1
        try:
            inner_init_muts, body_do_ctx = self._init_do_scope(
                body,
                body_env,
                ordered_vars=[sanitize_ident(v) for v in mut_vars],
                exclude_vars=term_vars,
                falls_through_end=True,
                in_loop_ret=return_type,
                loop_state_vars=mut_vars,
                term_vars=term_vars,
            )
            body_lines = self._compile_seq(body, body_env, do_ctx=body_do_ctx)
        finally:
            self._while_depth -= 1
            for depth_key in [k for k in self._while_counts if k > self._while_depth]:
                self._while_counts.pop(depth_key, None)
            self._while_rec = prev_while
            self._while_skip_invariant = prev_skip_invariant
            self._while_bound_invariant = prev_bound_invariant

        state_type_arg = f"({state_type})" if "_" not in state_type else "_"
        if use_outcome:
            inner_ret_type = f"Bikeshed2Lean.LoopOutcome {state_type_arg} ({return_type})"
            base_val = f"Bikeshed2Lean.LoopOutcome.completed {self._state_tuple(mut_vars, body_env)}"
        elif is_parse:
            inner_ret_type = state_type_arg
            base_val = self._state_tuple(mut_vars, body_env)
        else:
            inner_ret_type = return_type
            base_val = ""
        if is_parse:
            err_type = self.error_type or "Unit"
            return_sig = f" : Bikeshed2Lean.ParseM {err_type} ({inner_ret_type})" if use_outcome else f" : Bikeshed2Lean.ParseM {err_type} {inner_ret_type}"
            loop_header_rhs = " := do"
            base_ret = f"pure ({base_val})" if use_outcome else f"pure {base_val}"
        else:
            return_sig = f" : {inner_ret_type}"
            loop_header_rhs = " := Id.run do"
            base_ret = f"return {base_val}"
        out: list[str] = [f"let rec {loop_fn} {' '.join(param_binders)}{return_sig}{loop_header_rhs}"]
        if not is_parse and cond_expr == "true":
            out.extend("  " + lean_line for lean_line in inner_init_muts + body_lines)
        else:
            cond_header = (
                f"if _loopCondition : ({cond_expr}) then"
                if is_parse
                else (f"if loopCondition : {cond_expr} then" if skip_invariant is not None else f"if {cond_expr} then")
            )
            cond_block = [cond_header, *("  " + lean_line for lean_line in inner_init_muts + body_lines), "else", f"  {base_ret}"]
            if local_ptr_guard is not None:
                cond_block = [f"if _pointerProof : ({local_ptr_guard}) then", *("  " + lean_line for lean_line in cond_block), "else", f"  {base_ret}"]
            out.extend("  " + lean_line for lean_line in cond_block)
        out.append(f"termination_by {term_expr}")
        out.append(f"decreasing_by {decreasing_tactic}")

        init_args = " ".join(env.get(v, sanitize_ident(v)) for v in mut_vars)
        if is_parse and bound_invariant is not None:
            init_args += " (by (try simp_all +zetaDelta); try omega)"
        elif init_skip_proof is not None:
            init_args += " " + init_skip_proof
        if is_parse and not use_outcome:
            ok_pat, post_assigns, next_env = self._build_loop_ok_pat(mut_vars, rest, env, do_ctx=do_ctx, refresh_ptr=True)
            out.append(f"let {ok_pat} ← {loop_fn} {init_args}")
            out.extend(f"{lean_var} := {temp_var}" for lean_var, temp_var in post_assigns)
            return out + self._compile_seq(rest, next_env, do_ctx=do_ctx)
        if is_parse:
            out.append(f"let loopResult ← {loop_fn} {init_args}")
            return self._emit_loop_outcome_match(out, "loopResult", mut_vars, rest, env, do_ctx=do_ctx, refresh_ptr=True)
        if direct_ret:
            out.append(f"return {loop_fn} {init_args}")
            return out
        return self._emit_loop_outcome_match(out, f"{loop_fn} {init_args}", mut_vars, rest, env, do_ctx=do_ctx)

    @staticmethod
    def _indent_expr(lines: list[str], pad: str) -> str:
        if len(lines) == 1:
            return lines[0]
        return "\n" + "\n".join(pad + lean_line for lean_line in lines)

    def _format_termination(
        self,
        term: dict[str, Any],
        env: dict[str, str],
        line: int,
        *,
        uses_mut_pos: bool = False,
    ) -> tuple[str, str]:
        term_kind = term["kind"]
        tactic = "all_goals (try simp_all; try omega)"
        if term_kind in ("remaining_bytes", "remaining_items"):
            seq = env.get(term["seq"], sanitize_ident(term["seq"]))
            # Find index variable in env (`i`, `position`, `idx`, `pointer`)
            idx_v = next((env[k] for k in ("position", "i", "idx", "pointer") if k in env), "i")
            return f"{seq}.length - {idx_v}", tactic
        if term_kind == "remaining_cps":
            seq = env.get(term["seq"], sanitize_ident(term["seq"]))
            seq_type = env.get(f"_ty_{term['seq']}", "")
            len_expr = (
                f"{to_chars_expr(seq, seq_type, env)}.length"
                if (seq_type == "String" or is_string_like_type(seq_type, env))
                else f"{seq}.length"
            )
            idx_v = next((env[k] for k in ("position", "i", "idx", "pointer") if k in env), "position")
            collect_while_tactic = "all_goals (try dsimp +zetaDelta at *; try omega)" if uses_mut_pos else tactic
            return f"{len_expr} - {idx_v}", collect_while_tactic
        if term_kind == "remaining_cus":
            seq = env.get(term["seq"], sanitize_ident(term["seq"]))
            seq_type = env.get(f"_ty_{term['seq']}", "")
            len_expr = f"(Bikeshed2Lean.utf16CodeUnits {seq}).length" if seq_type == "String" else f"{seq}.length"
            idx_v = next((env[k] for k in ("i", "position", "idx") if k in env), "i")
            return f"{len_expr} - {idx_v}", tactic
        if term_kind == "sub":
            v = env.get(term["var"], sanitize_ident(term["var"]))
            return f"{term['bound']} - {v}", tactic
        if term_kind == "len_sub":
            seq = env.get(term["seq"], sanitize_ident(term["seq"]))
            seq_type = env.get(f"_ty_{term['seq']}", "")
            v = env.get(term["var"], sanitize_ident(term["var"]))
            extra = f" + {term['extra']}" if term.get("extra") else ""
            len_ref = term.get("len_ref")
            if isinstance(len_ref, Tok):
                len_symbol = self.registry.resolve_token(len_ref, line, required=False)
                if len_symbol is not None and len_symbol.kind in ("algorithm", "alias", "lookup-table"):
                    fn_name = self.expr._function_name_for(len_symbol)
                    return f"({fn_name} {seq}{extra}) - {v}", tactic
            len_expr = f"(Bikeshed2Lean.utf16CodeUnits {seq}).length" if seq_type == "String" else f"{seq}.length"
            return f"{len_expr}{extra} - {v}", tactic
        if term_kind == "consumer":
            queue_expr = env.get(term["queue"], sanitize_ident(term["queue"]))
            opt = env.get(term["opt"], sanitize_ident(term["opt"])) if term.get("opt") and term["opt"] in env else None
            measure = f"{queue_expr}.length + (if {opt}.isSome then 1 else 0)" if opt else f"{queue_expr}.length"
            return (
                measure,
                "all_goals (try simp_all +zetaDelta [Option.isSome_iff_ne_none]; try (split <;> simp_all); try omega)",
            )
        if term_kind == "var":
            v = env.get(term["var"], sanitize_ident(term["var"]))
            if env.get(f"_ty_{term['var']}") == "Int" or env.get(f"_ty_{v}") == "Int":
                return f"{v}.toNat", tactic
            return v, tactic
        raise CompileError(f"Unsupported termination measure kind {term_kind!r}", source=self.source, line=line)

    # --- Shared Control-Flow & ParseM Helpers ---

    def _has_non_mut_outer_mutation(
        self,
        stmts: list[Stmt],
        env: dict[str, str],
        do_ctx: _DoContext,
        *,
        exclude_locals: set[str] | None = None,
        live_rest: list[Stmt] | None = None,
    ) -> bool:
        """Return True if `stmts` mutates any in-scope outer var in `env` that is not an active `let mut` (or adjusts `_skip_n`)."""
        if env.get("_skip_loop") == "1" and _has_skip_or_lookahead(stmts):
            return True
        excluded_san = {sanitize_ident(v) for v in (exclude_locals or ())}
        mutated = _split_top_vars(
            stmts,
            self.registry,
            state_struct_var=self.state_struct_var,
            state_struct_type=self.state_struct_type,
        )
        loop_state_san = {sanitize_ident(x) for x in do_ctx.loop_state_vars} if do_ctx.loop_state_vars is not None else set()
        end_return_san = {sanitize_ident(x) for x in do_ctx.end_return_vars} if do_ctx.end_return_vars is not None else set()
        for v in mutated:
            san = sanitize_ident(v)
            if san in excluded_san or not (v in env or san in env) or san in do_ctx.active_muts:
                continue
            if live_rest is None:
                return True
            if (
                _stmts_mention_var(live_rest, v)
                or san in loop_state_san
                or san in end_return_san
                or self._is_mut_pos_var(v)
                or self._is_mut_self_var(v)
            ):
                return True
        return False

    @staticmethod
    def _stmts_have_direct_continue(stmts: list[Stmt]) -> bool:
        """Return True if `stmts` contains a `continue` targeting the enclosing loop (not nested in an inner loop)."""
        for stmt in stmts:
            if stmt.kind == "continue":
                return True
            if stmt.kind == "if" and (
                ImperativeCompiler._stmts_have_direct_continue(stmt.data["then"])
                or ImperativeCompiler._stmts_have_direct_continue(stmt.data["else"])
            ):
                return True
            if stmt.kind == "switch" and any(
                ImperativeCompiler._stmts_have_direct_continue(arm["body"]) for arm in stmt.data["arms"]
            ):
                return True
        return False

    @staticmethod
    def _always_exits(stmts: list[Stmt]) -> bool:
        if not stmts:
            return False
        for stmt in stmts:
            if stmt.kind in ("return", "return_failure", "throw", "break", "continue"):
                return True
            if stmt.kind == "if" and ImperativeCompiler._always_exits(stmt.data["then"]) and ImperativeCompiler._always_exits(stmt.data["else"]):
                return True
            if stmt.kind == "switch":
                arms = stmt.data["arms"]
                has_otherwise = any(any(d["kind"] == "otherwise" for d in arm["dts"]) for arm in arms)
                if has_otherwise and arms and all(ImperativeCompiler._always_exits(arm["body"]) for arm in arms):
                    return True
        return False

    @staticmethod
    def _has_loop_ctrl_or_return(stmts: list[Stmt]) -> bool:
        for stmt in stmts:
            if stmt.kind in ("return", "break", "continue"):
                return True
            if stmt.kind == "if" and (
                ImperativeCompiler._has_loop_ctrl_or_return(stmt.data["then"])
                or ImperativeCompiler._has_loop_ctrl_or_return(stmt.data["else"])
            ):
                return True
            if stmt.kind == "switch" and any(
                ImperativeCompiler._has_loop_ctrl_or_return(arm["body"]) for arm in stmt.data["arms"]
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
        for stmt in stmts:
            if stmt.kind == "return":
                return True
            if stmt.kind == "if" and (
                ImperativeCompiler._has_return_stmt(stmt.data["then"])
                or ImperativeCompiler._has_return_stmt(stmt.data["else"])
            ):
                return True
            if stmt.kind == "switch" and any(
                ImperativeCompiler._has_return_stmt(arm["body"]) for arm in stmt.data["arms"]
            ):
                return True
            if stmt.kind in ("while", "foreach", "foreach_map") and ImperativeCompiler._has_return_stmt(stmt.data["body"]):
                return True
        return False

    @staticmethod
    def _find_bound_var_in_stmts(stmts: list[Stmt]) -> dict[str, int]:
        found: dict[str, int] = {}
        for stmt in stmts:
            if stmt.kind == "while":
                token = stmt.data.get("termination")
                if token and token.get("kind") == "sub" and token.get("var") and token["var"] not in found:
                    found[token["var"]] = int(token["bound"])
            elif stmt.kind == "if":
                for sub in (stmt.data["then"], stmt.data["else"]):
                    for k, v in ImperativeCompiler._find_bound_var_in_stmts(sub).items():
                        found.setdefault(k, v)
            elif stmt.kind == "switch":
                for arm in stmt.data["arms"]:
                    for k, v in ImperativeCompiler._find_bound_var_in_stmts(arm["body"]).items():
                        found.setdefault(k, v)
        return found

    @staticmethod
    def _stmt_checks_var_with_fail(stmt: Stmt, var_name: str) -> bool:
        if stmt.kind != "if":
            return False
        if _cond_mentions_var(stmt.data["cond"], var_name):
            # Check if any branch contains `return_failure` (directly or nested in `if`)
            def has_fail(stmts: list[Stmt]) -> bool:
                for x in stmts:
                    if x.kind == "return_failure":
                        return True
                    if x.kind == "if" and (has_fail(x.data["then"]) or has_fail(x.data["else"])):
                        return True
                return False

            return has_fail(stmt.data["then"]) or has_fail(stmt.data["else"])
        return False

    @staticmethod
    def _branch_sets_var_first(stmts: list[Stmt], var_name: str) -> bool:
        """Return True if `stmts` assigns `var_name` via `set` before reading it."""
        for stmt in stmts:
            if stmt.kind == "set":
                target = stmt.data.get("target", [])
                if len(target) == 1 and target[0].kind == "var" and target[0].val == var_name:
                    return not any(token.kind == "var" and token.val == var_name for token in stmt.data.get("expr", []))
            if _stmts_mention_var([stmt], var_name):
                return False
        return False

    def _infer_null_var_type(self, var_name: str, stmts: list[Stmt], env: dict[str, str], line: int) -> str:
        cur_env = dict(env)
        for stmt in stmts:
            if stmt.kind == "let":
                var_types = stmt.data.get("var_types", {})
                expr_tokens = stmt.data.get("expr", [])
                inferred = self._infer_expr_type(expr_tokens, cur_env, None) or self.expr._infer_tokens_type(expr_tokens, cur_env, line)
                for v in stmt.data.get("vars", []):
                    value_type = var_types.get(v) or inferred
                    if value_type:
                        cur_env[f"_ty_{v}"] = value_type
            elif stmt.kind == "set":
                target = stmt.data.get("target", [])
                if len(target) == 1 and target[0].kind == "var" and target[0].val == var_name:
                    expr_tokens = stmt.data.get("expr", [])
                    expr_type = self.expr._infer_tokens_type(expr_tokens, cur_env, line) or self._infer_expr_type(expr_tokens, cur_env, None)
                    if expr_type:
                        if expr_type.startswith("Option "):
                            inner = expr_type[len("Option ") :].strip()
                            if inner and inner != "_":
                                return inner
                        else:
                            return expr_type
            elif stmt.kind == "if":
                then_env = dict(cur_env)
                else_env = dict(cur_env)
                dite_ok, dite_info = _extract_dite_refinements(stmt.data["cond"], cur_env, self.expr, self.registry, stmt.line)
                if dite_ok or dite_info:
                    self._apply_dite_branches(dite_info, "_h_infer", then_env, else_env)
                inferred_type = self._infer_null_var_type(var_name, stmt.data["then"], then_env, line) or self._infer_null_var_type(var_name, stmt.data["else"], else_env, line)
                if inferred_type:
                    return inferred_type
            elif stmt.kind in ("while", "foreach", "foreach_map"):
                inferred_type = self._infer_null_var_type(var_name, stmt.data["body"], cur_env, line)
                if inferred_type:
                    return inferred_type
        return ""

    def _infer_empty_list_elem_type(self, var_name: str, stmts: list[Stmt], env: dict[str, str], line: int) -> str:
        for stmt in stmts:
            if stmt.kind in ("append", "prepend"):
                target = stmt.data.get("target", [])
                if any(isinstance(token, Tok) and token.kind == "var" and token.val == var_name for token in target):
                    expr_tokens = stmt.data.get("expr", [])
                    elem_type = self.expr._infer_tokens_type(expr_tokens, env, line)
                    if elem_type:
                        return elem_type
                    # Check `<var>[0]` where `<var>` is assigned from an option-tuple parser in the same block
                    if len(expr_tokens) >= 2 and expr_tokens[0].kind == "var" and expr_tokens[1].kind == "text" and expr_tokens[1].val.strip() == "[0]":
                        return "Nat"
            elif stmt.kind == "if":
                inferred_type = self._infer_empty_list_elem_type(var_name, stmt.data["then"], env, line) or self._infer_empty_list_elem_type(var_name, stmt.data["else"], env, line)
                if inferred_type:
                    return inferred_type
            elif stmt.kind in ("while", "foreach", "foreach_map"):
                inferred_type = self._infer_empty_list_elem_type(var_name, stmt.data["body"], env, line)
                if inferred_type:
                    return inferred_type
        return ""

    # --- Monadic `StepM` (State-Machine) Compilation ---

    def _step_end_stmt(self) -> str:
        return "pure (Bikeshed2Lean.LoopStep.continue_ ())" if self._in_step_foreach else "pure ()"

    def _stmts_mutate_env(self, stmts: list[Stmt]) -> bool:
        for stmt in stmts:
            if stmt.kind in ("set", "append", "prepend", "replace_at", "call_stmt", "inc", "dec", "foreach"):
                return True
            if stmt.kind == "if" and (self._stmts_mutate_env(stmt.data["then"]) or self._stmts_mutate_env(stmt.data["else"])):
                return True
        return False

    def _step_mutated_env_fields(self, stmts: list[Stmt]) -> set[str]:
        """Collect which `Env` field names are mutated inside `stmts`."""
        muts: set[str] = set()
        for stmt in stmts:
            k = stmt.kind
            if k in ("set", "append", "prepend", "inc", "dec"):
                target = stmt.data.get("target") or []
                if isinstance(target, list) and target:
                    var0 = next((token.val for token in target if isinstance(token, Tok) and token.kind == "var"), None)
                    if var0:
                        field_name = sanitize_ident(var0)
                        if field_name in self.env_field_names:
                            muts.add(field_name)
            elif k == "replace_at":
                v = stmt.data.get("target")
                if isinstance(v, str):
                    field_name = sanitize_ident(v)
                    if field_name in self.env_field_names:
                        muts.add(field_name)
            elif k == "call_stmt":
                var_names = [token.val for token in stmt.data.get("toks", []) if isinstance(token, Tok) and token.kind == "var"]
                if var_names:
                    field_name = sanitize_ident(var_names[0])
                    if field_name in self.env_field_names:
                        muts.add(field_name)
            elif k == "foreach":
                muts |= self._step_mutated_env_fields(stmt.data["body"])
            elif k == "if":
                muts |= self._step_mutated_env_fields(stmt.data["then"])
                muts |= self._step_mutated_env_fields(stmt.data["else"])
        return muts

    def _advance_ssa_env(
        self,
        env: dict[str, str],
        new_env_expr: str,
        mutated_field: str | None,
        *,
        const_str_lit: bool = False,
    ) -> dict[str, str]:
        """Advance SSA `env` pointer to `new_e`, invalidating facts on `mutated_field` while preserving unmodified fields."""
        old_expr = env.get("_cur_env", "env")
        next_env = dict(env)
        next_env["_cur_env"] = new_env_expr
        for field_name in self.env_field_names:
            next_env[field_name] = f"{new_env_expr}.{field_name}"
            for orig_k, orig_v in env.items():
                if not orig_k.startswith("_") and orig_v == f"{old_expr}.{field_name}":
                    next_env[orig_k] = f"{new_env_expr}.{field_name}"
        # With lexical shadowing (`new_e == old_e == "env"`), pop invalidated proofs on `mutated_field` (or all fields if `None`),
        # while propagating unmodified field-level proofs (`{ env with g := ... }.f = env.f` definitionally).
        prefixes = ("_refined_hyp_", "_refined_ty_", "_sum_variant_", "_sum_pred_hyp_", "_sum_pred_fn_")
        saved_const_type: str | None = None
        for hyp_key, hyp_val in list(env.items()):
            for prefix in prefixes:
                if hyp_key.startswith(f"{prefix}{old_expr}."):
                    tail = hyp_key[len(f"{prefix}{old_expr}.") :]
                    head_fld = tail.split(".", 1)[0]
                    if mutated_field is None or head_fld == mutated_field:
                        if const_str_lit and prefix == "_refined_ty_" and "." not in tail and head_fld == mutated_field:
                            saved_const_type = hyp_val
                        next_env.pop(hyp_key, None)
                    elif new_env_expr != old_expr:
                        next_env[f"{prefix}{new_env_expr}.{tail}"] = hyp_val
        if saved_const_type is not None and mutated_field is not None:
            next_env[f"_refined_ty_{new_env_expr}.{mutated_field}"] = saved_const_type
            next_env[f"_refined_hyp_{new_env_expr}.{mutated_field}"] = "rfl"
        return next_env

    def _step_return_env_stmt(
        self,
        env: dict[str, str],
        clauses: list[tuple[str, str, str, Any]] | None,
        *,
        is_then_branch: bool = False,
        dite_hyp: str | None = None,
    ) -> str:
        cur_env_expr = env.get("_cur_env", "env")
        if not clauses:
            return f"pure {cur_env_expr}"
        proofs: list[str] = []
        for _, ckind, case_field, cmeta in clauses:
            if ckind == "eq":
                proofs.append("rfl")
            elif ckind == "refined":
                proofs.append(env.get(f"_refined_hyp_{cur_env_expr}.{case_field}", "(by simp_all +zetaDelta)"))
            elif ckind == "guard_set":
                if is_then_branch:
                    proofs.append("Or.inl rfl")
                elif dite_hyp:
                    proofs.append(f"Or.inr {dite_hyp}")
                else:
                    proofs.append("(by simp_all +zetaDelta)")
            elif ckind == "sum_pred":
                hyp = env.get(f"_sum_pred_hyp_{cur_env_expr}.{case_field}")
                if hyp:
                    proofs.append(hyp)
                else:
                    pred_fn_str = cmeta[0] if isinstance(cmeta, tuple) and cmeta else ""
                    if pred_fn_str:
                        proofs.append(
                            f"(by first | (simp_all +zetaDelta; done) "
                            f"| (simp_all +zetaDelta [{pred_fn_str}]; done) "
                            f"| (dsimp only [{cur_env_expr}, {pred_fn_str}]; (try clear {cur_env_expr}); "
                            f"split <;> (first | (simp_all; done) | (exfalso; simp_all; done) | (exfalso; simp_all [{pred_fn_str}]; done) | (simp_all [{pred_fn_str}]; done) | (simp_all +zetaDelta [{pred_fn_str}]; done))))"
                        )
                    else:
                        proofs.append("(by simp_all +zetaDelta)")
            else:
                proofs.append("(by simp_all +zetaDelta)")
        if len(proofs) == 1:
            return f"pure ⟨{cur_env_expr}, {proofs[0]}⟩"
        return f"pure ⟨{cur_env_expr}, ⟨{', '.join(proofs)}⟩⟩"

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
        cur_env_expr = env.get("_cur_env", "env")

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

        stmt = stmts[0]
        rest = stmts[1:]
        k = stmt.kind
        line = stmt.line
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
            assert_lines, updated_env = self._emit_mid_assert(stmt, env)
            return assert_lines + finish_tail(updated_env, env_dirty)

        if k == "record_error":
            lines = [f"Bikeshed2Lean.MonadParse.recordError .{stmt.data['ctor']}"]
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
            target_tokens: list[Tok] = stmt.data["target"]
            delta = self.expr.compile_expr(stmt.data["expr"], env, line)
            op = "+" if k == "inc" else "-"
            updated_env = env
            cur_dirty = env_dirty
            if len(target_tokens) >= 2 and target_tokens[0].kind == "var" and target_tokens[1].kind == "text" and target_tokens[1].val.lstrip().startswith("'s"):
                obj_var = sanitize_ident(target_tokens[0].val)
                struct_field_name, _ = self._resolve_struct_field(target_tokens[1:], line)
                if ssa:
                    new_env_expr = "env"
                    lines = [
                        f"let {new_env_expr} := {{ {cur_env_expr} with {obj_var} := {{ {cur_env_expr}.{obj_var} with {struct_field_name} := {cur_env_expr}.{obj_var}.{struct_field_name} {op} {delta} }} }}",
                        f"Bikeshed2Lean.setEnv {new_env_expr}",
                    ]
                    updated_env = self._advance_ssa_env(env, new_env_expr, obj_var)
                else:
                    lines = [
                        f"Bikeshed2Lean.modifyEnv fun env => {{ env with {obj_var} := {{ env.{obj_var} with {struct_field_name} := env.{obj_var}.{struct_field_name} {op} {delta} }} }}"
                    ]
                    cur_dirty = True
            else:
                v = next((token.val for token in target_tokens if token.kind == "var"), "")
                if v == "pointer":
                    cur_dirty = ensure_fresh_env(delta)
                    fn_p = "increasePointer" if k == "inc" else "decreasePointer"
                    lines = list(prefix) + [f"Bikeshed2Lean.{fn_p} ({delta})"]
                else:
                    env_field_name = sanitize_ident(v)
                    if ssa:
                        new_env_expr = "env"
                        lines = [
                            f"let {new_env_expr} := {{ {cur_env_expr} with {env_field_name} := {cur_env_expr}.{env_field_name} {op} {delta} }}",
                            f"Bikeshed2Lean.setEnv {new_env_expr}",
                        ]
                        updated_env = self._advance_ssa_env(env, new_env_expr, env_field_name)
                    else:
                        lines = [f"Bikeshed2Lean.modifyEnv fun env => {{ env with {env_field_name} := env.{env_field_name} {op} {delta} }}"]
                        cur_dirty = True
            lines.extend(finish_tail(updated_env, cur_dirty))
            return lines

        if k == "set":
            target_tokens = stmt.data["target"]
            expr_tokens = stmt.data["expr"]
            rhs_expr = self.expr.compile_expr(expr_tokens, env, line)
            state_var = env.get("_state_var", "state")
            updated_env = env
            cur_dirty = env_dirty
            if len(target_tokens) == 1 and target_tokens[0].kind == "var" and target_tokens[0].val == state_var:
                cur_dirty = ensure_fresh_env(rhs_expr)
                lines = list(prefix) + [f"Bikeshed2Lean.setState {rhs_expr}"]
            elif len(target_tokens) >= 2 and target_tokens[0].kind == "var" and target_tokens[1].kind == "text" and target_tokens[1].val.lstrip().startswith("'s"):
                obj_var = sanitize_ident(target_tokens[0].val)
                struct_field_name, struct_field_type = self._resolve_struct_field(target_tokens[1:], line)
                coerced_rhs = _coerce_rhs_to_type(rhs_expr, expr_tokens, struct_field_type, env, self.expr, line)
                if ssa:
                    new_env_expr = "env"
                    lines = [
                        f"let {new_env_expr} := {{ {cur_env_expr} with {obj_var} := {{ {cur_env_expr}.{obj_var} with {struct_field_name} := {coerced_rhs} }} }}",
                        f"Bikeshed2Lean.setEnv {new_env_expr}",
                    ]
                    updated_env = self._advance_ssa_env(env, new_env_expr, obj_var)
                    # Propagate sum-variant knowledge if setting a sum field or non-sum field of `obj_var`
                    sum_symbol = self.registry.find_sum_type(struct_field_type)
                    if sum_symbol is not None and sum_symbol.ctors:
                        for ctor in sum_symbol.ctors:
                            if f".{ctor.ctor}" in coerced_rhs:
                                updated_env[f"_sum_variant_{new_env_expr}.{obj_var}.{struct_field_name}"] = ctor.ctor
                                break
                    else:
                        # Non-sum sub-field modified: preserve sum-variant & sum-pred facts on sibling subfields!
                        for hyp_key, hyp_val in list(env.items()):
                            if hyp_key.startswith(f"_sum_variant_{cur_env_expr}.{obj_var}.") and not hyp_key.endswith(f".{struct_field_name}"):
                                tail = hyp_key[len(f"_sum_variant_{cur_env_expr}.") :]
                                updated_env[f"_sum_variant_{new_env_expr}.{tail}"] = hyp_val
                else:
                    lines = [
                        f"Bikeshed2Lean.modifyEnv fun env => {{ env with {obj_var} := {{ env.{obj_var} with {struct_field_name} := {coerced_rhs} }} }}"
                    ]
                    cur_dirty = True
            else:
                v = next((token.val for token in target_tokens if token.kind == "var"), None)
                if v is None:
                    raise CompileError(f"Expected `<var>` in StepM Set: {tokens_to_str(target_tokens)}", source=self.source, line=line)
                env_field_name = sanitize_ident(v)
                if env_field_name in self.env_field_names or v in self.env_field_names:
                    field_type = self.env_field_types.get(env_field_name) or env.get(f"_ty_{v}", "")
                    coerced_rhs = _coerce_rhs_to_type(rhs_expr, expr_tokens, field_type, env, self.expr, line)
                    if ssa:
                        new_env_expr = "env"
                        lines = [
                            f"let {new_env_expr} := {{ {cur_env_expr} with {env_field_name} := {coerced_rhs} }}",
                            f"Bikeshed2Lean.setEnv {new_env_expr}",
                        ]
                        is_const_lit = coerced_rhs.startswith('"') and coerced_rhs.endswith('"')
                        updated_env = self._advance_ssa_env(env, new_env_expr, env_field_name, const_str_lit=is_const_lit)
                        if f"_refined_hyp_{coerced_rhs}" in env:
                            updated_env[f"_refined_hyp_{new_env_expr}.{env_field_name}"] = env[f"_refined_hyp_{coerced_rhs}"]
                            updated_env[f"_refined_ty_{new_env_expr}.{env_field_name}"] = env.get(f"_refined_ty_{coerced_rhs}", "")
                    else:
                        lines = [f"Bikeshed2Lean.modifyEnv fun env => {{ env with {env_field_name} := {coerced_rhs} }}"]
                        cur_dirty = True
                else:
                    lt = env.get(f"_ty_{v}", "")
                    coerced_rhs = f"({rhs_expr} : {lt})" if lt and rhs_expr == '""' and lt != "String" else _coerce_rhs_to_type(rhs_expr, expr_tokens, lt, env, self.expr, line)
                    cur_dirty = ensure_fresh_env(coerced_rhs)
                    next_var = env_field_name
                    updated_env = dict(env)
                    updated_env[v] = next_var
                    lines = list(prefix) + ([f"let {next_var} := {coerced_rhs}"] if ssa else [f"let {next_var} ← pure ({coerced_rhs})"])
            lines.extend(finish_tail(updated_env, cur_dirty))
            return lines

        if k == "let":
            vars_: list[str] = stmt.data["vars"]
            expr_tokens = stmt.data["expr"]
            parse_symbol = self._find_call_with_effect(expr_tokens, "parse", line)
            if parse_symbol is not None and len(vars_) == 1:
                parse_call = self.expr.compile_expr(expr_tokens, env, line)
                cur_dirty = ensure_fresh_env(parse_call)
                lines = list(prefix)
                parse_result_var = "parseResult"
                lean_var = sanitize_ident(vars_[0])
                lines.append(f"let {parse_result_var} ← pure ({parse_call})")
                lines.append(f"Bikeshed2Lean.recordErrors {parse_result_var}.errors")
                updated_env = dict(env)
                updated_env[vars_[0]] = lean_var
                if parse_symbol.return_type:
                    updated_env[f"_ty_{vars_[0]}"] = parse_symbol.return_type
                    updated_env[f"_ty_{lean_var}"] = parse_symbol.return_type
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
                lines.append(f"match {parse_result_var}.value with")
                lines.append("| none => Bikeshed2Lean.MonadParse.fail")
                lines.append(f"| some {lean_var} => do")
                sub = self._compile_step_seq(
                    next_rest,
                    updated_env,
                    env_dirty=cur_dirty,
                    end_return_env=end_return_env,
                    end_env_clauses=end_env_clauses,
                    branch_is_then=branch_is_then,
                    branch_dite_hyp=branch_dite_hyp,
                )
                lines.extend("  " + lean_line for lean_line in sub)
                return lines

            rhs_expr = self.expr.compile_expr(expr_tokens, env, line)
            cur_dirty = ensure_fresh_env(rhs_expr)
            lines = list(prefix)
            updated_env = dict(env)
            for v in vars_:
                lean_var = sanitize_ident(v)
                v_type = self._infer_expr_type(expr_tokens, env, stmt.data.get("var_types", {}).get(v)) or self.expr._infer_tokens_type(expr_tokens, env, line)
                if ssa:
                    # Plain `let` preserves definitional equality for downstream `Assert:` proof synthesis
                    lines.append(f"let {lean_var} := {rhs_expr}")
                else:
                    lines.append(f"let {lean_var} ← pure ({rhs_expr})")
                updated_env[v] = lean_var
                if v_type:
                    updated_env[f"_ty_{v}"] = v_type
                    updated_env[f"_ty_{lean_var}"] = v_type
            lines.extend(finish_tail(updated_env, cur_dirty))
            return lines

        if k in ("append", "prepend"):
            expr_tokens = stmt.data["expr"]
            target_tokens = stmt.data["target"]
            append_symbol: Symbol | None = stmt.data.get("sym")
            val_expr = self.expr.compile_expr(expr_tokens, env, line)
            val_type = self.expr._infer_tokens_type(expr_tokens, env, line) or self._infer_expr_type(expr_tokens, env, None)
            if val_type == "Option Char":
                val_expr = f"({val_expr}.getD '\\x00')"
                val_type = "Char"
            is_prepend = k == "prepend"
            lines = []
            updated_env = env
            cur_dirty = env_dirty
            if len(target_tokens) >= 2 and target_tokens[0].kind == "var" and target_tokens[1].kind == "text" and target_tokens[1].val.lstrip().startswith("'s"):
                obj_var = sanitize_ident(target_tokens[0].val)
                struct_field_name, struct_field_type = self._resolve_struct_field(target_tokens[1:], line)
                env_ref = cur_env_expr if ssa else "env"
                cur_field = f"{env_ref}.{obj_var}.{struct_field_name}"
                sum_symbol = self.registry.find_sum_type(struct_field_type)
                field_ref = self.registry.find_refined_type(struct_field_type)
                if struct_field_type == "Option String":
                    updated_expr = f"Bikeshed2Lean.appendOptionChar {cur_field} ({val_expr})" if val_type == "Char" else f"Bikeshed2Lean.appendOptionStr {cur_field} ({val_expr})"
                elif struct_field_type.startswith("Option "):
                    inner_type = struct_field_type[len("Option ") :].strip()
                    inner_ref = self.registry.find_refined_type(inner_type)
                    if inner_ref is not None and (inner_ref.refined_base or "String") == "String":
                        if val_type == "Char" and val_expr.startswith("'"):
                            coerced_val = f"⟨String.singleton {val_expr}, rfl⟩"
                        else:
                            coerced_val = _coerce_rhs_to_type(val_expr, expr_tokens, inner_type, env, self.expr, line)
                        updated_expr = f"Bikeshed2Lean.appendOption {cur_field} ({coerced_val})"
                    else:
                        updated_expr = f"Bikeshed2Lean.appendOption {cur_field} ({val_expr})"
                elif sum_symbol is not None and sum_symbol.ctors and len(sum_symbol.ctors) == 2:
                    list_ctor = next((ctor for ctor in sum_symbol.ctors if ctor.is_list), None)
                    other_ctor = next((ctor for ctor in sum_symbol.ctors if not ctor.is_list), None)
                    assert list_ctor is not None and other_ctor is not None
                    active_var = env.get(f"_sum_variant_{cur_field}", "")
                    if not active_var:
                        active_var = other_ctor.ctor if val_type == "Char" else list_ctor.ctor
                    h_s = "caseProof"
                    impossible_proof = self.expr.impossible_sum_branch_proof(sum_symbol, cur_field, env)
                    if active_var == list_ctor.ctor:
                        list_pay = list_ctor.payload_type or ""
                        elem_type = list_pay[5:].strip() if list_pay.startswith("List ") else ""
                        coerced_val = _coerce_rhs_to_type(val_expr, expr_tokens, elem_type, env, self.expr, line) if elem_type else val_expr
                        list_fn = self._resolve_list_append_fn(append_symbol, list_pay, env)
                        if list_fn is not None:
                            list_update = f"({list_fn} items ({coerced_val}))"
                        else:
                            list_update = f"({coerced_val} :: items)" if is_prepend else f"(items ++ [{coerced_val}])"
                        other_pat = f".{other_ctor.ctor} _" if other_ctor.payload_type else f".{other_ctor.ctor}"
                        updated_expr = f"(match {h_s} : {cur_field} with | .{list_ctor.ctor} items => .{list_ctor.ctor} {list_update} | {other_pat} => {impossible_proof})"
                    else:
                        payload_type = other_ctor.payload_type or "String"
                        payload_refined = self.registry.find_refined_type(payload_type)
                        if payload_refined is not None and (payload_refined.refined_base or "String") == "String":
                            struct_update = self._compile_refined_append("strVal", val_expr, expr_tokens, payload_refined, env, line, is_prepend=is_prepend)
                        elif val_type == "Char":
                            struct_update = f"(String.singleton ({val_expr}) ++ strVal)" if is_prepend else f"(strVal.push ({val_expr}))"
                        else:
                            struct_update = f"(({val_expr}) ++ strVal)" if is_prepend else f"(strVal ++ ({val_expr}))"
                        updated_expr = f"(match {h_s} : {cur_field} with | .{other_ctor.ctor} strVal => .{other_ctor.ctor} ({struct_update}) | .{list_ctor.ctor} _ => {impossible_proof})"
                elif field_ref is not None and (field_ref.refined_base or "String") == "String":
                    updated_expr = self._compile_refined_append(cur_field, val_expr, expr_tokens, field_ref, env, line, is_prepend=is_prepend)
                elif struct_field_type == "String":
                    if val_type == "Char":
                        updated_expr = f"(String.singleton ({val_expr}) ++ {cur_field})" if is_prepend else f"({cur_field}.push ({val_expr}))"
                    else:
                        updated_expr = f"(({val_expr}) ++ {cur_field})" if is_prepend else f"({cur_field} ++ ({val_expr}))"
                elif struct_field_type.startswith("List "):
                    elem_type = struct_field_type[5:].strip()
                    coerced_val = _coerce_rhs_to_type(val_expr, expr_tokens, elem_type, env, self.expr, line)
                    list_fn = self._resolve_list_append_fn(append_symbol, struct_field_type, env)
                    if list_fn is not None:
                        updated_expr = f"({list_fn} {cur_field} ({coerced_val}))"
                    else:
                        updated_expr = f"(({coerced_val}) :: {cur_field})" if is_prepend else f"({cur_field} ++ [{coerced_val}])"
                else:
                    updated_expr = f"({cur_field} ++ ({val_expr}))"
                if ssa:
                    new_env_expr = "env"
                    lines.append(f"let {new_env_expr} := {{ {cur_env_expr} with {obj_var} := {{ {cur_env_expr}.{obj_var} with {struct_field_name} := {updated_expr} }} }}")
                    lines.append(f"Bikeshed2Lean.setEnv {new_env_expr}")
                    updated_env = self._advance_ssa_env(env, new_env_expr, obj_var)
                    if sum_symbol is not None and f"_sum_variant_{cur_field}" in env:
                        updated_env[f"_sum_variant_{new_env_expr}.{obj_var}.{struct_field_name}"] = env[f"_sum_variant_{cur_field}"]
                else:
                    lines.append(f"Bikeshed2Lean.modifyEnv fun env => {{ env with {obj_var} := {{ env.{obj_var} with {struct_field_name} := {updated_expr} }} }}")
                    cur_dirty = True
            else:
                target_var = next((token.val for token in target_tokens if token.kind == "var"), None)
                if target_var is None:
                    raise CompileError(f"Expected target `<var>` in StepM Append/Prepend: {tokens_to_str(target_tokens)}", source=self.source, line=line)
                env_field_name = sanitize_ident(target_var)
                field_type = self.env_field_types.get(env_field_name) or env.get(f"_ty_{target_var}", "")
                env_ref = cur_env_expr if ssa else "env"
                cur_field = f"{env_ref}.{env_field_name}"
                field_refined = self.registry.find_refined_type(field_type)
                if field_refined is not None and (field_refined.refined_base or "String") == "String":
                    updated_expr = self._compile_refined_append(cur_field, val_expr, expr_tokens, field_refined, env, line, is_prepend=is_prepend)
                elif field_type == "String":
                    if val_type == "Char":
                        updated_expr = f"(String.singleton ({val_expr}) ++ {cur_field})" if is_prepend else f"({cur_field}.push ({val_expr}))"
                    else:
                        updated_expr = f"(({val_expr}) ++ {cur_field})" if is_prepend else f"({cur_field} ++ ({val_expr}))"
                else:
                    list_fn = self._resolve_list_append_fn(append_symbol, field_type, env)
                    if list_fn is not None:
                        updated_expr = f"({list_fn} {cur_field} ({val_expr}))"
                    else:
                        updated_expr = f"(({val_expr}) :: {cur_field})" if is_prepend else f"({cur_field} ++ [{val_expr}])"
                if ssa:
                    new_env_expr = "env"
                    lines.append(f"let {new_env_expr} := {{ {cur_env_expr} with {env_field_name} := {updated_expr} }}")
                    lines.append(f"Bikeshed2Lean.setEnv {new_env_expr}")
                    updated_env = self._advance_ssa_env(env, new_env_expr, env_field_name)
                else:
                    lines.append(f"Bikeshed2Lean.modifyEnv fun env => {{ env with {env_field_name} := {updated_expr} }}")
                    cur_dirty = True
            lines.extend(finish_tail(updated_env, cur_dirty))
            return lines

        if k == "replace_at":
            v = stmt.data["target"]
            env_field_name = sanitize_ident(v)
            idx_val = int(stmt.data["index"])
            val_expr = self.expr.compile_expr(stmt.data["val"], env, line)
            field_type = self.env_field_types.get(env_field_name) or env.get(f"_ty_{v}", "")
            env_ref = cur_env_expr if ssa else "env"
            updated_expr = f"String.ofList (Bikeshed2Lean.replaceAt {env_ref}.{env_field_name}.toList {idx_val} {val_expr})" if field_type == "String" else f"Bikeshed2Lean.replaceAt {env_ref}.{env_field_name} {idx_val} {val_expr}"
            updated_env = env
            cur_dirty = env_dirty
            if ssa:
                new_env_expr = "env"
                lines = [
                    f"let {new_env_expr} := {{ {cur_env_expr} with {env_field_name} := {updated_expr} }}",
                    f"Bikeshed2Lean.setEnv {new_env_expr}",
                ]
                updated_env = self._advance_ssa_env(env, new_env_expr, env_field_name)
                old_h = env.get(f"_refined_hyp_{cur_env_expr}.{env_field_name}")
                return_type = env.get(f"_refined_ty_{cur_env_expr}.{env_field_name}", "")
                ref_symbol = self.registry.find_refined_type(return_type) if return_type else None
                if old_h and ref_symbol is not None and field_type == "String":
                    outer_simps, _ = _refinement_simp_items(self.registry, [self.registry.ref_for_lean(ref_symbol)])
                    h_new = f"{env_field_name}Valid"
                    pred_fn = self.registry.ref_for_lean(ref_symbol)
                    lines.extend(
                        [
                            f"have {h_new} : {pred_fn} {new_env_expr}.{env_field_name} = true := by",
                            f"  have prevValid := {old_h}",
                            f"  dsimp only [{new_env_expr}]",
                            f"  simp only [{', '.join(outer_simps)}, String.toList_ofList, List.all_eq_true] at prevValid ⊢",
                            "  intro char charMem",
                            "  rcases Bikeshed2Lean.mem_replaceAt _ _ _ charMem with inOrig | rfl",
                            "  · exact prevValid char inOrig",
                            "  · decide",
                        ]
                    )
                    updated_env[f"_refined_hyp_{new_env_expr}.{env_field_name}"] = h_new
                    updated_env[f"_refined_ty_{new_env_expr}.{env_field_name}"] = return_type
            else:
                lines = [f"Bikeshed2Lean.modifyEnv fun env => {{ env with {env_field_name} := {updated_expr} }}"]
                cur_dirty = True
            lines.extend(finish_tail(updated_env, cur_dirty))
            return lines

        if k == "call_stmt":
            symbol: Symbol = stmt.data["sym"]
            tokens = stmt.data["toks"]
            if symbol.effect == "mut-self":
                var_names = [token.val for token in tokens if token.kind == "var"]
                if var_names:
                    env_field_name = sanitize_ident(var_names[0])
                    struct_field_type = self.env_field_types.get(env_field_name, "")
                    context_names_c = {context_param.name for context_param in symbol.context_params}
                    value_params = [
                        param
                        for param in symbol.params
                        if not param.implicit and not param.instance and not is_proof_param(param) and param.name not in context_names_c
                    ]
                    proof_params = [param for param in symbol.params if not param.implicit and not param.instance and is_proof_param(param)]
                    direct_mut_args: list[str] | None = None
                    pre_proof_lines: list[str] = []
                    if (
                        ssa
                        and len(value_params) == 1
                        and struct_field_type
                        and struct_field_type.split(".")[-1] == value_params[0].type.split(".")[-1]
                    ):
                        # Pass the struct receiver `{cur_e}.{fld}` directly (prose like `Shorten u's path` still targets `u`).
                        # Bind proof arguments BEFORE `let {new_e}` so `preserves_lemma` reuses them without duplicating proofs.
                        recv = f"{cur_env_expr}.{env_field_name}"
                        direct_mut_args = [env[context_param.name] for context_param in symbol.context_params if context_param.name in env]
                        direct_mut_args.append(recv)
                        for idx_pp, proof_param in enumerate(proof_params):
                            prf_expr = self.expr.synthesize_call_proof_arg(
                                proof_param.type,
                                {value_params[0].name: recv},
                                {value_params[0].name: struct_field_type},
                                env,
                            )
                            pp_goal = re.sub(rf"\b{re.escape(value_params[0].name)}\b", recv, proof_param.type)
                            h_arg = "argProof" if len(proof_params) == 1 else f"argProof{idx_pp + 1}"
                            pre_proof_lines.append(f"have {h_arg} : {pp_goal} := {prf_expr}")
                            direct_mut_args.append(h_arg)
                        call_expr = f"({self.expr._function_name_for(symbol)} {' '.join(direct_mut_args)})"
                    else:
                        call_expr = self.expr.compile_expr(tokens, env, line)
                    updated_env = env
                    cur_dirty = env_dirty
                    if ssa:
                        new_env_expr = "env"
                        pres = (symbol.unit_meta or {}).get("preserves_lemma")
                        h_pres: str | None = None
                        pres_stmt: str | None = None
                        pres_anon: str | None = None
                        updated_env = self._advance_ssa_env(env, new_env_expr, env_field_name)
                        if pres:
                            lem_name, pred_fn, want_val = pres
                            h_pres = f"{env_field_name}Preserved"
                            if direct_mut_args is not None:
                                prf_rhs = f"{lem_name} {' '.join(direct_mut_args)}"
                            else:
                                prf_rhs = f"{lem_name} {cur_env_expr}.{env_field_name} (by first | (simp_all +zetaDelta; done) | (simp_all +zetaDelta [{pred_fn}]; done))"
                            pres_stmt = f"have {h_pres} : {pred_fn} {call_expr} = {want_val} := {prf_rhs}"
                            pres_anon = f"have : {pred_fn} {call_expr} = {want_val} := {prf_rhs}"
                            updated_env[f"_sum_pred_hyp_{new_env_expr}.{env_field_name}"] = h_pres
                            updated_env[f"_sum_pred_fn_{new_env_expr}.{env_field_name}"] = f"{pred_fn}={want_val}"
                        for hyp_key, hyp_val in list(env.items()):
                            if hyp_key.startswith(f"_sum_variant_{cur_env_expr}.{env_field_name}."):
                                tail = hyp_key[len(f"_sum_variant_{cur_env_expr}.") :]
                                updated_env[f"_sum_variant_{new_env_expr}.{tail}"] = hyp_val
                        tail_lines = finish_tail(updated_env, cur_dirty)
                        tail_text = "\n".join(tail_lines)
                        lines = list(pre_proof_lines)
                        # Emit preservation proof BEFORE shadowing `env`, only if the tail uses it (explicitly or via a tactic).
                        if pres_stmt is not None and h_pres is not None:
                            if re.search(rf"\b{re.escape(h_pres)}\b", tail_text):
                                lines.append(pres_stmt)
                            elif pres_anon is not None and re.search(r"\b(?:by|simp_all|omega|decide|False\.elim)\b", tail_text):
                                lines.append(pres_anon)
                        lines.append(f"let {new_env_expr} := {{ {cur_env_expr} with {env_field_name} := {call_expr} }}")
                        lines.append(f"Bikeshed2Lean.setEnv {new_env_expr}")
                        lines.extend(tail_lines)
                        return lines
                    else:
                        fn = self.expr._function_name_for(symbol)
                        lines = [f"Bikeshed2Lean.modifyEnv fun env => {{ env with {env_field_name} := {fn} env.{env_field_name} }}"]
                        cur_dirty = True
                    lines.extend(finish_tail(updated_env, cur_dirty))
                    return lines
            raise CompileError(f"Unsupported StepM call_stmt for '{symbol.local_name}': {tokens_to_str(tokens)}", source=self.source, line=line)

        if k == "foreach":
            loop_var: str = stmt.data["var"]
            seq_tokens: list[Tok] = stmt.data["seq"]
            body: list[Stmt] = stmt.data["body"]
            seq_expr = self.expr.compile_expr(seq_tokens, env, line)
            cur_dirty = ensure_fresh_env(seq_expr)
            seq_type = self.expr._infer_tokens_type(seq_tokens, env, line)
            if seq_type == "String":
                seq_expr = f"{seq_expr}.toList"
            lean_var = sanitize_ident(loop_var)
            body_env = dict(env)
            body_env[loop_var] = lean_var
            for field_name in self.env_field_names:
                body_env[field_name] = f"env.{field_name}"
            if seq_type == "String":
                body_env[f"_ty_{loop_var}"] = "Char"
                body_env[f"_ty_{lean_var}"] = "Char"
            prev_fe = self._in_step_foreach
            self._in_step_foreach = True
            try:
                body_lines = self._compile_step_seq(body, body_env, env_dirty=True)
            finally:
                self._in_step_foreach = prev_fe
            lines = list(prefix) + [f"Bikeshed2Lean.forEachStepM ({seq_expr}) (fun {lean_var} => do"]
            lines.extend("  " + lean_line for lean_line in body_lines)
            lines.append(")")
            updated_env = env
            if ssa and (rest or end_return_env):
                new_env_expr = "env"
                lines.append(f"let {new_env_expr} ← Bikeshed2Lean.getEnv")
                updated_env = self._advance_ssa_env(env, new_env_expr, None)
            lines.extend(finish_tail(updated_env, True))
            return lines

        if k == "if":
            cond_expr = self.expr.compile_cond(stmt.data["cond"], env, line)
            cur_dirty = ensure_fresh_env(cond_expr)
            then_body: list[Stmt] = stmt.data["then"]
            else_body: list[Stmt] = stmt.data["else"]
            lines = list(prefix)

            dite_refined, dite_info = _extract_dite_refinements(stmt.data["cond"], env, self.expr, self.registry, line)

            # Check for local-var-only mutation inside `if` (e.g. `If x is "abc", set x to ""`)
            local_muts = sorted(
                v
                for v in _split_top_vars(then_body + else_body, self.registry)
                if v in env and sanitize_ident(v) not in self.env_field_names and v not in self.env_field_names and v != env.get("_state_var", "state") and v != "pointer"
            )
            if (
                local_muts
                and len(local_muts) == 1
                and len(then_body) == 1
                and then_body[0].kind == "set"
                and not else_body
            ):
                orig_local_var = local_muts[0]
                lt = env.get(f"_ty_{orig_local_var}", "")
                rhs_expr = self.expr.compile_expr(then_body[0].data["expr"], env, then_body[0].line)
                coerced_rhs = f"({rhs_expr} : {lt})" if lt and rhs_expr == '""' and lt != "String" else _coerce_rhs_to_type(rhs_expr, then_body[0].data["expr"], lt, env, self.expr, then_body[0].line)
                next_var = sanitize_ident(orig_local_var)
                updated_env = dict(env)
                updated_env[orig_local_var] = next_var
                lines.append(f"let {next_var} ← if {cond_expr} then pure ({coerced_rhs}) else pure {env[orig_local_var]}")
                lines.extend(finish_tail(updated_env, cur_dirty))
                return lines

            # Inside `forEachStepM`, if `then` ends with `continue` and `else` is empty, place `rest` in `else`!
            if self._in_step_foreach and rest and not else_body and self._always_exits(then_body):
                then_lines = self._compile_step_seq(then_body, dict(env), env_dirty=cur_dirty)
                else_lines = self._compile_step_seq(rest, dict(env), env_dirty=cur_dirty)
                lines.append(f"if {cond_expr} then do")
                lines.extend("  " + lean_line for lean_line in then_lines)
                lines.append("else do")
                lines.extend("  " + lean_line for lean_line in else_lines)
                return lines

            # Sequential `if` in SSA `StepM` (`rest` or `end_return_env` active)
            if ssa and rest:
                muts = self._step_mutated_env_fields(then_body + else_body)
                if muts:
                    branch_hyp = self._pick_branch_cond_name(env, extra_used=branch_dite_hyp)
                    then_env = dict(env)
                    else_env = dict(env)
                    if dite_info:
                        self._apply_dite_branches(dite_info, branch_hyp, then_env, else_env)
                    clauses: list[tuple[str, str, str, Any]] = []
                    for field_name in sorted(self.env_field_names):
                        if field_name not in muts and (field_name == self.primary_env_field or f"_refined_hyp_{cur_env_expr}.{field_name}" in env):
                            clauses.append((f"nextEnv.{field_name} = {cur_env_expr}.{field_name}", "eq", field_name, None))
                        elif field_name in muts and f"_refined_hyp_{cur_env_expr}.{field_name}" in env:
                            return_type = env.get(f"_refined_ty_{cur_env_expr}.{field_name}", "")
                            ref_symbol = self.registry.find_refined_type(return_type) if return_type else None
                            if ref_symbol is not None:
                                clauses.append((f"{self.registry.ref_for_lean(ref_symbol)} nextEnv.{field_name} = true", "refined", field_name, return_type))
                        elif field_name in muts and field_name == self.primary_env_field and f"_sum_pred_fn_{cur_env_expr}.{field_name}" in env:
                            pfn_eq = env[f"_sum_pred_fn_{cur_env_expr}.{field_name}"]
                            pred_fn_str, wv_s = pfn_eq.split("=", 1)
                            clauses.append((f"{pred_fn_str} nextEnv.{field_name} = {wv_s}", "sum_pred", field_name, (pred_fn_str, wv_s)))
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
                                if not re.search(rf"\b{re.escape(cur_env_expr)}\b", val0):
                                    cond_e_sub = re.sub(rf"\b{re.escape(cur_env_expr)}\b", "nextEnv", cond_expr)
                                    clauses.append((f"(nextEnv.{fld0} = {val0} ∨ ¬(({cond_e_sub}) = true))", "guard_set", fld0, (val0, cond_e_sub)))

                    new_env_expr = "env"
                    updated_env = self._advance_ssa_env(env, new_env_expr, None)
                    # Clear stale facts on mutated fields before installing joined facts
                    for field_name in muts:
                        for prefix_lines in ("_refined_hyp_", "_refined_ty_", "_sum_pred_hyp_", "_sum_pred_fn_"):
                            updated_env.pop(f"{prefix_lines}{new_env_expr}.{field_name}", None)
                    join_have_lines: list[str] = []
                    join_hyp = "joinProof" if clauses else ""
                    if clauses:
                        join_props_acc: list[str] = [updated_env.get("_active_join_props", "")] if updated_env.get("_active_join_props") else []
                        for index_clause, (cprop, ckind, case_field, cmeta) in enumerate(clauses):
                            if len(clauses) == 1:
                                projection = join_hyp
                            elif index_clause == len(clauses) - 1:
                                projection = join_hyp + (".2" * index_clause)
                            else:
                                projection = join_hyp + (".2" * index_clause) + ".1"
                            inst_prop = re.sub(r"\bnextEnv\b", new_env_expr, cprop)
                            join_props_acc.append(inst_prop)
                            # Omit explicit type annotations on unpacked join proofs so Lean infers `new_env.f = old_env.f` under shadowing.
                            if ckind == "refined":
                                case_hyp = f"{case_field}Valid"
                                join_have_lines.append(f"have {case_hyp} := {projection}")
                                updated_env[f"_refined_hyp_{new_env_expr}.{case_field}"] = case_hyp
                                updated_env[f"_refined_ty_{new_env_expr}.{case_field}"] = str(cmeta)
                            elif ckind == "sum_pred":
                                case_hyp = f"{case_field}PredValid"
                                join_have_lines.append(f"have {case_hyp} := {projection}")
                                updated_env[f"_sum_pred_hyp_{new_env_expr}.{case_field}"] = case_hyp
                                updated_env[f"_sum_pred_fn_{new_env_expr}.{case_field}"] = f"{cmeta[0]}={cmeta[1]}"
                            else:
                                join_have_lines.append(f"have := {projection}")
                        updated_env["_active_join_props"] = " ; ".join(join_props_acc)
                    tail_lines = finish_tail(updated_env, False)
                    tail_text = "\n".join(tail_lines)
                    tail_uses_new_expr = bool(re.search(rf"\b{re.escape(new_env_expr)}\b", tail_text))
                    if not tail_uses_new_expr and not end_return_env:
                        # Tail does not reference `env`: emit a plain `Unit`-returning `if` (no unused `env` binding or join subtype).
                        t_lines_u = self._compile_step_seq(then_body, then_env, env_dirty=False)
                        e_lines_u = self._compile_step_seq(else_body, else_env, env_dirty=False)
                        if_hdr_u = f"if {branch_hyp} : ({cond_expr}) then do" if self._branches_need_cond_proof(branch_hyp, t_lines_u + e_lines_u) else f"if ({cond_expr}) then do"
                        lines.append(if_hdr_u)
                        lines.extend("  " + lean_line for lean_line in t_lines_u)
                        lines.append("else do")
                        lines.extend("  " + lean_line for lean_line in e_lines_u)
                        lines.extend(tail_lines)
                        return lines
                    # Prune or anonymize unpacked join proofs unused by `tail_lines` so `linter.unusedVariables` never fires.
                    if join_have_lines:
                        tail_has_tactics = any(token in tail_text for token in ("False.elim", "simp_all", "by ", ":= by"))
                        pruned_join: list[str] = []
                        for jln in join_have_lines:
                            jh_match = re.match(r"^have\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*(.+)$", jln)
                            if jh_match:
                                jname, jrhs = jh_match.group(1), jh_match.group(2)
                                if re.search(rf"\b{re.escape(jname)}\b", tail_text):
                                    pruned_join.append(jln)
                                elif tail_has_tactics:
                                    pruned_join.append(f"have := {jrhs}")
                            elif tail_has_tactics:
                                pruned_join.append(jln)
                        join_have_lines = pruned_join
                        if not join_have_lines:
                            clauses = []
                            join_hyp = ""
                    then_lines = self._compile_step_seq(
                        then_body,
                        then_env,
                        env_dirty=False,
                        end_return_env=True,
                        end_env_clauses=clauses,
                        branch_is_then=True,
                        branch_dite_hyp=branch_hyp,
                    )
                    else_lines = self._compile_step_seq(
                        else_body,
                        else_env,
                        env_dirty=False,
                        end_return_env=True,
                        end_env_clauses=clauses,
                        branch_is_then=False,
                        branch_dite_hyp=branch_hyp,
                    )
                    join_if_header = f"if {branch_hyp} : ({cond_expr}) then do" if self._branches_need_cond_proof(branch_hyp, then_lines + else_lines) else f"if ({cond_expr}) then do"
                    if clauses:
                        prop_str = " ∧ ".join(clause[0] for clause in clauses)
                        env_type_suffix = f" : {self.env_type_name}" if self.env_type_name else ""
                        lines.append(f"let ⟨{new_env_expr}, {join_hyp}⟩ : {{ nextEnv{env_type_suffix} // {prop_str} }} ←")
                        lines.append(f"  {join_if_header}")
                        lines.extend("    " + lean_line for lean_line in then_lines)
                        lines.append("  else do")
                        lines.extend("    " + lean_line for lean_line in else_lines)
                        lines.extend(join_have_lines)
                    else:
                        lines.append(f"let {new_env_expr} ← {join_if_header}")
                        lines.extend("  " + lean_line for lean_line in then_lines)
                        lines.append("else do")
                        lines.extend("  " + lean_line for lean_line in else_lines)
                    lines.extend(tail_lines)
                    return lines

            # Sequential non-mutating `if` (or non-SSA `if` with `rest`)
            then_env = dict(env)
            else_env = dict(env)
            branch_hyp = self._pick_branch_cond_name(env, extra_used=branch_dite_hyp) if (dite_refined or ssa) else ""
            if dite_info:
                self._apply_dite_branches(dite_info, branch_hyp, then_env, else_env)

            if rest and not self._in_step_foreach:
                then_lines = self._compile_step_seq(then_body, then_env, env_dirty=cur_dirty)
                else_lines = self._compile_step_seq(else_body, else_env, env_dirty=cur_dirty)
                if_header = f"if {branch_hyp} : ({cond_expr}) then do" if (branch_hyp and self._branches_need_cond_proof(branch_hyp, then_lines + else_lines)) else (f"if ({cond_expr}) then do" if ssa else f"if {cond_expr} then do")
                lines.append(if_header)
                lines.extend("  " + lean_line for lean_line in then_lines)
                lines.append("else do")
                lines.extend("  " + lean_line for lean_line in else_lines)
                after_dirty = cur_dirty or self._stmts_mutate_env(then_body) or self._stmts_mutate_env(else_body)
                lines.extend(finish_tail(env, after_dirty))
                return lines

            then_lines = self._compile_step_seq(
                then_body,
                then_env,
                env_dirty=cur_dirty,
                end_return_env=end_return_env,
                end_env_clauses=end_env_clauses,
                branch_is_then=branch_is_then,
                branch_dite_hyp=branch_dite_hyp,
            )
            else_lines = self._compile_step_seq(
                else_body,
                else_env,
                env_dirty=cur_dirty,
                end_return_env=end_return_env,
                end_env_clauses=end_env_clauses,
                branch_is_then=branch_is_then,
                branch_dite_hyp=branch_dite_hyp,
            )
            if_header = f"if {branch_hyp} : ({cond_expr}) then do" if (branch_hyp and self._branches_need_cond_proof(branch_hyp, then_lines + else_lines)) else (f"if ({cond_expr}) then do" if ssa else f"if {cond_expr} then do")
            lines.append(if_header)
            lines.extend("  " + lean_line for lean_line in then_lines)
            lines.append("else do")
            lines.extend("  " + lean_line for lean_line in else_lines)
            return lines

        raise CompileError(f"Unsupported StepM statement kind '{k}'", source=self.source, line=line)

    def _resolve_struct_field(self, field_tokens: list[Tok], line: int) -> tuple[str, str]:
        field_ref = next((token for token in field_tokens if token.kind == "ref"), None)
        if field_ref is not None:
            field_symbol = self.registry.resolve_token(field_ref, line, required=False)
            if field_symbol is not None and field_symbol.field_name:
                return field_symbol.field_name, (field_symbol.type or field_symbol.return_type)
        raw_field = " ".join(token.val for token in field_tokens if token.kind in ("text", "ref")).replace("'s", "").strip()
        return sanitize_ident(raw_field), ""


def _compile_driver_pre_stmts(
    pre_stmts: list[Stmt],
    env: dict[str, str],
    expr_compiler: ExprCompiler,
    registry: SymbolRegistry,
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
        sanitized = sanitize_ident(v)
        # Keep `Option` input params unshadowed so `h_init` (`cases <param>`) and invariant bundles still see the `Option`.
        if v in opt_init_params:
            return f"resolved{sanitized[0].upper()}{sanitized[1:]}"
        return sanitized

    for stmt in pre_stmts:
        k = stmt.kind
        line = stmt.line
        if k == "let":
            for v in stmt.data["vars"]:
                if v == "pointer":
                    continue
                rhs_expr = expr_compiler.compile_expr(stmt.data["expr"], cur_env, line)
                lean_var = target_name(v)
                lines.append(f"let {lean_var} := {rhs_expr}")
                cur_env[v] = lean_var
        elif k == "set":
            target = stmt.data["target"]
            v = next((token.val for token in target if token.kind == "var"), None)
            if v:
                rhs_expr = expr_compiler.compile_expr(stmt.data["expr"], cur_env, line)
                lean_var = target_name(v)
                lines.append(f"let {lean_var} := {rhs_expr}")
                cur_env[v] = lean_var
        elif k == "remove_trim":
            v = stmt.data["target"]
            var_expr = cur_env.get(v, sanitize_ident(v))
            pred_symbol = registry.resolve_token(stmt.data["refs"][0], line, required=True)
            assert pred_symbol is not None
            pred_fn = expr_compiler._function_name_for(pred_symbol)
            lean_var = target_name(v)
            lean_type = cur_env.get(f"_ty_{v}", "String")
            rhs = f"String.ofList (Bikeshed2Lean.trimList {pred_fn} {var_expr}.toList)" if lean_type == "String" else f"Bikeshed2Lean.trimList {pred_fn} {var_expr}"
            lines.append(f"let {lean_var} := {rhs}")
            cur_env[v] = lean_var
        elif k == "remove_all":
            v = stmt.data["target"]
            var_expr = cur_env.get(v, sanitize_ident(v))
            pred_symbol = registry.resolve_token(stmt.data["refs"][0], line, required=True)
            assert pred_symbol is not None
            pred_fn = expr_compiler._function_name_for(pred_symbol)
            lean_var = target_name(v)
            lean_type = cur_env.get(f"_ty_{v}", "String")
            rhs = f"String.ofList ({var_expr}.toList.filter (fun char => !({pred_fn} char)))" if lean_type == "String" else f"{var_expr}.filter (fun item => !({pred_fn} item))"
            lines.append(f"let {lean_var} := {rhs}")
            cur_env[v] = lean_var
        elif k == "record_error":
            err_var = cur_env["_pre_errors"]
            next_err_var = "initErrors"
            lines.append(f"let {next_err_var} := {err_var} ++ [.{stmt.data['ctor']}]")
            cur_env["_pre_errors"] = next_err_var
            cur_env["_pre_errors_dirty"] = "1"
        elif k == "if":
            cond_expr = expr_compiler.compile_cond(stmt.data["cond"], cur_env, line)
            then_branch: list[Stmt] = stmt.data["then"]
            else_branch: list[Stmt] = stmt.data["else"]
            # Identify mutated vars (plus `_pre_errors` if errors recorded)
            mutated_vars = sorted(v for v in _split_top_vars(then_branch + else_branch, registry) if v in cur_env)
            records_err = any(
                s.kind == "record_error" or (s.kind == "if" and any(x.kind == "record_error" for x in s.data["then"] + s.data["else"]))
                for s in then_branch + else_branch
            )
            tracked = list(mutated_vars) + (["_pre_errors"] if records_err else [])
            # Handle `If <opt_p> is not given: set <opt_p> to ({} : T); ...`
            opt_unwrap_var = next((v for v in opt_init_params if v in mutated_vars and _cond_mentions_var(stmt.data["cond"], v)), None)
            then_lines, then_env = _compile_driver_pre_stmts(then_branch, cur_env, expr_compiler, registry, state_var=state_var, opt_init_params=opt_init_params)
            else_lines, else_env = _compile_driver_pre_stmts(else_branch, cur_env, expr_compiler, registry, state_var=state_var, opt_init_params=opt_init_params)
            if then_env.get("_pre_errors_dirty") == "1" or else_env.get("_pre_errors_dirty") == "1":
                cur_env["_pre_errors_dirty"] = "1"
            if opt_unwrap_var is not None:
                # In `else` branch, `opt_unwrap_var` IS `some v`, so unwrap via `.getD {}`!
                inner_type = opt_init_params[opt_unwrap_var]
                else_env[opt_unwrap_var] = f"({else_env[opt_unwrap_var]}.getD ({{}} : {inner_type}))"
                cur_env[f"_ty_{opt_unwrap_var}"] = inner_type
            if tracked:
                new_names = [target_name(v) for v in tracked]
                if len(new_names) == 1:
                    lines.append(f"let {new_names[0]} :=")
                    lines.append(f"  if {cond_expr} then")
                    lines.extend("    " + lean_line for lean_line in then_lines)
                    lines.append(f"    {then_env[tracked[0]]}")
                    lines.append("  else")
                    lines.extend("    " + lean_line for lean_line in else_lines)
                    lines.append(f"    {else_env[tracked[0]]}")
                    cur_env[tracked[0]] = new_names[0]
                else:
                    # Bind the tuple to a single `let` and project each field with `.1`/`.2` so every binding stays zeta-reducible for `h_init`.
                    tuple_name = "preResult"
                    then_result = "(" + ", ".join(then_env[v] for v in tracked) + ")"
                    else_result = "(" + ", ".join(else_env[v] for v in tracked) + ")"
                    lines.append(f"let {tuple_name} :=")
                    lines.append(f"  if {cond_expr} then")
                    lines.extend("    " + lean_line for lean_line in then_lines)
                    lines.append(f"    {then_result}")
                    lines.append("  else")
                    lines.extend("    " + lean_line for lean_line in else_lines)
                    lines.append(f"    {else_result}")
                    for field_idx, (v, next_var) in enumerate(zip(tracked, new_names)):
                        projection = (".2" * field_idx) if field_idx == len(tracked) - 1 else ((".2" * field_idx) + ".1")
                        lines.append(f"let {next_var} := {tuple_name}{projection}")
                        cur_env[v] = next_var
    return lines, cur_env


def compile_state_machine_algorithm(
    algo_el: Element,
    symbol: Symbol,
    params: list[ParamSpec],
    stmts: list[Stmt],
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
    *,
    error_type: str,
    inject_spec: str | None = None,
) -> list[str]:
    """Compile a `lean-kind=state-machine` algorithm into state enum, rank fn, Env struct, per-state `StepM` handlers, `StateStepProgress` via `spec_advances`, and `runStateMachine` driver."""
    line = el_line(algo_el)
    state_machine_idx = next((i for i, stmt in enumerate(stmts) if stmt.kind == "state_machine"), None)
    if state_machine_idx is None:
        raise CompileError(f"State-machine algorithm '{symbol.local_name}' has no `<dl class=switch>` state machine.", source=source, line=line)

    pre_stmts_all = stmts[:state_machine_idx]
    top_assert_stmts: list[Stmt] = []
    pre_stmts: list[Stmt] = []
    leading_assert_phase = True
    for prev_stmt in pre_stmts_all:
        if leading_assert_phase and prev_stmt.kind == "assert":
            top_assert_stmts.append(prev_stmt)
        else:
            leading_assert_phase = False
            pre_stmts.append(prev_stmt)
    post_stmts = stmts[state_machine_idx + 1 :]
    sm_stmt = stmts[state_machine_idx]
    dl_el: Element = sm_stmt.data["dl_el"]
    state_var: str = sm_stmt.data["state_var"]
    cases: list[dict[str, Any]] = sm_stmt.data["cases"]
    term: dict[str, Any] | None = sm_stmt.data.get("termination")

    # Split leading per-state `Assert:` statements from each `<dd>` body
    case_assert_stmts: dict[int, list[Stmt]] = {}
    case_exec_bodies: dict[int, list[Stmt]] = {}
    for case_idx, case in enumerate(cases):
        case_asserts: list[Stmt] = []
        case_body: list[Stmt] = []
        in_leading_asserts = True
        for body_stmt in case["body"]:
            if in_leading_asserts and body_stmt.kind == "assert":
                case_asserts.append(body_stmt)
            else:
                in_leading_asserts = False
                case_body.append(body_stmt)
        case_assert_stmts[case_idx] = case_asserts
        case_exec_bodies[case_idx] = case_body

    state_type = el_attr(algo_el, "data-lean-state-type") or el_attr(dl_el, "data-lean-state-type") or f"{symbol.local_name[0].upper()}{symbol.local_name[1:]}State"
    env_type = f"{state_type[:-5]}Env" if state_type.endswith("State") and len(state_type) > 5 else f"{state_type}Env"

    # 1. Discover states & ranks from `<dt>`s and termination note
    note_ranks: dict[str, int] = (term or {}).get("ranks", {})
    all_states: list[tuple[str, str, int, int]] = []  # (ctor, label_text, rank, case_idx)
    ctor_to_case: dict[str, int] = {}
    for case_idx, case in enumerate(cases):
        for dt in case["dts"]:
            dfns = find_all(dt, "dfn", ignored_classes)
            referenced_symbol: Symbol | None = None
            if not dfns:
                a_els = find_all(dt, "a", ignored_classes)
                if a_els:
                    href = a_els[0].get("href") or ""
                    referenced_symbol = registry.resolve_href(href)
            label_text = clean_whitespace(el_text(dfns[0] if dfns else dt, ignored_classes))
            ctor = (
                (el_attr(dfns[0], "data-lean-ctor") if dfns else None)
                or el_attr(dt, "data-lean-ctor")
                or (referenced_symbol.ctor if referenced_symbol is not None and referenced_symbol.ctor else None)
                or bs_lean.deriveSumCtorName(label_text, "state")
                or bs_lean.deriveLeanName(label_text, "const")
            )
            if referenced_symbol is not None and referenced_symbol.rank is not None:
                rank_val = referenced_symbol.rank
            else:
                low_lbl = label_text.lower()
                if low_lbl in note_ranks:
                    rank_val = note_ranks[low_lbl]
                else:
                    stripped = re.sub(r"\s+state$", "", low_lbl)
                    if stripped in note_ranks:
                        rank_val = note_ranks[stripped]
                    else:
                        raise CompileError(
                            f"Missing termination rank for state '{label_text}' (ctor '{ctor}'); add it to the Termination note.",
                            source=source,
                            line=el_line(dt) or line,
                        )
            all_states.append((ctor, label_text, rank_val, case_idx))
            ctor_to_case[ctor] = case_idx

    # 2. Discover mutated parameters & local `Env` fields from `pre_stmts` + all state bodies
    all_body_stmts = [s for case in cases for s in case["body"]]
    mutated_in_machine = _split_top_vars(all_body_stmts, registry)
    mutated_in_pre = _split_top_vars(pre_stmts, registry)
    context_names = {context_param.name for context_param in symbol.context_params}
    input_param = next((param for param in params if param.name not in context_names and param.type in ("String", "List Char")), None)
    input_param_name = input_param.name if input_param is not None else "input"

    # Identify `Option T` parameters initialized via `If <p> is not given: set <p> to new T`
    opt_init_params: dict[str, str] = {}
    for prev_stmt in pre_stmts:
        if prev_stmt.kind == "if":
            for param in params:
                if param.type.startswith("Option ") and _cond_mentions_var(prev_stmt.data["cond"], param.name):
                    for sub in prev_stmt.data["then"]:
                        if sub.kind == "set" and any(token.kind == "var" and token.val == param.name for token in sub.data["target"]):
                            opt_init_params[param.name] = param.type[len("Option ") :].strip()

    env_fields: list[tuple[str, str, str]] = []  # (field_name, field_type, default_expr)
    env_field_names: set[str] = set()
    env_field_types: dict[str, str] = {}
    init_env_map: dict[str, str] = {}
    init_types: dict[str, str] = {}

    for param in params:
        if param.implicit or param.instance:
            continue
        init_env_map[param.name] = param.name
        init_types[param.name] = param.type

    # Add mutated non-input parameters to `Env`
    primary_env_field: str | None = None
    for prev_stmt in post_stmts:
        if prev_stmt.kind == "return":
            rtoks = prev_stmt.data.get("expr") or []
            if len(rtoks) == 1 and rtoks[0].kind == "var":
                primary_env_field = sanitize_ident(rtoks[0].val)
                break
    for param in params:
        if param.implicit or param.instance or param.name in context_names or param.name == input_param_name or param.name == state_var:
            continue
        if param.name in mutated_in_machine or param.name in opt_init_params or (param.name in mutated_in_pre and param.name in {token.val for s in all_body_stmts for v in s.data.values() if isinstance(v, list) for token in v if isinstance(token, Tok) and token.kind == "var"}):
            field_type = opt_init_params.get(param.name, param.type)
            target_symbol = registry.find_by_type_name(field_type)
            if param.name in opt_init_params or (target_symbol is not None and target_symbol.kind == "struct"):
                default_expr = f"({{}} : {field_type})"
            else:
                default_expr = param.default or "default"
            env_fields.append((param.name, field_type, default_expr))
            env_field_names.add(param.name)
            env_field_types[param.name] = field_type
            init_env_map[param.name] = f"env.{param.name}"
            init_types[param.name] = field_type
            if primary_env_field is None and target_symbol is not None and target_symbol.kind == "struct":
                primary_env_field = param.name

    expr_pre = ExprCompiler(registry, source, active_state_type=state_type)
    init_state_expr = f".{all_states[0][0]}"
    pre_let_env = {param.name: param.name for param in params if not param.implicit and not param.instance}
    for param in params:
        if not param.implicit and not param.instance:
            pre_let_env[f"_ty_{param.name}"] = param.type
    for prev_stmt in pre_stmts:
        if prev_stmt.kind == "let":
            rhs_expr = expr_pre.compile_expr(prev_stmt.data["expr"], pre_let_env, prev_stmt.line)
            for v in prev_stmt.data["vars"]:
                if v == state_var:
                    init_state_expr = rhs_expr
                    continue
                if v == "pointer":
                    continue
                field_name = sanitize_ident(v)
                if field_name in env_field_names:
                    continue
                field_type = prev_stmt.data.get("var_types", {}).get(v)
                if not field_type:
                    struct_match = re.match(r"^\(\{\}\s*:\s*([^)]+)\)$", rhs_expr.strip())
                    if struct_match:
                        field_type = struct_match.group(1).strip()
                    elif rhs_expr in ("true", "false"):
                        field_type = "Bool"
                    elif rhs_expr == '""':
                        field_type = "String"
                    elif rhs_expr.isdigit():
                        field_type = "Nat"
                    elif rhs_expr == "[]":
                        field_type = "List Char"
                    else:
                        field_type = "String"
                env_fields.append((field_name, field_type, rhs_expr))
                env_field_names.add(field_name)
                env_field_types[field_name] = field_type
                init_env_map[v] = f"env.{field_name}"
                init_types[v] = field_type
                fty_symbol = registry.find_by_type_name(field_type)
                if primary_env_field is None and fty_symbol is not None and fty_symbol.kind == "struct":
                    primary_env_field = field_name

    # Prefer a struct env field carrying a compiled `.Invariant` when picking `primary_env_field`.
    cur_prim_symbol = registry.find_by_type_name(env_field_types.get(primary_env_field or "", "")) if primary_env_field else None
    if cur_prim_symbol is None or cur_prim_symbol.kind != "struct" or not cur_prim_symbol.invariant_fn:
        for field_name, field_type, _ in env_fields:
            field_struct = registry.find_by_type_name(field_type)
            if field_struct is not None and field_struct.kind == "struct" and field_struct.invariant_fn:
                primary_env_field = field_name
                break
    if primary_env_field is None and env_fields:
        primary_env_field = env_fields[0][0]
    if primary_env_field:
        symbol.unit_meta = dict(symbol.unit_meta or {})
        symbol.unit_meta["primary_env_field"] = primary_env_field

    # Parse optional `lean-injectable` and compute `driver_base` up front so enum/env docstrings cite the emitted driver name.
    inject_overrides: dict[str, str] = {}
    inj_pname: str | None = None
    injected_param_type: str | None = None
    inj_wrapper: str | None = None
    inj_target_symbol: Symbol | None = None
    if inject_spec:
        parts = inject_spec.split(":", 3)
        if len(parts) < 3:
            raise CompileError(
                f"Invalid lean-injectable {inject_spec!r}; expected '#id:param:Type[:wrapper]'.",
                source=source,
                line=line,
            )
        target_id = parts[0].lstrip("#").strip()
        inj_pname = sanitize_ident(parts[1].strip())
        injected_param_type = parts[2].strip()
        inj_wrapper = parts[3].strip() if len(parts) == 4 and parts[3].strip() else f"{symbol.local_name}With"
        inj_target_symbol = registry.resolve_href("#" + target_id) or registry.local_symbols.get(target_id)
        if inj_target_symbol is None:
            raise CompileError(f"lean-injectable target '#{target_id}' not found.", source=source, line=line)
        inject_overrides[inj_target_symbol.id] = inj_pname

    # Check whether this state machine has invariants (struct `.Invariant`, leading `<ol>` `Assert:`, or per-state `<dd>` `Assert:`)
    primary_struct_type = env_field_types.get(primary_env_field or "", "")
    primary_struct_symbol = registry.find_by_type_name(primary_struct_type) if primary_struct_type else None
    primary_invariant_fn: str | None = (
        primary_struct_symbol.invariant_fn
        if (primary_struct_symbol is not None and primary_struct_symbol.kind == "struct" and primary_struct_symbol.invariant_fn)
        else None
    )
    has_invariant = bool(primary_invariant_fn or top_assert_stmts or any(case_assert_stmts.values()))
    driver_base = inj_wrapper or (f"{symbol.local_name}With" if has_invariant else symbol.local_name)

    lines: list[str] = []
    # Emit state enum unless defined externally (Pass 1 auto-registered `sm-enum-<lower>` still needs emission!)
    existing_state = registry.find_by_type_name(state_type)
    if existing_state is None or existing_state.id == f"sm-enum-{state_type.lower()}":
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
    for ctor, _, state_rank, _ in all_states:
        lines.append(f"  | .{ctor} => {state_rank}")
    lines.append("")

    # Emit Env structure
    if env_type == "Unit" and not env_fields:
        pass
    else:
        if env_type == "Unit":
            env_type = f"{symbol.local_name[0].upper()}{symbol.local_name[1:]}Env"
        if registry.find_by_type_name(env_type) is None:
            lines.append(f"/-- Mutable state threaded through `{driver_base}` steps. -/")
            lines.append(f"structure {env_type} where")
            if not env_fields:
                lines.append("  dummy : Unit := ()")
            else:
                for field_name, field_type, init_expr in env_fields:
                    lines.append(f"  {field_name} : {field_type} := {init_expr}")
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
    step_env[input_param_name] = "(String.ofList machineState.input)"
    step_types = dict(init_types)
    step_types["c"] = "Option Char"
    step_types["_rem"] = "List Char"
    step_types["remainingChars"] = "List Char"
    step_types["pointer"] = "Int"
    step_types[input_param_name] = "String"

    # Candidate read-only parameters that step functions may reference (context params, injectable, read-only algo params)
    ro_candidates: list[ParamSpec] = []
    if inj_pname and injected_param_type:
        ro_candidates.append(ParamSpec(name=inj_pname, type=injected_param_type))
    for param in params:
        if param.implicit or param.instance:
            continue
        if param.name == input_param_name or param.name in env_field_names or param.name == state_var:
            continue
        ro_candidates.append(ParamSpec(name=param.name, type=param.type))

    step_monad = f"Bikeshed2Lean.StepM {state_type} {error_type} {env_type} Unit"
    step_expr_compiler = ExprCompiler(registry, source, active_state_type=state_type, inject_overrides=inject_overrides)

    if has_invariant:
        # Compile leading `<ol>` `Assert:` props
        pre_init_env_chk: dict[str, str] = {param.name: param.name for param in params if not param.implicit and not param.instance}
        for param in params:
            if not param.implicit and not param.instance:
                pre_init_env_chk[f"_ty_{param.name}"] = param.type
        top_assert_infos: list[AssertInfo] = [
            compile_assert_prop(stmt_a.data["toks"], pre_init_env_chk, expr_pre, registry, stmt_a.line, source)
            for stmt_a in top_assert_stmts
        ]

        # Compile per-state `<dd>` leading `Assert:` props (evaluated with `env` fields as `env.<f>`)
        assert_env = dict(step_env)
        for key_type, val_type in step_types.items():
            assert_env[f"_ty_{key_type}"] = val_type
        case_assert_infos: dict[int, list[AssertInfo]] = {}
        for case_idx, case_assert_list in case_assert_stmts.items():
            case_assert_infos[case_idx] = [
                compile_assert_prop(stmt_a.data["toks"], assert_env, step_expr_compiler, registry, stmt_a.line, source)
                for stmt_a in case_assert_list
            ]

        has_state_asserts = any(case_assert_infos.values())
        all_sa_text = "\n".join(assert_info.prop for infos in case_assert_infos.values() for assert_info in infos)

        # Read-only params referenced in `<driver>_inv` (including `Option <PrimaryStruct>` params for invariant propagation)
        invariant_ro: list[ParamSpec] = []
        opt_struct_ro: list[ParamSpec] = []
        for param in ro_candidates:
            is_opt_primary = bool(
                primary_invariant_fn
                and primary_struct_symbol is not None
                and param.type.startswith("Option ")
                and param.type[len("Option ") :].strip().split(".")[-1] == primary_struct_symbol.local_name
            )
            if is_opt_primary:
                opt_struct_ro.append(param)
                invariant_ro.append(param)
            elif re.search(rf"\b{re.escape(param.name)}\b", all_sa_text):
                invariant_ro.append(param)
        invariant_ro_binders = "".join(f" ({param.name} : {param.type})" for param in invariant_ro)
        invariant_ro_args = "".join(f" {param.name}" for param in invariant_ro)

        # 1. Emit `<driver>_stateAssert` (if any state carries leading `Assert:`)
        sa_fn = f"{driver_base}_stateAssert"
        sa_states: list[str] = []
        sa_state_props: dict[str, str] = {}
        if has_state_asserts:
            sa_ro = [param for param in invariant_ro if re.search(rf"\b{re.escape(param.name)}\b", all_sa_text)]
            sa_ro_binders = "".join(f" ({param.name} : {param.type})" for param in sa_ro)
            sa_ro_args = "".join(f" {param.name}" for param in sa_ro)
            lines.append(f"/-- Per-state preconditions compiled from leading `Assert:` steps in `{driver_base}`. -/")
            lines.append(f"def {sa_fn}{sa_ro_binders} : {state_type} → {env_type} → Prop")
            non_trivial_states = 0
            for ctor, _, _, case_idx in all_states:
                assert_infos = case_assert_infos.get(case_idx, [])
                if assert_infos:
                    non_trivial_states += 1
                    sa_states.append(ctor)
                    prop_str = " ∧ ".join(f"({assert_info.prop})" if "→" in assert_info.prop or "∨" in assert_info.prop else assert_info.prop for assert_info in assert_infos)
                    sa_state_props[ctor] = prop_str
                    env_pat = "env" if re.search(r"\benv\b", prop_str) else "_"
                    lines.append(f"  | .{ctor}, {env_pat} => {prop_str}")
            if non_trivial_states < len(all_states):
                lines.append("  | _, _ => True")
            lines.append("")
        else:
            sa_ro = []
            sa_ro_args = ""

        # 2. Emit `<driver>_inv` (`StepInv`: read-only struct inputs + per-state `stateAssert`;
        #    mutating parser `env.<primary>` is NOT constrained by post-parse `<Struct>.Invariant` mid-parse)
        invariant_fn = f"{driver_base}_inv"
        invariant_conjuncts: list[tuple[str, str, Any]] = []  # (prop, kind, meta)
        for op in opt_struct_ro:
            invariant_conjuncts.append((f"Option.elim {op.name} True {primary_invariant_fn}", "opt_struct", op.name))
        if has_state_asserts:
            invariant_conjuncts.append((f"{sa_fn}{sa_ro_args} state env", "state_assert", None))
        invariant_body = " ∧ ".join(conjunct[0] for conjunct in invariant_conjuncts) if invariant_conjuncts else "True"
        invariant_state_binder = f"(state : {state_type})" if re.search(r"\bstate\b", invariant_body) else f"(_state : {state_type})"
        invariant_env_binder = f"(env : {env_type})" if re.search(r"\benv\b", invariant_body) else f"(_env : {env_type})"
        lines.append(f"/-- Step invariant maintained across every transition of `{driver_base}`. -/")
        lines.append(f"def {invariant_fn}{invariant_ro_binders} {invariant_state_binder} {invariant_env_binder} : Prop :=")
        lines.append(f"  {invariant_body}")
        lines.append("")

        # 3. Emit `<driver>_initPre` (`InitPre`: `<driver>_inv` + initial struct input invariants + leading `Assert:` + init eqs)
        param_names = {param.name for param in params if not param.implicit and not param.instance}
        init_struct_invs: list[str] = []
        if primary_invariant_fn and primary_struct_symbol is not None:
            ro_inv_names = {op.name for op in opt_struct_ro}
            for param in params:
                if param.implicit or param.instance or param.name in ro_inv_names:
                    continue
                if param.type.startswith("Option ") and param.type[len("Option ") :].strip().split(".")[-1] == primary_struct_symbol.local_name:
                    init_struct_invs.append(f"Option.elim {param.name} True {primary_invariant_fn}")
                elif param.type.split(".")[-1] == primary_struct_symbol.local_name:
                    init_struct_invs.append(f"{primary_invariant_fn} {param.name}")
        init_eq_props: list[str] = [f"state = {init_state_expr}"]
        for field_name, field_type, default_expr in env_fields:
            if field_name in opt_init_params:
                init_eq_props.append(f"env.{field_name} = {field_name}.getD ({{}} : {field_type})")
            elif field_name not in param_names and not re.search(rf"\b{re.escape(input_param_name)}\b", default_expr):
                init_eq_props.append(f"env.{field_name} = {default_expr}")
        init_body_parts = [f"{invariant_fn}{invariant_ro_args} state env"] + init_struct_invs + [top_assert.prop for top_assert in top_assert_infos] + init_eq_props
        init_body_text = " ∧ ".join(f"({part})" if "→" in part or "∨" in part else part for part in init_body_parts)
        init_ro: list[ParamSpec] = []
        seen_init_ro: set[str] = set()
        for param in invariant_ro + [later_param for later_param in params if not later_param.implicit and not later_param.instance and later_param.name != input_param_name and later_param.name not in context_names and later_param.name != state_var]:
            if param.name in seen_init_ro:
                continue
            if param in invariant_ro or re.search(rf"\b{re.escape(param.name)}\b", init_body_text):
                init_ro.append(param)
                seen_init_ro.add(param.name)
        init_ro_binders = "".join(f" ({param.name} : {param.type})" for param in init_ro)
        init_ro_args = "".join(f" {param.name}" for param in init_ro)
        init_fn = f"{driver_base}_initPre"
        lines.append(f"/-- Initial precondition established before `{driver_base}` enters its state-machine loop. -/")
        lines.append(f"def {init_fn}{init_ro_binders} (state : {state_type}) (env : {env_type}) : Prop :=")
        lines.append(f"  {init_body_text}")
        lines.append("")

        # 4. Compile state-indexed `StepM` handlers with SSA `env` and unpacked `stateValid` facts
        step_compiler = ImperativeCompiler(
            registry,
            step_expr_compiler,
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

        for ctor, _, state_rank, case_idx in all_states:
            if case_idx in case_fn_name and case_rank[case_idx] == state_rank:
                base_fn = case_fn_name[case_idx]
                used_ro = case_used_ro[case_idx]
                step_fn = f"{driver_base}_step_{ctor}"
                ctor_step_fn[ctor] = step_fn
                ctor_used_ro[ctor] = used_ro
                ro_binders = "".join(f" ({param.name} : {param.type})" for param in used_ro)
                ro_args = "".join(f" {param.name}" for param in used_ro)
                step_call = f"({step_fn}{ro_args})" if used_ro else step_fn
                lines.append(
                    f"def {step_fn}{ro_binders} (env : {env_type}) (stateValid : {invariant_fn}{invariant_ro_args} .{ctor} env) : {step_monad} :="
                )
                lines.append(f"  {base_fn}{ro_args} env stateValid")
                lines.append("")
                lines.append(
                    f"theorem {step_fn}_progress{ro_binders} : Bikeshed2Lean.StateStepProgressInv {state_type}.rank ({invariant_fn}{invariant_ro_args}) .{ctor} {step_call} := by"
                )
                lines.append(
                    f"  exact Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost {state_type}.rank ({invariant_fn}{invariant_ro_args}) .{ctor} {step_call} (fun env stateValid => {base_fn}_advances{ro_args} env stateValid)"
                )
                lines.append("")
                continue

            step_fn = f"{driver_base}_step_{ctor}"
            ctor_env = dict(step_env)
            ctor_env["_cur_env"] = "env"
            unpack_lines: list[str] = []
            assert_infos = case_assert_infos.get(case_idx, [])
            n_conj = len(invariant_conjuncts)
            for index_clause, (_, ckind, cmeta) in enumerate(invariant_conjuncts):
                projection = and_proj("stateValid", index_clause, n_conj)
                if ckind == "primary_struct":
                    unpack_lines.append(f"have structValid : {primary_invariant_fn} env.{primary_env_field} := {projection}")
                    if primary_invariant_fn:
                        ctor_env["_h_struct_inv"] = primary_invariant_fn
                elif ckind == "opt_struct":
                    unpack_lines.append(f"have {cmeta}Valid : Option.elim {cmeta} True {primary_invariant_fn} := {projection}")
                    prev_ro = ctor_env.get("_opt_struct_ro", "")
                    ctor_env["_opt_struct_ro"] = f"{prev_ro},{cmeta}" if prev_ro else str(cmeta)
                    if primary_invariant_fn:
                        ctor_env["_h_struct_inv"] = primary_invariant_fn
                elif ckind == "state_assert" and assert_infos:
                    n_a = len(assert_infos)
                    used_sa_names: set[str] = set()
                    for assert_idx, assert_info in enumerate(assert_infos):
                        a_proj = and_proj(projection, assert_idx, n_a)
                        if assert_info.kind == "refined" and assert_info.meta.get("expr"):
                            leaf = str(assert_info.meta["expr"]).split(".")[-1]
                            base_sa = f"{sanitize_ident(leaf)}Valid"
                        elif assert_info.kind == "struct_sum_pred" and assert_info.meta.get("pred_sym") is not None:
                            pred_leaf = str(assert_info.meta["pred_sym"].local_name).split(".")[-1]
                            base_sa = f"{sanitize_ident(pred_leaf)}Valid"
                        elif assert_info.kind == "sum_variant" and assert_info.meta.get("expr"):
                            leaf = str(assert_info.meta["expr"]).split(".")[-1]
                            base_sa = f"{sanitize_ident(leaf)}VariantValid"
                        else:
                            base_sa = "stateFact"
                        state_assert_hyp = base_sa
                        if state_assert_hyp in used_sa_names:
                            suffix = 2
                            while f"{base_sa}{suffix}" in used_sa_names:
                                suffix += 1
                            state_assert_hyp = f"{base_sa}{suffix}"
                        used_sa_names.add(state_assert_hyp)
                        unpack_lines.append(f"have {state_assert_hyp} : {assert_info.prop} := {a_proj}")
                        if assert_info.kind == "refined":
                            rsym_a: Symbol = assert_info.meta["ref_sym"]
                            expr_a: str = assert_info.meta["expr"]
                            ctor_env[f"_refined_hyp_{expr_a}"] = state_assert_hyp
                            ctor_env[f"_refined_ty_{expr_a}"] = rsym_a.refined_type or ""
                        elif assert_info.kind == "sum_variant":
                            expr_a = assert_info.meta["expr"]
                            sum_a: Symbol = assert_info.meta["sum_sym"]
                            ctor_a: str = assert_info.meta["ctor"]
                            pos_arg: bool = bool(assert_info.meta["positive"])
                            if pos_arg:
                                ctor_env[f"_sum_variant_{expr_a}"] = ctor_a
                            elif sum_a.ctors and len(sum_a.ctors) == 2:
                                other_a = next((ctor.ctor for ctor in sum_a.ctors if ctor.ctor != ctor_a), "")
                                if other_a:
                                    ctor_env[f"_sum_variant_{expr_a}"] = other_a
                        elif assert_info.kind == "struct_sum_pred":
                            expr_a = assert_info.meta["expr"]
                            assert_pred_symbol: Symbol = assert_info.meta["pred_sym"]
                            pos_arg = bool(assert_info.meta["positive"])
                            assert_pred_fn = step_expr_compiler._function_name_for(assert_pred_symbol)
                            expected_bool_str = "true" if pos_arg else "false"
                            ctor_env[f"_sum_pred_hyp_{expr_a}"] = state_assert_hyp
                            ctor_env[f"_sum_pred_fn_{expr_a}"] = f"{assert_pred_fn}={expected_bool_str}"
                            prev_kp = ctor_env.get("_known_sum_preds", "")
                            ctor_env["_known_sum_preds"] = f"{prev_kp} {assert_pred_fn}".strip()
                            # If primary struct has a 2-variant sum field, record which variant is active!
                            if primary_struct_symbol is not None:
                                for fspec in primary_struct_symbol.fields or []:
                                    fs_sum = registry.find_sum_type(fspec.type)
                                    if fs_sum is not None and fs_sum.ctors and len(fs_sum.ctors) == 2:
                                        list_ctor = next((ctor for ctor in fs_sum.ctors if ctor.is_list), None)
                                        other_ctor = next((ctor for ctor in fs_sum.ctors if not ctor.is_list), None)
                                        if list_ctor is not None and other_ctor is not None:
                                            ctor_env[f"_sum_variant_{expr_a}.{fspec.name}"] = other_ctor.ctor if pos_arg else list_ctor.ctor

            body_lines = step_compiler.compile_body(case_exec_bodies[case_idx], ctor_env, dict(step_types))
            body_text = "\n".join(body_lines)
            # Emit named `have` when explicitly referenced by `body_text`, or anonymous `have :` when used only by tactics.
            uses_tactic_proof = any(token in body_text for token in ("False.elim", "simp_all", "by ", ":= by"))
            emitted_unpack: list[str] = []
            for ul in unpack_lines:
                hn_match = re.match(r"^have\s+([A-Za-z0-9_']+)\s*:(.*)$", ul)
                if hn_match:
                    hyp_name = hn_match.group(1)
                    if re.search(rf"\b{re.escape(hyp_name)}\b", body_text):
                        emitted_unpack.append(ul)
                    elif uses_tactic_proof:
                        emitted_unpack.append(f"have :{hn_match.group(2)}")
                elif uses_tactic_proof:
                    emitted_unpack.append(ul)

            full_body = emitted_unpack + body_lines
            full_text = "\n".join(full_body)
            uses_c = bool(re.search(r"\bc\b", full_text))
            uses_remaining = bool(re.search(r"\bremainingChars\b", full_text))
            uses_mut_self = bool(re.search(r"\bmachineState\b", full_text))
            uses_hinv = bool(re.search(r"\bstateValid\b", full_text))
            uses_env = bool(re.search(r"\benv\b", full_text)) or uses_hinv

            # Always include `inv_ro` so `stateValid`'s type is well-scoped, plus any other `ro_candidates` used in `full_body`
            invariant_ro_names = {param.name for param in invariant_ro}
            used_ro = [
                param
                for param in ro_candidates
                if param.name in invariant_ro_names or bool(re.search(rf"\b{re.escape(param.name)}\b", full_text))
            ]
            case_fn_name[case_idx] = step_fn
            case_used_ro[case_idx] = used_ro
            case_rank[case_idx] = state_rank
            ctor_step_fn[ctor] = step_fn
            ctor_used_ro[ctor] = used_ro

            ro_binders = "".join(f" ({param.name} : {param.type})" for param in used_ro)
            ro_args = "".join(f" {param.name}" for param in used_ro)
            step_call = f"({step_fn}{ro_args})" if used_ro else step_fn
            env_b = f"(env : {env_type})" if uses_env else f"(_env : {env_type})"
            invariant_env_name = "env" if uses_env else "_env"
            hinv_b = f"(stateValid : {invariant_fn}{invariant_ro_args} .{ctor} {invariant_env_name})" if uses_hinv else f"(_stateValid : {invariant_fn}{invariant_ro_args} .{ctor} {invariant_env_name})"

            lines.append(f"def {step_fn}{ro_binders} {env_b} {hinv_b} : {step_monad} := do")
            if uses_c:
                lines.append("  let c ← Bikeshed2Lean.currentChar")
            if uses_remaining:
                lines.append("  let remainingChars ← Bikeshed2Lean.remaining")
            if uses_mut_self:
                lines.append("  let machineState ← Bikeshed2Lean.getMachineState")
            for body_line in full_body:
                lines.append("  " + body_line)
            lines.append("")

            shared_count = sum(1 for _, _, state_rank2, case_idx2 in all_states if case_idx2 == case_idx and state_rank2 == state_rank)
            if shared_count > 1:
                lines.append(
                    f"theorem {step_fn}_advances{ro_binders} (env : {env_type}) (stateValid : {invariant_fn}{invariant_ro_args} .{ctor} env) : Bikeshed2Lean.AdvancesAtMost {state_type}.rank {state_rank} ({step_fn}{ro_args} env stateValid) := by"
                )
                lines.append(f"  unfold {step_fn}")
                lines.append("  spec_advances")
                lines.append("")
                lines.append(
                    f"theorem {step_fn}_progress{ro_binders} : Bikeshed2Lean.StateStepProgressInv {state_type}.rank ({invariant_fn}{invariant_ro_args}) .{ctor} {step_call} := by"
                )
                lines.append(
                    f"  exact Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost {state_type}.rank ({invariant_fn}{invariant_ro_args}) .{ctor} {step_call} (fun env stateValid => {step_fn}_advances{ro_args} env stateValid)"
                )
                lines.append("")
            else:
                lines.append(
                    f"theorem {step_fn}_progress{ro_binders} : Bikeshed2Lean.StateStepProgressInv {state_type}.rank ({invariant_fn}{invariant_ro_args}) .{ctor} {step_call} := by"
                )
                lines.append("  apply Bikeshed2Lean.stateStepProgressInv_of_advancesAtMost")
                lines.append("  intro env stateValid")
                lines.append(f"  unfold {step_fn}")
                lines.append("  spec_advances")
                lines.append("")

        # 5. State-indexed dispatch + StepProgressInv
        disp_fn = f"{driver_base}_dispatch"
        all_used_names = {part.name for plist in ctor_used_ro.values() for part in plist} | {param.name for param in invariant_ro}
        disp_ro = [param for param in ro_candidates if param.name in all_used_names]
        disp_ro_binders = "".join(f" ({param.name} : {param.type})" for param in disp_ro)
        disp_ro_args = "".join(f" {param.name}" for param in disp_ro)
        disp_expr = f"({disp_fn}{disp_ro_args})" if disp_ro else disp_fn

        lines.append(f"def {disp_fn}{disp_ro_binders} (state : {state_type}) (env : {env_type}) (stateValid : {invariant_fn}{invariant_ro_args} state env) : {step_monad} :=")
        lines.append("  match state, stateValid with")
        for ctor, _, _, _ in all_states:
            fn_name = ctor_step_fn[ctor]
            arg_s = "".join(f" {param.name}" for param in ctor_used_ro[ctor])
            lines.append(f"  | .{ctor}, stateValid => {fn_name}{arg_s} env stateValid")
        lines.append("")

        prog_fn = f"{driver_base}_progress"
        prog_expr = f"({prog_fn}{disp_ro_args})" if disp_ro else prog_fn
        lines.append(f"theorem {prog_fn}{disp_ro_binders} : Bikeshed2Lean.StepProgressInv {state_type}.rank ({invariant_fn}{invariant_ro_args}) {disp_expr} := by")
        lines.append("  apply Bikeshed2Lean.stepProgressInv_dispatch")
        lines.append("  intro state")
        lines.append("  cases state")
        for ctor, _, _, _ in all_states:
            arg_s = "".join(f" {param.name}" for param in ctor_used_ro[ctor])
            lines.append(f"  · exact {driver_base}_step_{ctor}_progress{arg_s}")
        lines.append("")

        # 6. `Invariants` abbrev (outer: injectable + context params; inner `∀`: per-call params in `disp_ro ∪ init_ro`)
        #    `PostInv` is `fun _ => True` so post-parse `<Struct>.Invariant` proofs remain cleanly decoupled from mid-parse step invariants.
        post_invariant_expr = "(fun _ => True)"
        bundle_outer_ro = [param for param in disp_ro if param.name == inj_pname or param.name in context_names]
        bundle_outer_names = {param.name for param in bundle_outer_ro}
        bundle_inner_ro: list[ParamSpec] = []
        seen_bi: set[str] = set()
        for param in disp_ro + init_ro:
            if param.name not in bundle_outer_names and param.name not in seen_bi:
                bundle_inner_ro.append(param)
                seen_bi.add(param.name)
        bundle_outer_binders = "".join(f" ({param.name} : {param.type})" for param in bundle_outer_ro)
        bundle_outer_args = "".join(f" {param.name}" for param in bundle_outer_ro)
        bundle_inner_binders = "".join(f" ({param.name} : {param.type})" for param in bundle_inner_ro)
        bundle_inner_args = "".join(f" {param.name}" for param in bundle_inner_ro)
        bundle_name = f"{driver_base}_Invariants"
        lines.append(
            f"/-- Invariant witness family (`Bikeshed2Lean.InvWitness`) for `{driver_base}`, "
            f"supplying the proof that `{invariant_fn}` holds across every state transition. -/"
        )
        lines.append(f"abbrev {bundle_name}{bundle_outer_binders} : Type :=")
        if bundle_inner_ro:
            lines.append(f"  ∀{bundle_inner_binders},")
            lines.append(f"    Bikeshed2Lean.InvWitness ({init_fn}{init_ro_args}) ({invariant_fn}{invariant_ro_args}) {post_invariant_expr} {disp_expr}")
        else:
            lines.append(f"  Bikeshed2Lean.InvWitness ({init_fn}{init_ro_args}) ({invariant_fn}{invariant_ro_args}) {post_invariant_expr} {disp_expr}")
        lines.append("")

        # 7. Compile `pre_stmts` and emit `<driver>With` using `Bikeshed2Lean.runStateMachineInv`
        pre_init_env = {param.name: param.name for param in params if not param.implicit and not param.instance}
        for param in params:
            if not param.implicit and not param.instance:
                pre_init_env[f"_ty_{param.name}"] = param.type
        pre_init_env["_pre_errors"] = "initErrors"
        pre_init_env[state_var] = init_state_expr
        pre_lines_raw, final_pre_env = _compile_driver_pre_stmts(
            pre_stmts,
            pre_init_env,
            expr_pre,
            registry,
            state_var=state_var,
            opt_init_params=opt_init_params,
        )
        uses_pre_errs = final_pre_env.get("_pre_errors_dirty") == "1"
        pre_lines: list[str] = ([f"let initErrors : List {error_type} := []"] if uses_pre_errs else []) + pre_lines_raw
        err_init_expr = final_pre_env["_pre_errors"] if uses_pre_errs else "[]"
        final_input_v = final_pre_env.get(input_param_name, input_param_name)
        input_expr = (
            final_input_v
            if (input_param is not None and input_param.type == "List Char")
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
            field_inits = []
            entry_inits = []
            for field_name, field_type, default_expr in env_fields:
                val_expr = final_pre_env.get(field_name, default_expr)
                field_inits.append(f"{field_name} := {val_expr}")
                if field_name in opt_init_params:
                    entry_inits.append(f"{field_name} := {field_name}.getD ({{}} : {field_type})")
                elif field_name in param_names:
                    entry_inits.append(f"{field_name} := {field_name}")
                else:
                    entry_inits.append(f"{field_name} := {default_expr}")
            init_env_expr = "{ " + ", ".join(field_inits) + " }"
            entry_env_expr = "{ " + ", ".join(entry_inits) + " }"

        # Build caller-facing proof preconditions on `<driver>With`
        invariant_pre_params: list[ParamSpec] = []
        for idx_ta, top_assert in enumerate(top_assert_infos):
            pred_name = "precondition" if len(top_assert_infos) == 1 else f"precondition{idx_ta + 1}"
            invariant_pre_params.append(ParamSpec(name=pred_name, type=top_assert.prop, default="by simp"))
        # Invariant preconditions on any `Option <PrimaryStruct>` / `<PrimaryStruct>` params
        if primary_invariant_fn and primary_struct_symbol is not None:
            for param in params:
                if param.implicit or param.instance:
                    continue
                if param.type.startswith("Option ") and param.type[len("Option ") :].strip().split(".")[-1] == primary_struct_symbol.local_name:
                    invariant_pre_params.append(
                        ParamSpec(name=f"{param.name}Valid", type=f"Option.elim {param.name} True {primary_invariant_fn}", default="by trivial")
                    )
                elif param.type.split(".")[-1] == primary_struct_symbol.local_name:
                    invariant_pre_params.append(ParamSpec(name=f"{param.name}Valid", type=f"{primary_invariant_fn} {param.name}"))
        # Override-state entry assertion (if `stateAssert` exists and an `Option <State>` override param exists)
        opt_state_param = next(
            (
                param
                for param in params
                if not param.implicit
                and not param.instance
                and param.type.startswith("Option ")
                and param.type[len("Option ") :].strip().split(".")[-1] == state_type
            ),
            None,
        )
        if has_state_asserts and opt_state_param is not None:
            invariant_pre_params.append(
                ParamSpec(
                    name="entryStateValid",
                    type=f"Option.elim {opt_state_param.name} True (fun overrideState => {sa_fn}{sa_ro_args} overrideState ({entry_env_expr} : {env_type}))",
                    default="by trivial",
                )
            )

        # Assemble `<driver>With` binders: [inj] [ctx] (invariants : Bundle) [non-ctx params] [inv_pre_params]
        any_uses_inj = bool(inj_pname and inj_pname in all_used_names)
        driver_binders_list: list[str] = []
        if inj_pname and injected_param_type:
            driver_binders_list.append(f"({inj_pname} : {injected_param_type})" if any_uses_inj else f"(_ : {injected_param_type})")
        context_params = [param for param in params if param.name in context_names]
        non_ctx_params = [param for param in params if param.name not in context_names]
        for context_param in context_params:
            driver_binders_list.append(context_param.to_lean_binder())
        driver_binders_list.append(f"(invariants : {bundle_name}{bundle_outer_args})")
        for param in non_ctx_params:
            driver_binders_list.append(param.to_lean_binder())
        for proof_param in invariant_pre_params:
            driver_binders_list.append(proof_param.to_lean_binder())
        driver_binders_str = " ".join(driver_binders_list)

        # Build `h_init` proof discharging `<driver>_initPre ... final_state init_env` (`S.is<Ctor>` are `@[simp]`)
        # Use a tiered `first | ...` so unused refinement/invariant defs never trigger `linter.unusedSimpArgs`.
        h_init_base_defs: list[str] = [init_fn, invariant_fn]
        state_assert_simp_defs: list[str] = []
        if has_state_asserts:
            h_init_base_defs.append(sa_fn)
            state_assert_simp_defs.append(sa_fn)
        h_init_sa_extra_defs: list[str] = []
        # Include any refinement predicate referenced in `stateAssert` (outer defs only: `""` closes via `List.all_nil`)
        for ref_symbol in registry.refined_types.values():
            ref_fn = registry.ref_for_lean(ref_symbol)
            if ref_fn in all_sa_text:
                r_outer, _ = _refinement_simp_items(registry, [ref_fn])
                for refined_def in r_outer:
                    if refined_def not in h_init_base_defs and refined_def not in h_init_sa_extra_defs:
                        h_init_sa_extra_defs.append(refined_def)
                    if refined_def not in state_assert_simp_defs:
                        state_assert_simp_defs.append(refined_def)
        invariant_struct_deps: list[str] = registry.collect_transitive_pred_deps([primary_invariant_fn]) if primary_invariant_fn else []
        invariant_direct_preds: list[str] = [
            identity_prop
            for identity_prop in invariant_struct_deps
            if identity_prop != primary_invariant_fn
            and (dep_symbol := registry.by_local_name.get(identity_prop) or registry.by_lean_name.get(identity_prop)) is not None
            and dep_symbol.kind in ("predicate", "alias")
        ]
        init_invariant_extra_defs: list[str] = [
            identity_prop
            for identity_prop in invariant_struct_deps
            if identity_prop not in h_init_base_defs and identity_prop not in h_init_sa_extra_defs
        ]

        init_close_arms: list[str] = [f"(simp_all +zetaDelta [{', '.join(h_init_base_defs)}]; done)"]
        if h_init_sa_extra_defs:
            sa_full_defs = h_init_base_defs + h_init_sa_extra_defs
            init_close_arms.append(f"(simp_all +zetaDelta [{', '.join(sa_full_defs)}]; done)")
        if init_invariant_extra_defs:
            full_defs = h_init_base_defs + h_init_sa_extra_defs + init_invariant_extra_defs
            init_close_arms.append(f"(simp_all +zetaDelta [{', '.join(full_defs)}]; done)")
        init_close_arms.append("decide")
        init_close = f"(first | {' | '.join(init_close_arms)})"

        other_cases_vars = [opt_init_param for opt_init_param in opt_init_params if opt_state_param is None or opt_init_param != opt_state_param.name]
        other_cases_prefix = (" <;> ".join(f"cases {case_var}" for case_var in other_cases_vars) + " <;> ") if other_cases_vars else ""
        if opt_state_param is not None:
            h_init_proof = (
                f"by cases {opt_state_param.name} with "
                f"| none => {other_cases_prefix}{init_close} "
                f"| some overrideState => cases overrideState <;> {other_cases_prefix}{init_close}"
            )
        elif other_cases_vars:
            h_init_proof = f"by {other_cases_prefix}{init_close}"
        else:
            h_init_proof = f"by {init_close}"

        witness_app = f"(invariants{bundle_inner_args})" if bundle_inner_ro else "invariants"
        if inj_pname and inj_target_symbol is not None:
            lines.append(
                f"/-- State-indexed invariant-carrying driver compiled from `{source}`:L{line} (`#{symbol.id}`).\n"
                f"Parameterizes `{registry.ref_for_lean(inj_target_symbol)}` via `{inj_pname}` and takes `{bundle_name}` in `invariants`. -/"
            )
        else:
            lines.append(
                f"/-- State-indexed invariant-carrying driver compiled from `{source}`:L{line} (`#{symbol.id}`), taking `{bundle_name}` in `invariants`. -/"
            )
        lines.append(f"def {driver_base} {driver_binders_str} : Bikeshed2Lean.StateMachineResult {error_type} {env_type} :=")
        for pre_line in pre_lines:
            lines.append("  " + pre_line)
        lines.append(
            f"  Bikeshed2Lean.runStateMachineInv {state_type}.rank {prog_expr} {witness_app}"
        )
        lines.append(
            f"    {{ state := {final_state_expr}, env := {init_env_expr}, input := {input_expr}, pointer := 0, errors := {err_init_expr} }}"
        )
        lines.append(f"    ({h_init_proof})")
        lines.append("")

        # Compute default injectable target expression (prefer `@fn` when no implicits/instances/context) for in-spec callers!
        default_inj_expr: str | None = None
        if inj_target_symbol is not None:
            default_target = registry.ref_for_lean(inj_target_symbol)
            t_context = [context_param.name for context_param in inj_target_symbol.context_params]
            t_ctx_set = set(t_context)
            t_non_context = [param.name for param in inj_target_symbol.params if not param.implicit and not param.instance and not is_proof_param(param) and param.name not in t_ctx_set]
            has_def_p = any(param.default is not None for param in inj_target_symbol.params)
            has_impl_or_inst = any(param.implicit or param.instance for param in inj_target_symbol.params)
            has_proof_p = any(is_proof_param(param) for param in inj_target_symbol.params)
            inj_arity = (injected_param_type or "").count("→")
            if t_context and inj_arity >= len(t_context) + len(t_non_context):
                all_params = t_context + t_non_context
                if has_def_p and not has_impl_or_inst and not has_proof_p and inj_arity == len(all_params):
                    default_inj_expr = f"@{default_target}"
                else:
                    default_inj_expr = f"(fun {' '.join(all_params)} => {default_target} {' '.join(all_params)})" if has_def_p else default_target
            elif has_def_p:
                if not t_context and not has_impl_or_inst and not has_proof_p and inj_arity == len(t_non_context):
                    default_inj_expr = f"@{default_target}"
                else:
                    context_s = (" " + " ".join(t_context)) if t_context else ""
                    default_inj_expr = f"(fun {' '.join(t_non_context)} => {default_target}{context_s} {' '.join(t_non_context)})"
            elif t_context:
                default_inj_expr = f"({default_target} {' '.join(t_context)})"
            else:
                default_inj_expr = default_target

        # Collect local predicates on `primary_struct_sym` referenced in `stateAssert` (for zero-warning `h_entry` proofs)
        invariant_struct_preds: list[str] = []
        if primary_struct_symbol is not None:
            for pred_symbol in registry.local_symbols.values():
                if pred_symbol.kind in ("predicate", "alias") and pred_symbol.local_name in all_sa_text and pred_symbol.local_name not in invariant_struct_preds:
                    invariant_struct_preds.append(pred_symbol.local_name)

        # Record invariant witness metadata on `sym.unit_meta` for in-spec callers (e.g. setter wrappers)
        symbol.unit_meta = dict(symbol.unit_meta or {})
        symbol.unit_meta["has_inv_witness"] = True
        symbol.unit_meta["inv_driver_name"] = driver_base
        symbol.unit_meta["inv_bundle_name"] = bundle_name
        symbol.unit_meta["inv_bundle_outer_ro"] = bundle_outer_ro
        symbol.unit_meta["inv_default_inj_expr"] = default_inj_expr
        symbol.unit_meta["inv_inj_pname"] = inj_pname
        symbol.unit_meta["inv_struct_name"] = primary_struct_symbol.local_name if primary_struct_symbol is not None else None
        symbol.unit_meta["inv_struct_fn"] = primary_invariant_fn
        symbol.unit_meta["inv_direct_preds"] = invariant_direct_preds
        symbol.unit_meta["inv_struct_deps"] = invariant_struct_deps
        symbol.unit_meta["inv_struct_preds"] = invariant_struct_preds
        symbol.unit_meta["inv_pre_params"] = invariant_pre_params
        symbol.unit_meta["inv_sa_fn"] = sa_fn if has_state_asserts else ""
        symbol.unit_meta["inv_sa_states"] = sa_states
        symbol.unit_meta["inv_sa_state_props"] = sa_state_props
        symbol.unit_meta["inv_opt_state_param"] = opt_state_param.name if opt_state_param is not None else ""
        symbol.unit_meta["inv_sa_simp_defs"] = state_assert_simp_defs
        return lines

    step_compiler = ImperativeCompiler(
        registry,
        step_expr_compiler,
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

    for ctor, _, state_rank, case_idx in all_states:
        if case_idx in case_fn_name and case_rank[case_idx] == state_rank:
            ctor_step_fn[ctor] = case_fn_name[case_idx]
            ctor_used_ro[ctor] = case_used_ro[case_idx]
            used_ro = case_used_ro[case_idx]
            ro_binders = "".join(f" ({param.name} : {param.type})" for param in used_ro)
            ro_args = "".join(f" {param.name}" for param in used_ro)
            base_fn = case_fn_name[case_idx]
            step_call = f"({base_fn}{ro_args})" if used_ro else base_fn
            lines.append(f"theorem {driver_base}_step_{ctor}_progress{ro_binders} : Bikeshed2Lean.StateStepProgress {state_type}.rank .{ctor} {step_call} := by")
            lines.append(f"  exact Bikeshed2Lean.stateStepProgress_of_advancesAtMost {state_type}.rank .{ctor} {step_call} ({base_fn}_advances{ro_args})")
            lines.append("")
            continue

        case = cases[case_idx]
        step_fn = f"{driver_base}_step_{ctor}"
        body_lines = step_compiler.compile_body(case["body"], dict(step_env), dict(step_types))
        uses_c = any(re.search(r"\bc\b", lean_line) for lean_line in body_lines)
        uses_remaining = any(re.search(r"\bremainingChars\b", lean_line) for lean_line in body_lines)
        uses_mut_self = any(re.search(r"\bmachineState\b", lean_line) for lean_line in body_lines)
        used_ro = [param for param in ro_candidates if any(re.search(rf"\b{re.escape(param.name)}\b", lean_line) for lean_line in body_lines)]
        case_fn_name[case_idx] = step_fn
        case_used_ro[case_idx] = used_ro
        case_rank[case_idx] = state_rank
        ctor_step_fn[ctor] = step_fn
        ctor_used_ro[ctor] = used_ro

        ro_binders = "".join(f" ({param.name} : {param.type})" for param in used_ro)
        ro_args = "".join(f" {param.name}" for param in used_ro)
        step_call = f"({step_fn}{ro_args})" if used_ro else step_fn

        lines.append(f"def {step_fn}{ro_binders} : {step_monad} := do")
        if uses_c:
            lines.append("  let c ← Bikeshed2Lean.currentChar")
        if uses_remaining:
            lines.append("  let remainingChars ← Bikeshed2Lean.remaining")
        if uses_mut_self:
            lines.append("  let machineState ← Bikeshed2Lean.getMachineState")
        for body_line in body_lines:
            lines.append("  " + body_line)
        lines.append("")
        # Prove `AdvancesAtMost` once per `<dd>` body so shared states reuse it cleanly!
        shared_count = sum(1 for _, _, state_rank2, case_idx2 in all_states if case_idx2 == case_idx and state_rank2 == state_rank)
        if shared_count > 1:
            lines.append(f"theorem {step_fn}_advances{ro_binders} : Bikeshed2Lean.AdvancesAtMost {state_type}.rank {state_rank} {step_call} := by")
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
    all_used_names = {part.name for plist in ctor_used_ro.values() for part in plist}
    disp_ro = [param for param in ro_candidates if param.name in all_used_names]
    disp_ro_binders = "".join(f" ({param.name} : {param.type})" for param in disp_ro)
    disp_ro_args = "".join(f" {param.name}" for param in disp_ro)

    lines.append(f"def {disp_fn}{disp_ro_binders} : {state_type} → {step_monad}")
    for ctor, _, _, _ in all_states:
        fn_name = ctor_step_fn[ctor]
        arg_s = "".join(f" {param.name}" for param in ctor_used_ro[ctor])
        lines.append(f"  | .{ctor} => {fn_name}{arg_s}")
    lines.append("")
    disp_expr = f"({disp_fn}{disp_ro_args})" if disp_ro else disp_fn
    lines.append(f"theorem {driver_base}_progress{disp_ro_binders} : Bikeshed2Lean.StepProgress {state_type}.rank (Bikeshed2Lean.getState >>= {disp_expr}) := by")
    lines.append("  apply Bikeshed2Lean.stepProgress_dispatch")
    lines.append("  intro state")
    lines.append("  cases state")
    for ctor, _, _, _ in all_states:
        arg_s = "".join(f" {param.name}" for param in ctor_used_ro[ctor])
        lines.append(f"  · exact {driver_base}_step_{ctor}_progress{arg_s}")
    lines.append("")

    # Top-level driver executing `pre_stmts` and calling `Bikeshed2Lean.runStateMachine`
    binders = " ".join(param.to_lean_binder() for param in params)
    pre_init_env = {param.name: param.name for param in params if not param.implicit and not param.instance}
    for param in params:
        if not param.implicit and not param.instance:
            pre_init_env[f"_ty_{param.name}"] = param.type
    pre_init_env["_pre_errors"] = "initErrors"
    pre_init_env[state_var] = init_state_expr
    pre_lines_raw, final_pre_env = _compile_driver_pre_stmts(
        pre_stmts,
        pre_init_env,
        expr_pre,
        registry,
        state_var=state_var,
        opt_init_params=opt_init_params,
    )
    uses_pre_errs = final_pre_env.get("_pre_errors_dirty") == "1"
    pre_lines = ([f"let initErrors : List {error_type} := []"] if uses_pre_errs else []) + pre_lines_raw
    err_init_expr = final_pre_env["_pre_errors"] if uses_pre_errs else "[]"
    final_input_v = final_pre_env.get(input_param_name, input_param_name)
    input_expr = (
        final_input_v
        if (input_param is not None and input_param.type == "List Char")
        else f"{final_input_v}.toList"
    )
    final_state_expr = final_pre_env.get(state_var, init_state_expr)
    if env_type == "Unit" and not env_fields:
        init_env_expr = "()"
    elif not env_fields:
        init_env_expr = "{ dummy := () }"
    else:
        field_inits = []
        for field_name, _, default_expr in env_fields:
            val_expr = final_pre_env.get(field_name, default_expr)
            field_inits.append(f"{field_name} := {val_expr}")
        init_env_expr = "{ " + ", ".join(field_inits) + " }"

    prog_expr = f"({driver_base}_progress{disp_ro_args})" if disp_ro else f"{driver_base}_progress"
    any_uses_inj = bool(inj_pname and inj_pname in all_used_names)

    def emit_driver_body() -> list[str]:
        driver_lines: list[str] = []
        for pre_line in pre_lines:
            driver_lines.append("  " + pre_line)
        driver_lines.append(f"  Bikeshed2Lean.runStateMachine {state_type}.rank (Bikeshed2Lean.getState >>= {disp_expr}) {prog_expr}")
        driver_lines.append(f"    {{ state := {final_state_expr}, env := {init_env_expr}, input := {input_expr}, pointer := 0, errors := {err_init_expr} }}")
        return driver_lines

    if inj_wrapper and inj_pname and injected_param_type and inj_target_symbol is not None:
        wrap_inj_b = f"({inj_pname} : {injected_param_type})" if any_uses_inj else f"(_ : {injected_param_type})"
        wrap_binders = f"{wrap_inj_b} {binders}".strip()
        lines.append(
            f"/-- Parameterized wrapper compiled from `{source}`:L{line} (`#{symbol.id}`).\n"
            f"Parameterizes `{registry.ref_for_lean(inj_target_symbol)}` via `{inj_pname}` so callers and proofs can substitute an alternative implementation. -/"
        )
        lines.append(f"def {inj_wrapper} {wrap_binders} : Bikeshed2Lean.StateMachineResult {error_type} {env_type} :=")
        lines.extend(emit_driver_body())
        lines.append("")
        default_target = registry.ref_for_lean(inj_target_symbol)
        if any(param.default is not None for param in inj_target_symbol.params):
            target_explicit_params = [param.name for param in inj_target_symbol.params if not param.implicit and not param.instance]
            default_target_arg = f"(fun {' '.join(target_explicit_params)} => {default_target} {' '.join(target_explicit_params)})"
        else:
            default_target_arg = default_target
        fwd_args = " ".join(param.name for param in params if not param.implicit and not param.instance)
        lines.append(f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`), using the default `{default_target}` implementation. -/")
        lines.append(f"def {symbol.local_name} {binders} : Bikeshed2Lean.StateMachineResult {error_type} {env_type} :=")
        lines.append(f"  {inj_wrapper} {default_target_arg}" + (f" {fwd_args}" if fwd_args else ""))
        lines.append("")
    else:
        lines.append(f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/")
        lines.append(f"def {symbol.local_name} {binders} : Bikeshed2Lean.StateMachineResult {error_type} {env_type} :=")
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


def _scope_tokens_to_dfn(tokens: list[Tok], dfn_id: str) -> list[Tok]:
    """When a paragraph defines multiple `<dfn>`s, narrow `toks` to the sentence containing `dfn_id`."""
    if sum(1 for token in tokens if token.kind == "dfn") <= 1:
        return tokens
    sentences: list[list[Tok]] = []
    cur: list[Tok] = []
    for token in tokens:
        if token.kind == "text":
            parts = re.split(r"(?<!\be\.g)(?<!\bi\.e)\.(?=\s|$)", token.val)
            for index_part, part in enumerate(parts):
                if index_part > 0:
                    if cur:
                        sentences.append(cur)
                    cur = []
                if part.strip():
                    cur.append(Tok("text", part))
        else:
            cur.append(token)
    if cur:
        sentences.append(cur)
    for s in sentences:
        if any(token.kind == "dfn" and token.meta.get("id") == dfn_id for token in s):
            return s
    return tokens


def compile_declarative_definition(
    p_el: Element,
    dfn_el: Element,
    symbol: Symbol,
    tail: list[Element],
    registry: SymbolRegistry,
    ignored_classes: frozenset[str],
    source: str,
) -> list[str]:
    """Compile a declarative `<p>` (or `<p>+<ul>`) predicate or single-sentence algorithm into Lean 4."""
    line = el_line(dfn_el) or el_line(p_el)
    tokens = _scope_tokens_to_dfn(tokenize_inline(p_el, ignored_classes), symbol.id)
    full_text = " ".join(token.val.lower() for token in tokens if token.kind in ("text", "ref"))
    text_only = " ".join(token.val.lower() for token in tokens if token.kind == "text")

    explicit_params_str = el_attr(dfn_el, "data-lean-params") or el_attr(p_el, "data-lean-params")
    explicit_ret = el_attr(dfn_el, "data-lean-ret") or el_attr(p_el, "data-lean-ret")
    elem_fn = el_attr(dfn_el, "data-lean-elem-fn") or el_attr(p_el, "data-lean-elem-fn")
    list_helper = el_attr(dfn_el, "data-lean-list-helper") or el_attr(p_el, "data-lean-list-helper")

    # 1. `<p>... if all/any of the following are true:</p> <ul>...</ul>`
    ul_els = [el for el in tail if el.tag == "ul"]
    if ul_els and ("all of the following" in text_only or "any of the following" in text_only):
        is_all = "all of the following" in text_only
        params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
        p_var = next((param.name for param in params if not param.implicit and not param.instance), "input")
        env = {param.name: param.name for param in params if not param.implicit and not param.instance}
        for param in params:
            if not param.implicit and not param.instance:
                env[f"_ty_{param.name}"] = param.type
        env["its"] = p_var
        env["_default_seq"] = p_var
        env["_ord_seq"] = p_var
        expr_compiler = ExprCompiler(registry, source)
        clauses: list[str] = []
        for li in direct_children(ul_els[0], "li", ignored_classes):
            li_p = direct_children(li, "p", ignored_classes)
            li_tokens = tokenize_inline(li_p[0] if li_p else li, ignored_classes)
            # Replace leading `its` with `<var>p_var</var>'s`
            li_tokens = _substitute_its(li_tokens, p_var)
            clauses.append(expr_compiler.compile_condition_tokens(li_tokens, env, el_line(li) or line))
        op = " && " if is_all else " || "
        symbol.params = params
        symbol.return_type = "Bool"
        symbol.type = " → ".join(param.type for param in params if param.type) + " → Bool"
        binders = " ".join(param.to_lean_binder() for param in params)
        out = [
            f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
            f"def {symbol.local_name} {binders} : Bool :=",
            f"  {op.join(f'({text_tc_map})' for text_tc_map in clauses)}",
        ]
        if list_helper and len(params) == 1 and params[0].type == "String":
            symbol.list_helper = bs_lean.qualifyLeanName(list_helper, registry.namespace)
            out.append("")
            out.append(f"def {list_helper} (chars : List Char) : Bool :=")
            out.append(f"  {symbol.local_name} (String.ofList chars)")
        return out

    # 1b. Fixed-length code-point predicate: `A <dfn> is <N> code points, of which <cond>`
    fixed_code_point_match = re.search(r"\bis\s+(one|two|three|four|five|six|seven|eight|\d+)\s+code\s+points,?\s+of\s+which\b", text_only)
    if fixed_code_point_match:
        raw_n = fixed_code_point_match.group(1)
        n_val = _WORD_TO_INT.get(raw_n, int(raw_n) if raw_n.isdigit() else 0)
        after_ow = ExprCompiler._tokens_after_regex(tokens, r"\bof\s+which\b")
        params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
        param_var = params[-1].name
        env = {param_var: param_var, f"_ty_{param_var}": params[-1].type, "_default_seq": param_var, "_ord_seq": param_var}
        expr_compiler = ExprCompiler(registry, source)
        cond_expr = expr_compiler.compile_condition_tokens(after_ow, env, line)
        symbol.params = params
        symbol.return_type = "Bool"
        symbol.type = f"{params[-1].type} → Bool"
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
            f"def {symbol.local_name} ({param_var} : {params[-1].type}) : Bool :=",
            f"  ({param_var}.toList.length == {n_val}) && ({cond_expr})",
        ]

    # 1c. Subtype predicate: `A <dfn> is a[n] <pred-ref>[,] of which <cond>`
    if re.search(r"\bof\s+which\b", text_only):
        before_ow = ExprCompiler._tokens_before_regex(tokens, r"\bof\s+which\b")
        after_ow = ExprCompiler._tokens_after_regex(tokens, r"\bof\s+which\b")
        dfn_i = next((i for i, token in enumerate(before_ow) if token.kind == "dfn"), -1)
        base_symbol: Symbol | None = None
        for token in before_ow[dfn_i + 1 :]:
            if token.kind == "ref":
                candidate = registry.resolve_token(token, line, required=False)
                if candidate is not None and candidate.kind in ("predicate", "set", "alias"):
                    base_symbol = candidate
                    break
        if base_symbol is not None and after_ow:
            params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
            param_var = params[-1].name
            env = {param_var: param_var, f"_ty_{param_var}": params[-1].type, "_default_seq": param_var, "_ord_seq": param_var}
            expr_compiler = ExprCompiler(registry, source)
            cond_expr = expr_compiler.compile_condition_tokens(after_ow, env, line)
            symbol.params = params
            symbol.return_type = "Bool"
            symbol.type = f"{params[-1].type} → Bool"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                f"def {symbol.local_name} ({param_var} : {params[-1].type}) : Bool :=",
                f"  ({registry.ref_for_lean(base_symbol)} {param_var}) && ({cond_expr})",
            ]

    # 2. Universal string predicate: `whose code points are all <set-expr>`
    if "whose" in text_only and "are all" in text_only:
        after_all = ExprCompiler._tokens_after_regex(tokens, r"\bare\s+all\b")
        if explicit_params_str:
            params = parse_lean_params(explicit_params_str)
        else:
            subj_type = _infer_declarative_subject_type(tokens, symbol.id, registry, line) or "String"
            params = [ParamSpec(name="input", type=subj_type)]
        explicit_param_list = explicit_params(params)
        param_var = explicit_param_list[-1].name
        param_var_type = explicit_param_list[-1].type
        use_sl = param_var_type != "String"
        pred_body = compile_set_expr(after_all, "char", False, registry, line, source, is_char_like=use_sl)
        seq_expr = f"(StringLike.toChars {param_var})" if use_sl else f"{param_var}.toList"
        symbol.params = params
        symbol.return_type = "Bool"
        symbol.type = format_function_type(params, "Bool")
        binders = format_params_signature(params)
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
            f"def {symbol.local_name} {binders} : Bool :=",
            f"  {seq_expr}.all (fun char => {pred_body})",
        ]

    # 3. Elementwise byte range shift: `increase/subtract each byte it contains, in the range 0xLO to 0xHI, inclusive, by 0xDELTA`
    if ("increase each" in text_only or "subtract each" in text_only) and "in the range" in text_only and "by" in text_only:
        byte_vals = [int(token.meta["int"]) for token in tokens if token.kind == "byte"]
        if len(byte_vals) == 3:
            low, high, delta = byte_vals
            op = "+" if "increase" in text_only else "-"
            if explicit_params_str:
                params = parse_lean_params(explicit_params_str)
            else:
                subj_type = _infer_declarative_subject_type(tokens, symbol.id, registry, line) or "List UInt8"
                params = [ParamSpec(name="input", type=subj_type)]
            param_var = params[-1].name
            return_type = explicit_ret or symbol.return_type or params[-1].type
            symbol.params = params
            symbol.return_type = return_type
            symbol.type = f"{params[-1].type} → {return_type}"
            shift_out: list[str] = []
            pv_is_sl_seq = seq_like_elem_type(params[-1].type, registry) is not None
            if elem_fn:
                symbol.elem_fn = bs_lean.qualifyLeanName(elem_fn, registry.namespace)
                shift_out.append(f"/-- Element-level helper for `{symbol.local_name}`, compiled from `{source}`:L{line} (`#{symbol.id}`). -/")
                shift_out.append(f"def {elem_fn} (byte : UInt8) : UInt8 :=")
                shift_out.append(f"  if 0x{low:02X} ≤ byte && byte ≤ 0x{high:02X} then byte {op} 0x{delta:02X} else byte")
                shift_out.append("")
                body_expr = f"Bikeshed2Lean.SeqLike.map {elem_fn} {param_var}" if pv_is_sl_seq else f"{param_var}.map {elem_fn}"
            else:
                fn_lam = f"(fun byte => if 0x{low:02X} ≤ byte && byte ≤ 0x{high:02X} then byte {op} 0x{delta:02X} else byte)"
                body_expr = f"Bikeshed2Lean.SeqLike.map {fn_lam} {param_var}" if pv_is_sl_seq else f"{param_var}.map {fn_lam}"
            shift_out.append(f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/")
            shift_out.append(f"def {symbol.local_name} ({param_var} : {params[-1].type}) : {return_type} :=")
            shift_out.append(f"  {body_expr}")
            return shift_out

    # 4. Range-to-range char map: `replace all <pred1> in the string with their corresponding code point in <pred2>`
    if "replace all" in text_only and "with their corresponding" in text_only:
        after_rep = ExprCompiler._tokens_after_regex(tokens, r"\breplace\s+all\b")
        pred_symbols: list[Symbol] = []
        for token in after_rep:
            if token.kind == "ref":
                resolved_symbol = registry.resolve_token(token, line, required=False)
                if resolved_symbol is not None and resolved_symbol.kind == "set":
                    pred_symbols.append(resolved_symbol)
        if len(pred_symbols) == 2 and pred_symbols[0].unit_meta and pred_symbols[1].unit_meta:
            range1 = pred_symbols[0].unit_meta.get("range")
            range2 = pred_symbols[1].unit_meta.get("range")
            if range1 and range2 and (range1[1] - range1[0]) == (range2[1] - range2[0]):
                diff = range2[0] - range1[0]
                pred1_fn = registry.ref_for_lean(pred_symbols[0])
                params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
                explicit_param_list = explicit_params(params)
                param_var = explicit_param_list[-1].name
                param_var_type = explicit_param_list[-1].type
                return_type = explicit_ret or param_var_type
                use_sl = param_var_type != "String"
                if use_sl:
                    shift_expr = f"CharLike.ofNat (CharLike.toNat char + {diff})" if diff >= 0 else f"CharLike.ofNat (CharLike.toNat char - {-diff})"
                else:
                    shift_expr = f"Char.ofNat (char.toNat + {diff})" if diff >= 0 else f"Char.ofNat (char.toNat - {-diff})"
                symbol.params = params
                symbol.return_type = return_type
                symbol.type = format_function_type(params, return_type)
                binders = format_params_signature(params)
                out = []
                if elem_fn:
                    symbol.elem_fn = bs_lean.qualifyLeanName(elem_fn, registry.namespace)
                    out.append(f"/-- Element-level helper for `{symbol.local_name}`, compiled from `{source}`:L{line} (`#{symbol.id}`). -/")
                    if use_sl:
                        out.append(f"def {elem_fn} {{CharType : Type}} [CharLike CharType] (char : CharType) : CharType :=")
                    else:
                        out.append(f"def {elem_fn} (char : Char) : Char :=")
                    out.append(f"  if {pred1_fn} char then {shift_expr} else char")
                    out.append("")
                    map_fn = elem_fn
                else:
                    map_fn = f"(fun char => if {pred1_fn} char then {shift_expr} else char)"
                out.append(f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/")
                out.append(f"def {symbol.local_name} {binders} : {return_type} :=")
                if use_sl:
                    out.append(f"  StringLike.ofChars ((StringLike.toChars {param_var}).map {map_fn})")
                else:
                    out.append(f"  String.ofList ({param_var}.toList.map {map_fn})")
                return out

    # 5. Pair + single char replacement (`replace every U+A U+B ... with a single U+C, and then replace every remaining U+D with a U+C`)
    if "replace every" in text_only and "and then replace every remaining" in text_only:
        code_points = [int(token.meta["int"]) for token in tokens if token.kind == "cp"]
        if len(code_points) == 5:
            c1, c2, rep1, rem_c, rep2 = code_points
            params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
            explicit_param_list = explicit_params(params)
            param_var = explicit_param_list[-1].name
            param_var_type = explicit_param_list[-1].type
            return_type = explicit_ret or param_var_type
            use_sl = param_var_type != "String"
            symbol.params = params
            symbol.return_type = return_type
            symbol.type = format_function_type(params, return_type)
            binders = format_params_signature(params)
            if use_sl:
                lc1 = code_point_literal_expr(c1, "", {}, force_char_like=True)
                lc2 = code_point_literal_expr(c2, "", {}, force_char_like=True)
                lrep1 = code_point_literal_expr(rep1, "", {}, force_char_like=True)
                lrep2 = code_point_literal_expr(rep2, "", {}, force_char_like=True)
                body = f"StringLike.ofChars ((Bikeshed2Lean.replacePair {lc1} {lc2} {lrep1} (StringLike.toChars {param_var})).map (fun char => if CharLike.toNat char == 0x{rem_c:04X} then {lrep2} else char))"
            else:
                body = f"String.ofList ((Bikeshed2Lean.replacePair {lean_char(c1)} {lean_char(c2)} {lean_char(rep1)} {param_var}.toList).map (fun char => if char == {lean_char(rem_c)} then {lean_char(rep2)} else char))"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                f"def {symbol.local_name} {binders} : {return_type} :=",
                f"  {body}",
            ]

    # 6. Collapse consecutive runs + trim (`replace any sequence of one or more consecutive ... that are <pred> with a single U+XXXX, and then remove any leading and trailing <pred>`)
    if "one or more consecutive" in text_only and "leading and trailing" in text_only:
        code_points = [int(token.meta["int"]) for token in tokens if token.kind == "cp"]
        pred_symbol = next(
            (s for token in tokens if token.kind == "ref" and (s := registry.resolve_token(token, line, required=False)) is not None and s.kind == "set"),
            None,
        )
        if code_points and pred_symbol is not None:
            pred_fn = registry.ref_for_lean(pred_symbol)
            if explicit_params_str:
                params = parse_lean_params(explicit_params_str)
            else:
                subj_type = _infer_declarative_subject_type(tokens, symbol.id, registry, line) or "String"
                params = [ParamSpec(name="input", type=subj_type)]
            explicit_param_list = explicit_params(params)
            param_var = explicit_param_list[-1].name
            param_var_type = explicit_param_list[-1].type
            return_type = explicit_ret or symbol.return_type or param_var_type
            use_sl = param_var_type != "String"
            symbol.params = params
            symbol.return_type = return_type
            symbol.type = format_function_type(params, return_type)
            binders = format_params_signature(params)
            if use_sl:
                loop_replacement = code_point_literal_expr(code_points[0], "", {}, force_char_like=True)
                body = f"StringLike.ofChars (Bikeshed2Lean.trimList {pred_fn} (Bikeshed2Lean.collapseRuns {pred_fn} {loop_replacement} (StringLike.toChars {param_var})))"
            else:
                body = f"String.ofList (Bikeshed2Lean.trimList {pred_fn} (Bikeshed2Lean.collapseRuns {pred_fn} {lean_char(code_points[0])} {param_var}.toList))"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                f"def {symbol.local_name} {binders} : {return_type} :=",
                f"  {body}",
            ]

    # 7. Strip leading and trailing `<pred>` (`remove all <pred> that are at the start or the end`)
    if "remove all" in text_only and "at the start or the end" in text_only:
        pred_symbol = next(
            (s for token in tokens if token.kind == "ref" and (s := registry.resolve_token(token, line, required=False)) is not None and s.kind == "set"),
            None,
        )
        if pred_symbol is not None:
            pred_fn = registry.ref_for_lean(pred_symbol)
            params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
            explicit_param_list = explicit_params(params)
            param_var = explicit_param_list[-1].name
            param_var_type = explicit_param_list[-1].type
            return_type = explicit_ret or param_var_type
            use_sl = param_var_type != "String"
            symbol.params = params
            symbol.return_type = return_type
            symbol.type = format_function_type(params, return_type)
            binders = format_params_signature(params)
            if use_sl:
                body = f"StringLike.ofChars (Bikeshed2Lean.trimList {pred_fn} (StringLike.toChars {param_var}))"
            else:
                body = f"String.ofList (Bikeshed2Lean.trimList {pred_fn} {param_var}.toList)"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                f"def {symbol.local_name} {binders} : {return_type} :=",
                f"  {body}",
            ]

    # 8. Replace any `<pred>` with `U+XXXX`
    if "replace any" in text_only and "with" in text_only:
        code_points = [int(token.meta["int"]) for token in tokens if token.kind == "cp"]
        pred_symbol = next(
            (s for token in tokens if token.kind == "ref" and (s := registry.resolve_token(token, line, required=False)) is not None and s.kind == "set"),
            None,
        )
        if code_points and pred_symbol is not None:
            pred_fn = registry.ref_for_lean(pred_symbol)
            if explicit_params_str:
                params = parse_lean_params(explicit_params_str)
            else:
                subj_type = _infer_declarative_subject_type(tokens, symbol.id, registry, line) or "String"
                params = [ParamSpec(name="input", type=subj_type)]
            explicit_param_list = explicit_params(params)
            param_var = explicit_param_list[-1].name
            param_var_type = explicit_param_list[-1].type
            return_type = explicit_ret or symbol.return_type or param_var_type
            symbol.params = params
            symbol.return_type = return_type
            symbol.type = format_function_type(params, return_type)
            binders = format_params_signature(params)
            if param_var_type == "String" and return_type == "String":
                body = f"String.ofList ({param_var}.toList.map (fun char => if {pred_fn} char then {lean_char(code_points[0])} else char))"
            elif param_var_type != "String" and return_type == "String":
                # Cross-representation conversion from a `StringLike` source into Lean `String`.
                body = f"String.ofList ((StringLike.toChars {param_var}).map (fun char => if {pred_fn} char then {lean_char(code_points[0])} else Char.ofNat (CharLike.toNat char)))"
            else:
                loop_replacement = code_point_literal_expr(code_points[0], "", {}, force_char_like=True)
                body = f"StringLike.ofChars ((StringLike.toChars {param_var}).map (fun char => if {pred_fn} char then {loop_replacement} else char))"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                f"def {symbol.local_name} {binders} : {return_type} :=",
                f"  {body}",
            ]

    # 9. Remove any `U+XXXX` [and `U+YYYY`]
    if "remove any" in text_only:
        code_points = [int(token.meta["int"]) for token in tokens if token.kind == "cp"]
        if code_points:
            params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="input", type="String")]
            explicit_param_list = explicit_params(params)
            param_var = explicit_param_list[-1].name
            param_var_type = explicit_param_list[-1].type
            return_type = explicit_ret or param_var_type
            use_sl = param_var_type != "String"
            symbol.params = params
            symbol.return_type = return_type
            symbol.type = format_function_type(params, return_type)
            binders = format_params_signature(params)
            if use_sl:
                cond = " || ".join(f"CharLike.toNat char == 0x{code_point:04X}" for code_point in code_points)
                body = f"StringLike.ofChars ((StringLike.toChars {param_var}).filter (fun char => !({cond})))"
            else:
                cond = " || ".join(f"char == {lean_char(code_point)}" for code_point in code_points)
                body = f"String.ofList ({param_var}.toList.filter (fun char => !({cond})))"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                f"def {symbol.local_name} {binders} : {return_type} :=",
                f"  {body}",
            ]

    # 10. Value-preserving sequence conversion (`whose code points have the same values as the values of <v>'s bytes` or inverse)
    if "have the same" in text_only and "in the same order" in text_only:
        params = parse_lean_params(explicit_params_str) if explicit_params_str else _infer_params_from_tokens(tokens, registry, line)
        input_var = next((token.val for token in tokens if token.kind == "var"), "input")
        cand_ret_10 = explicit_ret or symbol.return_type or ""
        is_encode_to_u8 = "return a" in text_only and (
            "byte sequence" in full_text.split("return a", 1)[1]
            or seq_like_elem_type(cand_ret_10, registry) == "UInt8"
            or list_elem_type(cand_ret_10, registry) == "UInt8"
        )
        if is_encode_to_u8:
            if not params:
                params = [ParamSpec(name=sanitize_ident(input_var), type="String")]
            explicit_param_list = explicit_params(params)
            param_var = explicit_param_list[-1].name
            param_var_type = explicit_param_list[-1].type
            return_type = explicit_ret or symbol.return_type or "List UInt8"
            in_ref = registry.find_refined_type(param_var_type)
            symbol.params = params
            symbol.return_type = return_type
            symbol.type = format_function_type(params, return_type)
            binders = format_params_signature(params)
            if in_ref is not None and (in_ref.refined_base or "String") == "String":
                body = f"{param_var}.val.toList.map (fun char => UInt8.ofNat char.toNat)"
            elif param_var_type != "String":
                body = f"(StringLike.toChars {param_var}).map (fun char => UInt8.ofNat (CharLike.toNat char))"
            else:
                body = f"{param_var}.toList.map (fun char => UInt8.ofNat char.toNat)"
            if seq_like_elem_type(return_type, registry) is not None:
                body = f"Bikeshed2Lean.SeqLike.ofList ({body})"
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                f"def {symbol.local_name} {binders} : {return_type} :=",
                f"  {body}",
            ]
        if not params:
            params = [ParamSpec(name=sanitize_ident(input_var), type="List UInt8")]
        param_var = params[-1].name
        param_list_expr = f"(Bikeshed2Lean.SeqLike.toList {param_var})" if seq_like_elem_type(params[-1].type, registry) is not None else param_var
        return_type = explicit_ret or symbol.return_type or "String"
        symbol.params = params
        symbol.return_type = return_type
        symbol.type = format_function_type(params, return_type)
        out_ref = registry.find_refined_type(return_type)
        if out_ref is not None and (out_ref.refined_base or "String") == "String":
            preds = registry.collect_transitive_pred_deps([out_ref.local_name])
            uses_sl = False
            uses_char_like = False
            for pred_name in preds:
                ref_pred_symbol = registry.by_local_name.get(pred_name)
                if ref_pred_symbol is not None:
                    string_like_type, text_tc_map = extract_text_typeclasses(ref_pred_symbol.params)
                    if string_like_type:
                        uses_sl = True
                    if text_tc_map:
                        uses_char_like = True
            simp_items: list[str] = list(preds)
            if uses_sl:
                simp_items.append("Bikeshed2Lean.StringLike.toChars_string")
            simp_items.extend(["String.toList_ofList", "List.all_eq_true", "List.mem_map"])
            if uses_char_like:
                simp_items.append("Bikeshed2Lean.CharLike.toNat_char")
            simp_items.extend(["Bool.and_eq_true", "decide_eq_true_eq"])
            return [
                f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                f"def {symbol.local_name} ({param_var} : {params[-1].type}) : {return_type} :=",
                f"  ⟨String.ofList ({param_list_expr}.map (fun byte => Char.ofNat byte.toNat)), by",
                f"    simp only [{', '.join(simp_items)}]",
                "    rintro _ ⟨byte, _, rfl⟩",
                "    rw [Bikeshed2Lean.char_ofNat_uint8_toNat]",
                "    have := byte.toNat_lt",
                "    omega⟩",
            ]
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
            f"def {symbol.local_name} ({param_var} : {params[-1].type}) : {return_type} :=",
            f"  String.ofList ({param_list_expr}.map (fun byte => Char.ofNat byte.toNat))",
        ]

    # 11. Single-sentence `return <expr>` (including byte hex formatting `<cp> followed by two <upper-hex-ref>`)
    if re.search(r"\breturn\b", text_only):
        after_ret = ExprCompiler._tokens_after_regex(tokens, r"\breturn\b")
        after_text = " ".join(token.val.lower() for token in after_ret if token.kind in ("text", "ref"))
        code_points = [int(token.meta["int"]) for token in after_ret if token.kind == "cp"]
        if len(code_points) == 1 and "followed by two" in after_text and "hex" in after_text:
            params = parse_lean_params(explicit_params_str) if explicit_params_str else [ParamSpec(name="byte", type="UInt8")]
            param_var = params[-1].name
            is_upper = "upper" in after_text
            hex_fn = "Bikeshed2Lean.upperHexDigitChar" if is_upper else "Bikeshed2Lean.lowerHexDigitChar"
            hex_lem = "Bikeshed2Lean.upperHexDigitChar_toNat_le" if is_upper else "Bikeshed2Lean.lowerHexDigitChar_toNat_le"
            return_type = explicit_ret or symbol.return_type or "String"
            ret_ref = registry.find_refined_type(return_type)
            symbol.params = params
            symbol.return_type = return_type
            symbol.type = f"{params[-1].type} → {return_type}"
            out = []
            if list_helper:
                symbol.list_helper = bs_lean.qualifyLeanName(list_helper, registry.namespace)
                out.append(f"def {list_helper} ({param_var} : {params[-1].type}) : List Char :=")
                out.append(f"  [{lean_char(code_points[0])}, {hex_fn} ({param_var}.toNat / 16), {hex_fn} ({param_var}.toNat % 16)]")
                out.append("")
                raw_str = f"String.ofList ({list_helper} {param_var})"
            else:
                raw_str = f"String.ofList [{lean_char(code_points[0])}, {hex_fn} ({param_var}.toNat / 16), {hex_fn} ({param_var}.toNat % 16)]"
            out.append(f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/")
            out.append(f"def {symbol.local_name} ({param_var} : {params[-1].type}) : {return_type} :=")
            if ret_ref is not None and (ret_ref.refined_base or "String") == "String":
                _, full_simps = _refinement_simp_items(registry, [registry.ref_for_lean(ret_ref)])
                simp_list = ([list_helper] if list_helper else []) + full_simps + [
                    "String.toList_ofList",
                    "List.all_cons",
                    "List.all_nil",
                    "Bool.and_true",
                    "Bool.and_eq_true",
                    "decide_eq_true_eq",
                ]
                out.append(f"  ⟨{raw_str}, by")
                out.append(f"    have byteBound := {param_var}.toNat_lt")
                out.append(f"    have highHexBound := {hex_lem} ({param_var}.toNat / 16) (by omega)")
                out.append(f"    have lowHexBound := {hex_lem} ({param_var}.toNat % 16) (by omega)")
                out.append(f"    simp only [{', '.join(simp_list)}]")
                out.append("    refine ⟨by decide, ?_, ?_⟩ <;> omega⟩")
            else:
                out.append(f"  {raw_str}")
            return out

        params = parse_lean_params(explicit_params_str) if explicit_params_str else _infer_params_from_tokens(tokens, registry, line)
        return_type = explicit_ret or symbol.return_type or ""
        env = {param.name: param.name for param in params if not param.implicit and not param.instance}
        for param in params:
            if not param.implicit and not param.instance:
                env[f"_ty_{param.name}"] = param.type
        init_text_typeclass_env(env, params, return_type)
        expr_compiler = ExprCompiler(registry, source)
        expr_expr = expr_compiler.compile_expr(after_ret, env, line)
        symbol.params = params
        symbol.return_type = return_type
        if return_type:
            symbol.type = format_function_type(params, return_type)
        binders = " ".join(param.to_lean_binder() for param in params)
        ret_part = f" : {return_type}" if return_type else ""
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
            f"def {symbol.local_name}" + (f" {binders}" if binders else "") + f"{ret_part} :=",
            f"  {expr_expr}",
        ]

    # 12. One-sentence `for each` universal predicate (`if, for each <item> of <seq>, <cond>`) OR creation/mutation
    if re.search(r"\bfor\s+each\b", full_text):
        params = parse_lean_params(explicit_params_str) if explicit_params_str else _infer_params_from_tokens(tokens, registry, line)
        exp_params = [param for param in params if not param.implicit and not param.instance]
        if exp_params:
            fe_idx = next(
                (i for i, token in enumerate(tokens) if token.kind in ("text", "ref") and re.search(r"\bfor\s+each\b", token.val, flags=re.I)),
                -1,
            )
            if fe_idx >= 0:
                pre_tokens = tokens[:fe_idx]
                fe_tokens = list(tokens[fe_idx:])
                if fe_tokens[0].kind == "text":
                    fe_match = re.search(r"\bfor\s+each\b", fe_tokens[0].val, flags=re.I)
                    assert fe_match is not None
                    pre_tail = fe_tokens[0].val[: fe_match.start()].strip()
                    if pre_tail:
                        pre_tokens.append(Tok("text", pre_tail))
                    fe_tokens[0] = Tok("text", fe_tokens[0].val[fe_match.start() :].strip())
                # Keep only the first sentence in `fe_toks`
                fe_sent: list[Tok] = []
                for token in fe_tokens:
                    if token.kind == "text" and "." in token.val:
                        before_dot = token.val.split(".", 1)[0].strip()
                        if before_dot:
                            fe_sent.append(Tok("text", before_dot))
                        break
                    fe_sent.append(token)

                pre_text = " ".join(token.val.lower() for token in pre_tokens if token.kind in ("text", "ref"))
                is_univ_pred = (
                    (explicit_ret == "Bool" or symbol.return_type == "Bool" or symbol.kind == "predicate")
                    and bool(re.search(r"\bif,?\s*$", pre_text))
                )
                if is_univ_pred:
                    # `if, for each <item> of <seq>, <cond>` -> `seq.all (fun item => cond)`
                    imp_parser = ImperativeParser(registry, ignored_classes, source)
                    split_idx = next((i for i, token in enumerate(fe_sent) if token.kind == "text" and "," in token.val and i >= 1), -1)
                    if split_idx >= 0:
                        t_sp = fe_sent[split_idx]
                        prefix_clause, post_c = t_sp.val.split(",", 1)
                        header = fe_sent[:split_idx] + ([Tok("text", prefix_clause.strip())] if prefix_clause.strip() else [])
                        cond_tokens = ([Tok("text", post_c.strip())] if post_c.strip() else []) + fe_sent[split_idx + 1 :]
                        vars_, seq_tokens = imp_parser._parse_foreach_header(header, line)
                        env = {param.name: param.name for param in exp_params}
                        for param in exp_params:
                            env[f"_ty_{param.name}"] = param.type
                        expr_compiler = ExprCompiler(registry, source)
                        seq_expr = expr_compiler.compile_expr(seq_tokens, env, line)
                        lean_var = sanitize_ident(vars_[0])
                        env[vars_[0]] = lean_var
                        cond_expr = expr_compiler.compile_condition_tokens(cond_tokens, env, line)
                        symbol.params = params
                        symbol.return_type = "Bool"
                        binders = " ".join(param.to_lean_binder() for param in params)
                        return [
                            f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                            f"def {symbol.local_name} {binders} : Bool :=",
                            f"  ({seq_expr}).all (fun {lean_var} => {cond_expr})",
                        ]

                pre_stmts: list[Stmt] = []
                ret_var = exp_params[0].name
                dfn_idx = next((i for i, token in enumerate(pre_tokens) if token.kind == "dfn"), 0)
                after_dfn_pre = pre_tokens[dfn_idx + 1 :]
                after_dfn_text = " ".join(token.val.lower() for token in after_dfn_pre if token.kind in ("text", "ref"))
                if re.search(r"\bcreat(?:e|ing)\s+a\s+new\b", after_dfn_text):
                    created_after = ExprCompiler._tokens_after_regex(after_dfn_pre, r"\bcreat(?:e|ing)\s+a\s+new\b")
                    char_var = next((token.val for token in created_after if token.kind == "var"), None)
                    c_ref = next((token for token in created_after if token.kind == "ref"), None)
                    if char_var:
                        ret_var = char_var
                        init_expr = [Tok("text", "an empty"), c_ref] if c_ref is not None else [Tok("text", "empty list")]
                        pre_stmts.append(Stmt("let", {"vars": [char_var], "expr": init_expr, "var_types": {}}, line))
                elif re.search(r"\bas\b", after_dfn_text):
                    before_as = ExprCompiler._tokens_before_regex(after_dfn_pre, r"\bas\b")
                    after_as = ExprCompiler._tokens_after_regex(after_dfn_pre, r"\bas\b")
                    char_var = next((token.val for token in after_as if token.kind == "var"), None)
                    clone_tokens = ExprCompiler._tokens_after_regex(before_as, r"\bresult\s+of\b") or before_as
                    if char_var and clone_tokens:
                        ret_var = char_var
                        pre_stmts.append(Stmt("let", {"vars": [char_var], "expr": clone_tokens, "var_types": {}}, line))

                imp_parser = ImperativeParser(registry, ignored_classes, source)
                fe_stmts = imp_parser._parse_flat_tokens(fe_sent, line)
                all_stmts = pre_stmts + fe_stmts + [Stmt("return", {"expr": [Tok("var", ret_var)]}, line)]
                return_type = explicit_ret or symbol.return_type or exp_params[0].type
                symbol.params = params
                symbol.return_type = return_type
                init_env = {param.name: param.name for param in exp_params}
                init_types = {param.name: param.type for param in exp_params}
                imp_compiler = ImperativeCompiler(registry, ExprCompiler(registry, source), source, effect="pure", ret_type=return_type)
                body_lines = imp_compiler.compile_body(all_stmts, init_env, init_types)
                binders = " ".join(param.to_lean_binder() for param in params)
                out = [
                    f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                    *format_def_body(f"def {symbol.local_name} {binders} : {return_type} :=", body_lines),
                ]
                return out

    # 13. One-sentence `mut-pos` / `mut-self` wrapper (`To <dfn> ... given <args>, <stmt>.`)
    effective_decl = el_attr(dfn_el, "data-lean-effect") or el_attr(p_el, "data-lean-effect") or symbol.effect
    if effective_decl in ("mut-pos", "mut-self"):
        params = parse_lean_params(explicit_params_str) if explicit_params_str else _infer_params_from_tokens(tokens, registry, line)
        exp_params = [param for param in params if not param.implicit and not param.instance]
        if exp_params:
            dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn"), 0)
            after_dfn = tokens[dfn_idx + 1 :]
            after_comma = ExprCompiler._tokens_after_regex(after_dfn, r",")
            sent1: list[Tok] = []
            for token in after_comma:
                if token.kind == "text" and "." in token.val:
                    pre_dot = token.val.split(".", 1)[0].strip()
                    if pre_dot:
                        sent1.append(Tok("text", pre_dot))
                    break
                sent1.append(token)
            if sent1:
                imp_parser = ImperativeParser(registry, ignored_classes, source)
                call_stmts = imp_parser._parse_flat_tokens(sent1, line)
                init_env = {param.name: param.name for param in exp_params}
                init_types = {param.name: param.type for param in exp_params}
                init_text_typeclass_env(init_env, params, explicit_ret or symbol.return_type or "")
                symbol.params = params
                symbol.effect = effective_decl
                if effective_decl == "mut-self":
                    return_type = explicit_ret or symbol.return_type or exp_params[0].type
                    self_var = exp_params[0].name
                    symbol.return_type = return_type
                    imp_compiler = ImperativeCompiler(
                        registry,
                        ExprCompiler(registry, source),
                        source,
                        effect="mut-self",
                        ret_type=return_type,
                        mut_self_var=self_var,
                        mut_self_type=exp_params[0].type,
                        non_ctx_params=exp_params,
                    )
                    body_lines = imp_compiler.compile_body(call_stmts, init_env, init_types)
                    full_ret = imp_compiler._full_return_type()
                    binders = " ".join(param.to_lean_binder() for param in params)
                    out = [
                        f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                        *format_def_body(f"def {symbol.local_name} {binders} : {full_ret} :=", body_lines),
                    ]
                    return out

                return_type = explicit_ret or symbol.return_type or "Unit"
                pos_var = exp_params[-1].name
                symbol.return_type = return_type
                imp_compiler = ImperativeCompiler(registry, ExprCompiler(registry, source), source, effect="mut-pos", ret_type=return_type, mut_pos_var=pos_var)
                body_lines = imp_compiler.compile_body(call_stmts, init_env, init_types)
                full_ret = imp_compiler._full_return_type()
                binders = " ".join(param.to_lean_binder() for param in params)
                out = [
                    f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                    *format_def_body(f"def {symbol.local_name} {binders} : {full_ret} :=", body_lines),
                ]
                # If this delegates to a `collect_while` symbol with a fixed predicate, emit `@[simp]` `_eq` lemma!
                if len(call_stmts) == 1 and call_stmts[0].kind == "call_stmt":
                    called_symbol: Symbol = call_stmts[0].data["sym"]
                    if called_symbol.unit_meta and called_symbol.unit_meta.get("collect_while"):
                        p_expr = imp_compiler._extract_inline_char_pred(call_stmts[0].data["toks"], init_env, line) or called_symbol.unit_meta.get("fixed_pred")
                        if p_expr and len(exp_params) >= 2:
                            seq_param = exp_params[-2]
                            seq_list_expr = to_chars_expr(seq_param.name, seq_param.type, init_env)
                            arg_names = " ".join(param.name for param in exp_params)
                            symbol.unit_meta = {
                                "collect_while_skip": p_expr,
                                "seq_is_string": (seq_param.type == "String"),
                                "seq_is_string_like": is_string_like_type(seq_param.type, init_env),
                            }
                            out.append("")
                            out.append(f"@[simp] theorem {symbol.local_name}_eq {binders} :")
                            out.append(f"    {symbol.local_name} {arg_names} = (Bikeshed2Lean.collectWhile ({p_expr}) {seq_list_expr} {pos_var}).2 := rfl")
                return out

    # 14. Single-sentence predicate: `A <T> [<var>] <dfn> ... if <cond>`
    if re.search(r"\bif\b", text_only):
        after_if = ExprCompiler._tokens_after_regex(tokens, r"\bif\b")
        params = parse_lean_params(explicit_params_str) if explicit_params_str else _infer_params_from_tokens(tokens, registry, line)
        if not params:
            dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn"), len(tokens))
            lean_type = "String"
            for token in tokens[:dfn_idx]:
                if token.kind == "ref":
                    resolved_symbol = registry.resolve_token(token, line, required=False)
                    if resolved_symbol is not None and resolved_symbol.value_type:
                        lean_type = resolved_symbol.value_type
                        break
                    if resolved_symbol is not None and resolved_symbol.kind in ("type", "struct", "enum"):
                        lean_type = registry.ref_for_lean(resolved_symbol)
                        break
            params = [ParamSpec(name="value", type=lean_type)]
        p_var = next((param.name for param in params if not param.implicit and not param.instance), "value")
        env = {param.name: param.name for param in params if not param.implicit and not param.instance}
        for param in params:
            if not param.implicit and not param.instance:
                env[f"_ty_{param.name}"] = param.type
        init_text_typeclass_env(env, params, "Bool")
        cond_tokens = _substitute_its(after_if, p_var)
        expr_compiler = ExprCompiler(registry, source)
        cond_expr = expr_compiler.compile_condition_tokens(cond_tokens, env, line)
        symbol.params = params
        symbol.return_type = "Bool"
        symbol.type = format_function_type(params, "Bool")
        if len(explicit_params(params)) == 1:
            sf_match = re.match(
                rf"^\(?[A-Za-z_][A-Za-z0-9_.']*\s+{re.escape(p_var)}\.([A-Za-z_][A-Za-z0-9_']*)\)?$",
                cond_expr.strip(),
            )
            if sf_match:
                symbol.unit_meta = dict(symbol.unit_meta or {})
                symbol.unit_meta["single_field_pred"] = sf_match.group(1)
        binders = " ".join(param.to_lean_binder() for param in params)
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
            f"def {symbol.local_name} {binders} : Bool :=",
            f"  {cond_expr}",
        ]

    # 15. Single-sentence `A <T> is a <dfn> that is <cond>` or `A <dfn> is a <T> that is <cond>`
    if re.search(r"\bthat\s+is\b", text_only):
        after_that = ExprCompiler._tokens_after_regex(tokens, r"\bthat\s+is\b")
        if explicit_params_str:
            params = parse_lean_params(explicit_params_str)
        else:
            subj_type = _infer_declarative_subject_type(tokens, symbol.id, registry, line) or "String"
            params = [ParamSpec(name="input", type=subj_type)]
        param_var = params[-1].name
        env = {param_var: param_var, f"_ty_{param_var}": params[-1].type}
        expr_compiler = ExprCompiler(registry, source)
        cond_expr = expr_compiler.compile_condition_tokens([Tok("var", param_var), Tok("text", "is")] + after_that, env, line)
        symbol.params = params
        symbol.return_type = "Bool"
        symbol.type = f"{params[-1].type} → Bool"
        return [
            f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
            f"def {symbol.local_name} ({param_var} : {params[-1].type}) : Bool :=",
            f"  {cond_expr}",
        ]

    # 16. General single-sentence definition: `The <dfn> ... is <expr>.`
    #     (or disjunctive predicate `<dfn> is A or B [or ...].` for arbitrary types)
    dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn"), None)
    if dfn_idx is not None:
        after_dfn = tokens[dfn_idx + 1 :]
        after_is = ExprCompiler._tokens_after_regex(after_dfn, r"\bis\b")
        if after_is:
            # Strip trailing second sentence if any
            is_sent: list[Tok] = []
            for token in after_is:
                if token.kind == "text" and "." in token.val:
                    pre_dot = token.val.split(".", 1)[0].strip()
                    if pre_dot:
                        is_sent.append(Tok("text", pre_dot))
                    break
                is_sent.append(token)
            if is_sent:
                if symbol.kind == "predicate" or explicit_ret == "Bool" or symbol.return_type == "Bool":
                    params = parse_lean_params(explicit_params_str) if explicit_params_str else []
                    if not params:
                        inferred_type = ""
                        for token in is_sent:
                            if token.kind == "ref":
                                resolved_symbol = registry.resolve_token(token, line, required=False)
                                if resolved_symbol is not None:
                                    inferred_type = resolved_symbol.type or resolved_symbol.return_type or resolved_symbol.member_of or ""
                                    if inferred_type:
                                        break
                        params = [ParamSpec(name="value", type=inferred_type or "String")]
                    exp_params = [param for param in params if not param.implicit and not param.instance]
                    param_var = exp_params[-1].name
                    env = {param.name: param.name for param in exp_params}
                    for param in exp_params:
                        env[f"_ty_{param.name}"] = param.type
                    init_text_typeclass_env(env, params, "Bool")
                    expr_compiler = ExprCompiler(registry, source)
                    cond_expr = expr_compiler.compile_condition_tokens([Tok("var", param_var), Tok("text", "is")] + is_sent, env, line)
                    symbol.params = params
                    symbol.return_type = "Bool"
                    symbol.type = format_function_type(params, "Bool")
                    binders = " ".join(param.to_lean_binder() for param in params)
                    return [
                        f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                        f"def {symbol.local_name} {binders} : Bool :=",
                        f"  {cond_expr}",
                    ]
                params = parse_lean_params(explicit_params_str) if explicit_params_str else _infer_params_from_tokens(tokens[: dfn_idx + len(after_dfn) - len(after_is) + 1], registry, line)
                exp_params = [param for param in params if not param.implicit and not param.instance]
                env = {param.name: param.name for param in exp_params}
                for param in exp_params:
                    env[f"_ty_{param.name}"] = param.type
                return_type = explicit_ret or symbol.return_type or ""
                init_text_typeclass_env(env, params, return_type)
                expr_compiler = ExprCompiler(registry, source)
                expr_expr = expr_compiler.compile_expr(is_sent, env, line)
                symbol.params = params
                symbol.return_type = return_type
                binders = " ".join(param.to_lean_binder() for param in params)
                ret_part = f" : {return_type}" if return_type else ""
                return [
                    f"/-- Compiled from `{source}`:L{line} (`#{symbol.id}`). -/",
                    f"def {symbol.local_name}" + (f" {binders}" if binders else "") + f"{ret_part} :=",
                    f"  {expr_expr}",
                ]

    raise CompileError(
        f"Unrecognized declarative definition for '{symbol.local_name}': {tokens_to_str(tokens)}",
        source=source,
        line=line,
    )


def _substitute_its(tokens: list[Tok], var_name: str) -> list[Tok]:
    """Replace possessive `its` / `it` in single-subject predicates with `<var>var_name</var>`."""
    out: list[Tok] = []
    for token in tokens:
        if token.kind == "text":
            parts = re.split(r"(\bits\b)", token.val, flags=re.I)
            for part in parts:
                if not part:
                    continue
                if part.lower() == "its":
                    out.append(Tok("var", var_name))
                    out.append(Tok("text", "'s"))
                else:
                    out.append(Tok("text", part))
        else:
            out.append(token)
    return out


def _resolve_symbol_as_lean_type(resolved_symbol: Symbol, registry: SymbolRegistry) -> str:
    """Resolve a symbol referenced in type position to its Lean type expression."""
    if resolved_symbol.field_name is not None:
        return ""
    lean_type = ""
    if resolved_symbol.refined_type:
        lean_type = registry.ref_for_lean_refined(resolved_symbol)
    elif resolved_symbol.value_type:
        lean_type = resolved_symbol.value_type
    elif resolved_symbol.kind in ("type", "struct", "enum", "sum", "set-family"):
        lean_type = registry.ref_for_lean(resolved_symbol)
    if (
        lean_type
        and resolved_symbol.spec == registry.current_spec
        and registry.namespace
        and lean_type.startswith(registry.namespace + ".")
        and "." not in lean_type[len(registry.namespace) + 1 :]
    ):
        return lean_type[len(registry.namespace) + 1 :]
    return lean_type


def _resolve_plain_type_phrase(raw: str, registry: SymbolRegistry, *, allow_parameterized: bool = False) -> tuple[str, Symbol | None]:
    """Resolve a plain-text type phrase against `reg.by_text` (handling simple English plurals) and Lean primitives."""
    cleaned = re.sub(
        r"^(?:a|an|the|optional|fallback|new|given|other|particular|delimiter|associated)\s+",
        "",
        raw.strip().lower(),
    ).strip()
    while True:
        next_cleaned = re.sub(
            r"^(?:a|an|the|optional|fallback|new|given|other|particular|delimiter|associated)\s+",
            "",
            cleaned,
        ).strip()
        if next_cleaned == cleaned:
            break
        cleaned = next_cleaned
    if not cleaned:
        return "", None

    def _lookup_text(candidate: str) -> tuple[str, Symbol | None]:
        # Prefer local spec symbols, then imported specs.
        ordered_symbols: list[Symbol] = list(registry.by_text.get((registry.current_spec, candidate), []))
        for (spec_name, text_kind), slist in registry.by_text.items():
            if text_kind == candidate and spec_name != registry.current_spec:
                ordered_symbols.extend(slist)
        for resolved_symbol in ordered_symbols:
            if not allow_parameterized and (resolved_symbol.type == "List" or resolved_symbol.manual == "List"):
                continue
            lean_type = _resolve_symbol_as_lean_type(resolved_symbol, registry)
            if lean_type:
                return lean_type, resolved_symbol
        return "", None

    candidates = [cleaned]
    if cleaned.endswith("ies") and len(cleaned) > 3:
        candidates.append(cleaned[:-3] + "y")
    if cleaned.endswith("es") and len(cleaned) > 2:
        candidates.append(cleaned[:-2])
    if cleaned.endswith("s") and len(cleaned) > 1:
        candidates.append(cleaned[:-1])
    for candidate in candidates:
        lean_type, resolved_symbol = _lookup_text(candidate)
        if lean_type:
            return lean_type, resolved_symbol
    # Try longest trailing phrase (e.g. `fallback codec` -> `codec`)
    words = cleaned.split()
    for start in range(1, len(words)):
        sub = " ".join(words[start:])
        sub_cands = [sub]
        if sub.endswith("s") and len(sub) > 1:
            sub_cands.append(sub[:-1])
        for singular_cand in sub_cands:
            lean_type, resolved_symbol = _lookup_text(singular_cand)
            if lean_type:
                return lean_type, resolved_symbol
    if re.search(r"\bboolean\b", cleaned):
        return "Bool", None
    if re.search(r"\bstring\b", cleaned):
        return "String", None
    if re.search(r"\bnon-?negative\s+integer\b", cleaned):
        return "Nat", None
    return "", None


def _resolve_var_name_type(var_name: str, registry: SymbolRegistry) -> str:
    """Resolve a bare `<var>` identifier (e.g. `tokenSet`, `record`) against concrete registered types."""
    norm = re.sub(r"[^a-z0-9]", "", var_name.lower())
    if not norm:
        return ""
    # Split camelCase / snake_case into words for exact match first (prefer local spec)
    spaced = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", var_name).replace("_", " ").lower().strip()
    for key in (spaced, spaced.replace(" ", "-")):
        cand_symbols: list[Symbol] = list(registry.by_text.get((registry.current_spec, key), []))
        for (spec_name, text_kind), slist in registry.by_text.items():
            if text_kind == key and spec_name != registry.current_spec:
                cand_symbols.extend(slist)
        for resolved_symbol in cand_symbols:
            if resolved_symbol.type == "List" or resolved_symbol.manual == "List":
                continue
            if resolved_symbol.kind in ("struct", "enum", "sum", "set-family") or (resolved_symbol.kind == "type" and resolved_symbol.manual != "String"):
                lean_type = _resolve_symbol_as_lean_type(resolved_symbol, registry)
                if lean_type:
                    return lean_type
    matches: list[str] = []
    for (_, text_key), symbols in registry.by_text.items():
        if re.sub(r"[^a-z0-9]", "", text_key) != norm:
            continue
        for resolved_symbol in symbols:
            if resolved_symbol.type == "List" or resolved_symbol.manual == "List":
                continue
            if resolved_symbol.kind in ("struct", "enum", "sum", "set-family"):
                lean_type = _resolve_symbol_as_lean_type(resolved_symbol, registry)
                if lean_type and lean_type not in matches:
                    matches.append(lean_type)
    return matches[0] if len(matches) == 1 else ""


def _type_ctor_arity(lean_type: str, registry: SymbolRegistry) -> int:
    """Return the number of type arguments required by a bare type constructor, or 0 if not a bare type constructor."""
    if not is_bare_type_ctor(lean_type, registry):
        return 0
    s = lean_type.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if s in ("List", "Option", "Array"):
        return 1
    if s in ("Prod", "Except", "StateM"):
        return 2
    symbol = registry.find_by_type_name(s) or registry.by_local_name.get(s.split(".")[-1])
    if symbol is not None:
        arrow_count = symbol.type.count("→") + symbol.type.count("->")
        if arrow_count >= 1:
            return arrow_count
        non_inst = [p for p in symbol.params if not p.instance]
        if non_inst:
            return len(non_inst)
    return 1


def _record_type_var(raw_name: str, type_vars: list[str] | None, *, allowed_type_vars: set[str] | None, line: int) -> str:
    """Validate and record a prose type variable (`<var>Elem</var>`), failing closed on unbound vars in return position."""
    tv_name = sanitize_ident(raw_name)
    if allowed_type_vars is not None:
        if tv_name not in allowed_type_vars:
            raise CompileError(
                f"Unbound type variable `<var>{raw_name}</var>` in return type annotation.",
                line=line,
            )
    elif type_vars is not None and tv_name not in type_vars:
        type_vars.append(tv_name)
    return tv_name


def _resolve_paren_type(
    inner_tokens: list[Tok],
    registry: SymbolRegistry,
    line: int,
    *,
    type_vars: list[str] | None = None,
    allowed_type_vars: set[str] | None = None,
) -> tuple[str, bool]:
    """Resolve `(a <Type>)` / `(null or a <Type>)` / `(nothing or a <Type>)` inner tokens into `(lean_type, is_opt)`."""
    paren_type, paren_opt = _resolve_clause_type(
        inner_tokens,
        registry,
        line,
        type_vars=type_vars,
        allowed_type_vars=allowed_type_vars,
    )
    if paren_type:
        inner_text = " ".join(inner_tok.val.lower() for inner_tok in inner_tokens if inner_tok.kind == "text")
        if re.search(r"\b(?:null|nothing)\s+or\b|\bor\s+(?:null|nothing)\b", inner_text):
            paren_type = _wrap_option_type(paren_type)
    return paren_type, paren_opt


def _infer_declarative_subject_type(
    tokens: list[Tok],
    symbol_id: str,
    registry: SymbolRegistry,
    line: int,
) -> str | None:
    """Infer subject type from pre-`<dfn>` (`A <T> <dfn>...`) or post-`<dfn>` (`<dfn> is a <T> ...` / `To <dfn> a <T>, ...` / `To <dfn> <var>x</var> (a <T>), ...`)."""
    dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn" and (not symbol_id or token.meta.get("id") == symbol_id)), -1)
    if dfn_idx < 0:
        return None
    # 1. Pre-`<dfn>` subject type (`A <a>Record</a> <dfn>is valid</dfn>`)
    for token in tokens[:dfn_idx]:
        if token.kind == "ref":
            resolved_symbol = registry.resolve_token(token, line, required=False)
            if resolved_symbol is not None:
                lean_type = _resolve_symbol_as_lean_type(resolved_symbol, registry)
                if lean_type:
                    return lean_type
    # 2. Post-`<dfn>` subject type before `,` / `that is` / `whose` / `of which` / `into` / `if`
    after = tokens[dfn_idx + 1 :]
    for i, token in enumerate(after):
        if token.kind == "text":
            low = token.val.lower()
            if re.search(r"[,.:]|\b(?:that\s+is|whose|of\s+which|into|if|when)\b", low):
                break
        elif token.kind == "var":
            paren_info = _extract_following_paren_clause(after, i, line)
            if paren_info is not None:
                paren_type, _ = _resolve_paren_type(paren_info[0], registry, line)
                if paren_type:
                    return paren_type
        elif token.kind == "ref":
            pre_text = " ".join(x.val.lower() for x in after[:i] if x.kind == "text").strip()
            if re.match(r"^(?:is\s+)?an?$", pre_text) or re.match(r"^(?:from|in|of)\s+an?$", pre_text):
                resolved_symbol = registry.resolve_token(token, line, required=False)
                if resolved_symbol is not None:
                    lean_type = _resolve_symbol_as_lean_type(resolved_symbol, registry)
                    if lean_type:
                        return lean_type
            break
    return None


def _resolve_clause_type(
    clause: list[Tok],
    registry: SymbolRegistry,
    line: int,
    *,
    type_vars: list[str] | None = None,
    allowed_type_vars: set[str] | None = None,
) -> tuple[str, bool]:
    """Resolve a parameter/return type clause (supporting `<Container> of <Elem>`, `from <K> to <V>`, `of type <T>`, `<ref>`, and plain-text types)."""
    is_opt = any(token.kind == "text" and "optional" in token.val.lower() for token in clause)

    # 0a. `[a value] of type <var>Elem</var>` or `an? <var>Elem</var> item`
    for idx, token in enumerate(clause):
        if token.kind != "var":
            continue
        prev_text = " ".join(t.val.lower() for t in clause[:idx] if t.kind == "text").strip()
        next_text = " ".join(t.val.lower() for t in clause[idx + 1 :] if t.kind == "text").strip()
        if re.search(r"\bof\s+type$", prev_text) and not any(t.kind == "ref" for t in clause[:idx]):
            tv = _record_type_var(token.val, type_vars, allowed_type_vars=allowed_type_vars, line=line)
            return tv, is_opt
        if re.match(r"^(?:(?:null|nothing)\s+or\s+)?an?$", prev_text) and re.match(r"^items?\b", next_text):
            tv = _record_type_var(token.val, type_vars, allowed_type_vars=allowed_type_vars, line=line)
            return tv, is_opt

    # 0b. `<MapContainer> from <K> to <V>` (e.g. `an <a>ordered map</a> from <var>Key</var> to <var>Value</var>`)
    from_idx = next((i for i, token in enumerate(clause) if token.kind == "text" and re.search(r"\bfrom\b", token.val, flags=re.I)), -1)
    if from_idx >= 0:
        to_idx = next(
            (i for i in range(from_idx, len(clause)) if clause[i].kind == "text" and re.search(r"\bto\b", clause[i].val, flags=re.I)),
            -1,
        )
        if to_idx >= from_idx:
            from_tok = clause[from_idx]
            from_m = re.search(r"\bfrom\b", from_tok.val, flags=re.I)
            assert from_m is not None
            left_tokens = clause[:from_idx] + ([Tok("text", from_tok.val[: from_m.start()].strip())] if from_tok.val[: from_m.start()].strip() else [])
            if to_idx == from_idx:
                rest_str = from_tok.val[from_m.end() :]
                to_m = re.search(r"\bto\b", rest_str, flags=re.I)
                assert to_m is not None
                key_tokens = [Tok("text", rest_str[: to_m.start()].strip())] if rest_str[: to_m.start()].strip() else []
                val_tokens = ([Tok("text", rest_str[to_m.end() :].strip())] if rest_str[to_m.end() :].strip() else []) + clause[from_idx + 1 :]
            else:
                to_tok = clause[to_idx]
                to_m = re.search(r"\bto\b", to_tok.val, flags=re.I)
                assert to_m is not None
                post_from = from_tok.val[from_m.end() :].strip()
                pre_to = to_tok.val[: to_m.start()].strip()
                post_to = to_tok.val[to_m.end() :].strip()
                key_tokens = ([Tok("text", post_from)] if post_from else []) + clause[from_idx + 1 : to_idx] + ([Tok("text", pre_to)] if pre_to else [])
                val_tokens = ([Tok("text", post_to)] if post_to else []) + clause[to_idx + 1 :]

            map_type = ""
            for lt in reversed(left_tokens):
                if lt.kind == "ref":
                    resolved_symbol = registry.resolve_token(lt, line, required=False)
                    if resolved_symbol is not None:
                        map_type = _resolve_symbol_as_lean_type(resolved_symbol, registry)
                        if map_type:
                            break
            if not map_type:
                left_text = " ".join(lt.val for lt in left_tokens if lt.kind == "text").strip()
                map_type, _ = _resolve_plain_type_phrase(left_text, registry, allow_parameterized=True)

            def _resolve_arg_tokens(arg_toks: list[Tok]) -> str:
                for tok in arg_toks:
                    if tok.kind == "var":
                        return _record_type_var(tok.val, type_vars, allowed_type_vars=allowed_type_vars, line=line)
                    if tok.kind == "ref":
                        rs = registry.resolve_token(tok, line, required=False)
                        if rs is not None:
                            ty = _resolve_symbol_as_lean_type(rs, registry)
                            if ty:
                                return ty
                arg_text = " ".join(tok.val for tok in arg_toks if tok.kind == "text").strip()
                ty, _ = _resolve_plain_type_phrase(arg_text, registry, allow_parameterized=False)
                return ty

            key_type = _resolve_arg_tokens(key_tokens)
            val_type = _resolve_arg_tokens(val_tokens)
            if map_type and key_type and val_type:
                return f"{map_type} {key_type} {val_type}", is_opt

    # 1. Check `<Container> of <Elem>` across refs, type vars (`of <var>Elem</var>[ items]`), or plain text
    of_idx = next((i for i, token in enumerate(clause) if token.kind == "text" and re.search(r"\bof\b", token.val, flags=re.I)), -1)
    if of_idx >= 0:
        of_token = clause[of_idx]
        of_match = re.search(r"\bof\b", of_token.val, flags=re.I)
        assert of_match is not None
        pre_of = of_token.val[: of_match.start()].strip()
        post_of = of_token.val[of_match.end() :].strip()
        left_tokens = clause[:of_idx] + ([Tok("text", pre_of)] if pre_of else [])
        right_tokens = ([Tok("text", post_of)] if post_of else []) + clause[of_idx + 1 :]

        cont_type = ""
        cont_symbol: Symbol | None = None
        for lt in reversed(left_tokens):
            if lt.kind == "ref":
                resolved_symbol = registry.resolve_token(lt, line, required=False)
                if resolved_symbol is not None:
                    cont_type = _resolve_symbol_as_lean_type(resolved_symbol, registry)
                    cont_symbol = resolved_symbol
                    if cont_type:
                        break
        if not cont_type:
            left_text = " ".join(lt.val for lt in left_tokens if lt.kind == "text").strip()
            cont_type, cont_symbol = _resolve_plain_type_phrase(left_text, registry, allow_parameterized=True)

        elem_type = ""
        for rhs_token in right_tokens:
            if rhs_token.kind == "var":
                elem_type = _record_type_var(rhs_token.val, type_vars, allowed_type_vars=allowed_type_vars, line=line)
                break
            if rhs_token.kind == "ref":
                resolved_symbol = registry.resolve_token(rhs_token, line, required=False)
                if resolved_symbol is not None:
                    elem_type = _resolve_symbol_as_lean_type(resolved_symbol, registry)
                    if elem_type:
                        break
        if not elem_type:
            right_text = " ".join(rhs_token.val for rhs_token in right_tokens if rhs_token.kind == "text").strip()
            elem_type, _ = _resolve_plain_type_phrase(right_text, registry, allow_parameterized=False)

        if (
            cont_type
            and elem_type
            and cont_symbol is not None
            and cont_symbol.kind == "type"
            and cont_type not in ("String", "Nat", "Int", "Bool", "Char")
            and uint_bound(cont_type) is None
        ):
            return f"{cont_type} {elem_type}", is_opt

    # 2. Direct `<ref>` tokens in clause (nearest to `<var>` first)
    for token in reversed(clause):
        if token.kind == "ref":
            resolved_symbol = registry.resolve_token(token, line, required=False)
            if resolved_symbol is not None:
                lean_type = _resolve_symbol_as_lean_type(resolved_symbol, registry)
                if lean_type:
                    return lean_type, is_opt

    # 3. Plain-text type phrase matching `reg.by_text` or Lean primitive keywords
    plain = " ".join(token.val for token in clause if token.kind == "text").strip()
    if plain:
        lean_type, _ = _resolve_plain_type_phrase(plain, registry, allow_parameterized=False)
        if lean_type:
            return lean_type, is_opt
    return "", is_opt


def _wrap_option_type(lean_type: str) -> str:
    if not lean_type or lean_type.startswith("Option "):
        return lean_type
    return f"Option ({lean_type})" if " " in lean_type else f"Option {lean_type}"


def _extract_following_paren_clause(
    tokens: list[Tok],
    idx: int,
    line: int,
) -> tuple[list[Tok], int, str] | None:
    """If `tokens[idx + 1]` starts a non-default parenthetical type clause `(...)`, return `(inner_tokens, end_idx, tail)`."""
    if idx + 1 >= len(tokens) or tokens[idx + 1].kind != "text":
        return None
    first_stripped = tokens[idx + 1].val.lstrip()
    if not first_stripped.startswith("(") or re.match(r"^\(\s*default\b", first_stripped, flags=re.I):
        return None

    inner_tokens: list[Tok] = []
    depth = 1
    for j in range(idx + 1, len(tokens)):
        cur_tok = tokens[j]
        if cur_tok.kind != "text":
            inner_tokens.append(cur_tok)
            continue
        seg = first_stripped[1:] if j == idx + 1 else cur_tok.val
        for pos, ch in enumerate(seg):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    prefix = seg[:pos]
                    if prefix.strip():
                        inner_tokens.append(Tok("text", prefix))
                    return inner_tokens, j, seg[pos + 1 :]
        if seg.strip():
            inner_tokens.append(Tok("text", seg))
    raise CompileError(
        f"Unbalanced '(' in parameter type clause after `<var>{tokens[idx].val}</var>`.",
        line=line,
    )


def _slice_header_param_tokens(tokens: list[Tok]) -> list[Tok]:
    """Slice a header `<p>` to the parameter declaration portion, excluding inline bodies and return sentences."""
    out: list[Tok] = []
    depth = 0
    seen_dfn = any(t.kind == "dfn" for t in tokens)
    passed_dfn = not seen_dfn
    body_split_re = re.compile(
        r"(?:\.(?:\s|$)|:|,\s*(?:for\s+each|return|set|let|append|prepend|remove|replace|run\s+(?:the|these))\b|\b(?:is\s+to|which\s+return|they\s+return)\b)",
        flags=re.I,
    )
    if_split_re = re.compile(r"\bif\b", flags=re.I)
    for token in tokens:
        if token.kind == "dfn":
            passed_dfn = True
            out.append(token)
            continue
        if token.kind != "text":
            out.append(token)
            continue
        seg = token.val
        cut_pos: int | None = None
        i = 0
        while i < len(seg):
            ch = seg[i]
            if ch == "(":
                depth += 1
                i += 1
                continue
            if ch == ")":
                depth = max(0, depth - 1)
                i += 1
                continue
            if depth == 0 and passed_dfn:
                rest = seg[i:]
                m = body_split_re.match(rest)
                if m is not None:
                    cut_pos = i
                    break
                if if_split_re.match(rest) and (i == 0 or seg[i - 1].isspace()):
                    cut_pos = i
                    break
            i += 1
        if cut_pos is not None:
            pre = seg[:cut_pos].rstrip()
            if pre:
                out.append(Tok("text", pre))
            break
        out.append(token)
    return out


def _infer_params_from_tokens(
    tokens: list[Tok],
    registry: SymbolRegistry,
    line: int,
    state_type: str | None = None,
    *,
    header_el: Element | None = None,
    ignored_classes: frozenset[str] = IGNORED_CLASSES,
    strict_manual: bool = False,
) -> list[ParamSpec]:
    """Infer parameters from `<var> (<type>)`, `<Container> of <Elem>`, `from <K> to <V>`, or `<var>`-name phrases in a header `<p>`."""
    header_tokens = _slice_header_param_tokens(tokens)
    params: list[ParamSpec] = []
    type_vars: list[str] = []
    seen: set[str] = set()
    var_indices = [i for i, token in enumerate(header_tokens) if token.kind == "var"]
    if not var_indices and header_el is not None:
        # Handle `<var>` nested inside `<dfn>` (e.g. `To <dfn>split <var>input</var> (a <a>string</a>) on ...</dfn>:`)
        for dfn_el in find_all(header_el, "dfn", ignored_classes):
            dfn_tokens = tokenize_inline(dfn_el, ignored_classes)
            for param in _infer_params_from_tokens(
                dfn_tokens,
                registry,
                line,
                state_type=state_type,
                header_el=None,
                ignored_classes=ignored_classes,
                strict_manual=strict_manual,
            ):
                if param.implicit or param.name not in seen:
                    if not param.implicit:
                        seen.add(param.name)
                    params.append(param)
        return params

    clause_stop_re = re.compile(r"(?:[,;:]|\b(?:given|with|and|from|on|using)\b)", flags=re.I)
    with_def_lit_tail = r"(?=$|[,.;:]|\s+(?:and|or|runs|perform|return|given|with)\b)"
    skip_var_indices: set[int] = set()
    for idx in var_indices:
        if idx in skip_var_indices:
            continue
        token = header_tokens[idx]
        v = sanitize_ident(token.val)
        if v in seen:
            continue
        seen.add(v)
        lean_type = token.meta.get("data-lean-type") or ""
        is_opt = False

        # Collect preceding parameter clause tokens up to previous `<var>` / `<dfn>` / clause separator
        clause_rev: list[Tok] = []
        for j in range(idx - 1, max(-1, idx - 8), -1):
            prev = header_tokens[j]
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

        paren_info = _extract_following_paren_clause(header_tokens, idx, line)
        if paren_info is not None:
            inner_tokens, end_idx, tail_after_close_paren = paren_info
            skip_var_indices.update(range(idx + 1, end_idx + 1))
            if not lean_type:
                paren_type, paren_opt = _resolve_paren_type(inner_tokens, registry, line, type_vars=type_vars)
                if paren_type:
                    lean_type = paren_type
                    is_opt = paren_opt
            if clause:
                if not lean_type:
                    lean_type, clause_opt = _resolve_clause_type(clause, registry, line, type_vars=type_vars)
                    is_opt = is_opt or clause_opt
                elif any(clause_token.kind == "text" and "optional" in clause_token.val.lower() for clause_token in clause):
                    is_opt = True
            after_text: str | None = tail_after_close_paren
            after_next_tok_idx = end_idx + 1
        else:
            if not lean_type and clause:
                lean_type, is_opt = _resolve_clause_type(clause, registry, line, type_vars=type_vars)
            elif clause:
                is_opt = any(clause_token.kind == "text" and "optional" in clause_token.val.lower() for clause_token in clause)
            # Check for post-var `of <var>Elem</var>` or `from <var>K</var> to <var>V</var>` outside parens (e.g. `An <a>ordered set</a> |set| of |Elem|`)
            if (
                lean_type
                and _type_ctor_arity(lean_type, registry) == 1
                and idx + 2 < len(header_tokens)
                and header_tokens[idx + 1].kind == "text"
                and re.fullmatch(r"\s*of\s*", header_tokens[idx + 1].val, flags=re.I)
                and header_tokens[idx + 2].kind == "var"
            ):
                tv = _record_type_var(header_tokens[idx + 2].val, type_vars, allowed_type_vars=None, line=line)
                lean_type = f"{lean_type} {tv}"
                skip_var_indices.add(idx + 2)
                after_text = header_tokens[idx + 3].val if (idx + 3 < len(header_tokens) and header_tokens[idx + 3].kind == "text") else None
                after_next_tok_idx = idx + 4
            else:
                after_text = header_tokens[idx + 1].val if (idx + 1 < len(header_tokens) and header_tokens[idx + 1].kind == "text") else None
                after_next_tok_idx = idx + 2

        if not lean_type and state_type and "state" in v.lower():
            lean_type = state_type
        if not lean_type:
            lean_type = _resolve_var_name_type(v, registry)
        if not lean_type and strict_manual:
            return []

        # Omitted single-use `of <var>Elem</var>` on generic collection parameters: synthesize fresh implicit type var(s).
        if lean_type:
            bare_arity = _type_ctor_arity(lean_type, registry)
            if bare_arity == 1:
                fresh = "Elem"
                suffix = 2
                while fresh in type_vars or fresh in seen:
                    fresh = f"Elem{suffix}"
                    suffix += 1
                type_vars.append(fresh)
                lean_type = f"{lean_type} {fresh}"
            elif bare_arity == 2:
                fresh_k, fresh_v = "Key", "Value"
                suffix = 2
                while fresh_k in type_vars or fresh_k in seen:
                    fresh_k = f"Key{suffix}"
                    suffix += 1
                suffix = 2
                while fresh_v in type_vars or fresh_v in seen or fresh_v == fresh_k:
                    fresh_v = f"Value{suffix}"
                    suffix += 1
                type_vars.extend([fresh_k, fresh_v])
                lean_type = f"{lean_type} {fresh_k} {fresh_v}"

        # Check for `(default ...)` (fail closed per P13) or `with default <val-or-expr>`
        default_val: str | None = None
        if after_text is not None:
            if re.match(r"^\s*\(\s*default\b", after_text, flags=re.I):
                raise CompileError(
                    f"Unsupported `(default ...)` syntax for parameter `<var>{token.val}</var>`; use `with default ...`.",
                    line=line,
                )
            with_def_match = re.match(r"^\s*with\s+default\b(?:\s+(.*))?$", after_text, flags=re.I)
            if with_def_match:
                raw_after = (with_def_match.group(1) or "").strip()
                if not raw_after:
                    # Collect expression tokens after `with default` up to the next `,`, `;`, `:`, `.`, or `and`/`or`.
                    def_tokens: list[Tok] = []
                    k = after_next_tok_idx
                    while k < len(header_tokens):
                        cur_tok = header_tokens[k]
                        if cur_tok.kind == "text":
                            stop_m = re.search(r"[,;:.]|\b(?:and|or)\b", cur_tok.val, flags=re.I)
                            if stop_m is not None:
                                pre_stop = cur_tok.val[: stop_m.start()].strip()
                                if pre_stop:
                                    def_tokens.append(Tok("text", pre_stop))
                                break
                            def_tokens.append(cur_tok)
                        else:
                            def_tokens.append(cur_tok)
                        k += 1
                    skip_var_indices.update(range(after_next_tok_idx, k))
                    if len(def_tokens) == 1 and def_tokens[0].kind == "ref":
                        def_rs = registry.resolve_token(def_tokens[0], line, required=False)
                        if def_rs is not None:
                            default_val = registry.ref_for_lean(def_rs)
                            is_opt = True
                    elif def_tokens:
                        def_env: dict[str, str] = {}
                        for prev_param in params:
                            def_env[prev_param.name] = prev_param.name
                            def_env[f"_ty_{prev_param.name}"] = prev_param.type
                        expr_comp = ExprCompiler(registry, "")
                        try:
                            compiled_def = expr_comp.compile_expr(def_tokens, def_env, line)
                            if compiled_def:
                                default_val = compiled_def
                                is_opt = True
                        except CompileError:
                            default_val = None
                    if default_val is None:
                        raise CompileError(
                            f"Unsupported `with default` value for parameter `<var>{token.val}</var>`.",
                            line=line,
                        )
                elif re.match(rf"^null{with_def_lit_tail}", raw_after, flags=re.I):
                    default_val = "none"
                    lean_type = _wrap_option_type(lean_type)
                    is_opt = True
                elif (lit_match := re.match(rf"^(true|false|\d+){with_def_lit_tail}", raw_after, flags=re.I)) is not None:
                    default_val = lit_match.group(1).lower()
                    is_opt = True
                elif re.match(rf"^the\s+empty\s+string{with_def_lit_tail}", raw_after, flags=re.I):
                    default_val = '""'
                    is_opt = True
                elif re.match(rf"^«\s*»{with_def_lit_tail}", raw_after):
                    default_val = "[]"
                    is_opt = True
                else:
                    raise CompileError(
                        f"Unsupported `with default` value for parameter `<var>{token.val}</var>`: {raw_after!r}",
                        line=line,
                    )
        if is_opt and default_val is None and lean_type and not lean_type.startswith("Option "):
            lean_type = _wrap_option_type(lean_type)
            default_val = "none"
        params.append(ParamSpec(name=v, type=lean_type or "String", default=default_val, optional=is_opt))

    # Fail closed on shadowed type variables (a type variable colliding with an explicit parameter name).
    explicit_names = {p.name for p in params}
    for tv in type_vars:
        if tv in explicit_names:
            raise CompileError(
                f"Type variable `{tv}` shadows explicit parameter `{tv}`.",
                line=line,
            )
    implicit_params = [ParamSpec(name=tv, type="Type", implicit=True) for tv in type_vars]
    return implicit_params + params
