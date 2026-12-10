"""Spec-agnostic prose expression & condition compiler (`list[Tok]` -> Lean 4 expression)."""

from __future__ import annotations

import re
from typing import Any

from .dom import (
    CompileError,
    Tok,
    lean_char,
    lean_str,
    sanitize_ident,
    tok_str,
)
from .symbols import (
    Symbol,
    SymbolRegistry,
    char_to_nat_expr,
    cp_lit_expr,
    env_char_like_set,
    env_string_like_map,
    explicit_params,
    extract_text_typeclasses,
    instantiate_sym_return_type,
    is_bare_type_ctor,
    is_char_like_type,
    is_proof_param,
    is_string_like_type,
    list_elem_type,
    seq_like_elem_type,
    to_chars_expr,
    uint_bound,
    uint_of_nat,
)

_ORDINAL_IDX: dict[str, int] = {"first": 0, "second": 1, "third": 2, "fourth": 3, "fifth": 4}
_WORD_NUMS: dict[str, int] = {"one": 1, "two": 2, "three": 3, "four": 4, "five": 5}
_GENERIC_CMP_RE = re.compile(
    r"^(?:is(?:\s+not)?(?:\s+(?:identical|equal)\s+to)?|"
    r"are(?:\s+not)?(?:\s+(?:identical|equal)(?:\s+to)?)?|"
    r"identical(?:\s+to)?|equal(?:\s+to)?|equals|does\s+not\s+equal|do\s+not\s+equal)$",
    re.I,
)


class ExprCompiler:
    """Compiles prose expressions and boolean conditions using `SymbolRegistry` (zero hardcoded spec names)."""

    def __init__(
        self,
        reg: SymbolRegistry,
        source: str,
        *,
        active_state_type: str | None = None,
        inject_overrides: dict[str, str] | None = None,
    ) -> None:
        self.reg = reg
        self.source = source
        self.active_state_type = active_state_type
        self.inject_overrides = inject_overrides or {}  # sym.id -> injected param name

    def _var_expr(self, name: str, env: dict[str, str]) -> str:
        if name in env:
            return env[name]
        s_name = sanitize_ident(name)
        if s_name in env:
            return env[s_name]
        return s_name

    def _var_type(self, name: str, env: dict[str, str]) -> str:
        return env.get(f"_ty_{name}") or env.get(f"_ty_{sanitize_ident(name)}") or ""

    def _ptr(self, env: dict[str, str]) -> str:
        return env.get("_ptr", env.get("pointer", "pointer"))

    def _cs(self, env: dict[str, str]) -> str:
        return env.get("_cs", "cs")

    def _ch_val(self, env: dict[str, str]) -> str:
        if "_ch" in env:
            return env["_ch"]
        return f"({self._cs(env)}[{self._ptr(env)}]?.getD '\\x00')"

    def _default_seq_var(self, env: dict[str, str]) -> str | None:
        if "_default_seq" in env:
            return env["_default_seq"]
        if "x" in env and env.get("_ty_x") == "String":
            return env["x"]
        str_vars = [
            env[k[4:]]
            for k, v in env.items()
            if k.startswith("_ty_") and v == "String" and k[4:] in env and not k[4:].startswith("_")
        ]
        if len(str_vars) == 1:
            return str_vars[0]
        if "input" in env:
            return env["input"]
        return None

    @staticmethod
    def _paren(expr: str) -> str:
        s = expr.strip()
        if s.startswith("(") and s.endswith(")"):
            depth = 0
            for i, ch in enumerate(s):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0 and i < len(s) - 1:
                        return f"({s})"
            return s
        return f"({s})"

    def _fn_name_for(self, sym: Symbol) -> str:
        if sym.id in self.inject_overrides:
            return self.inject_overrides[sym.id]
        ref = self.reg.ref_for_lean(sym)
        return f"({ref})" if " " in ref and not (ref.startswith("(") and ref.endswith(")")) else ref

    def _promote_string_like_arg_types(
        self,
        sym: Symbol,
        arg_types: list[str],
        arg_exprs: list[str],
        env: dict[str, str],
    ) -> list[str]:
        """Promote `[StringLike S C]` positional arg types via in-scope refinement hypotheses or wrapper `refined_base`."""
        sl_map, _ = extract_text_typeclasses(sym.params)
        if not sl_map:
            return arg_types
        ctx_names = {cp.name for cp in sym.context_params}
        exp_ps = [p for p in explicit_params(sym.params) if not is_proof_param(p) and p.name not in ctx_names]
        out = list(arg_types)
        for j, (ae, aty) in enumerate(zip(arg_exprs, arg_types)):
            if j >= len(exp_ps):
                break
            if exp_ps[j].type.strip() not in sl_map:
                continue
            if self.reg.find_refined_type(aty) is not None:
                continue
            ref_ty = env.get(f"_refined_ty_{ae}") if ae else None
            if ref_ty:
                r_sym = self.reg.find_refined_type(ref_ty)
                if r_sym is not None and (r_sym.refined_base or "String") == "String":
                    out[j] = self.reg.ref_for_lean_refined(r_sym)
                    continue
            w_sym = self.reg.find_wrapper_type(aty)
            if w_sym is not None and w_sym.refined_base:
                out[j] = w_sym.refined_base
        return out

    def _infer_toks_type(self, toks: list[Tok], env: dict[str, str], line: int) -> str:
        """Best-effort Lean type inference for an expression token sequence (used for Option/UInt coercions)."""
        clean = [t for t in toks if t.kind != "text" or t.val.strip(" .")]
        if not clean:
            return ""
        # Strip leading articles and trailing `, in order`
        while clean and clean[0].kind == "text":
            c = re.sub(r"^(?:the|a|an)(?:\s+|$)", "", clean[0].val, flags=re.I).strip()
            if c != clean[0].val:
                if c:
                    clean = [Tok("text", c)] + clean[1:]
                else:
                    clean = clean[1:]
            else:
                break
        if clean and clean[-1].kind == "text" and re.search(r",?\s*\bin\s+order\.?$", clean[-1].val, flags=re.I):
            c_ord = re.sub(r",?\s*\bin\s+order\.?$", "", clean[-1].val, flags=re.I).strip()
            clean = clean[:-1] + ([Tok("text", c_ord)] if c_ord else [])
        if (
            len(clean) == 2
            and clean[0].kind == "text"
            and clean[0].val.strip().lower() in ("bytes", "byte", "code points", "code point", "items", "item", "pointer")
            and clean[1].kind == "var"
        ):
            clean = [clean[1]]
        if not clean:
            return ""
        txt = " ".join(t.val.lower() for t in clean if t.kind == "text").strip(" .")
        full_txt = " ".join(t.val.lower() for t in clean if t.kind in ("text", "ref")).strip(" .")

        if full_txt in ("empty string", "the empty string"):
            return "String"
        # `... converted to a[n] <type>`
        if "converted to" in full_txt:
            after_conv = self._toks_after_re(clean, r"\bconverted\s+to\b")
            conv_ty = self._resolve_converted_target_type(after_conv, line)
            if conv_ty and not is_bare_type_ctor(conv_ty, self.reg):
                return conv_ty
        # `an empty <type-ref>` (e.g. nominal `SeqLike` accumulator; ignore element ref after `of` in `a list of <T>s, initially empty`)
        if ("empty" in txt or "initially empty" in txt) and not any(t.kind in ("var", "code", "cp", "byte") for t in clean):
            head_toks = self._toks_before_re(clean, r"\bof\b") if re.search(r"\bof\b", txt) else clean
            head_txt = " ".join(t.val.lower() for t in head_toks if t.kind == "text")
            if not re.search(r"\b(?:list|set|map|stack|queue)\b", head_txt):
                for t in head_toks:
                    if t.kind == "ref":
                        rsym = self.reg.resolve_tok(t, line, required=False)
                        if rsym is not None and rsym.kind == "type":
                            if rsym.lean_name in ("List", "Array", "ByteArray") or rsym.lean_name.startswith("List ") or rsym.type.startswith("List "):
                                break
                            rty = self.reg.ref_for_lean(rsym)
                            if seq_like_elem_type(rty, self.reg) is not None:
                                return rty
                            if rsym.lean_name == "String":
                                return "String"
        # Indexed access: `the <var>i</var>th <elem> of <var>seq</var>`
        if any(t.kind == "text" and t.val.lower().startswith("th") for t in clean) and "of" in txt:
            vs_idx = [t.val for t in clean if t.kind == "var"]
            if len(vs_idx) >= 2:
                seq_ty_i = self._var_type(vs_idx[1], env)
                if seq_ty_i == "String" and "code unit" in full_txt:
                    return "UInt16"
                if seq_ty_i == "String":
                    return "Char"
                sl_elem_i = seq_like_elem_type(seq_ty_i, self.reg)
                if sl_elem_i is not None:
                    return sl_elem_i
                lst_elem_i = list_elem_type(seq_ty_i, self.reg)
                if lst_elem_i is not None:
                    return lst_elem_i
        # Explicit sum constructor: `an <variant-ref> containing <expr>`
        if len(clean) >= 2 and clean[0].kind == "ref" and clean[1].kind == "text" and re.match(r"^containing\b", clean[1].val, flags=re.I):
            vsym = self.reg.resolve_tok(clean[0], line, required=False)
            if vsym is not None and vsym.kind == "sum" and vsym.member_of:
                return vsym.member_of
        # Wrapper literal: `<wrapper-ref> "<lit>"`
        if len(clean) == 2 and clean[0].kind == "ref" and clean[1].kind == "code":
            wsym = self.reg.resolve_tok(clean[0], line, required=False)
            if wsym is not None and self.reg.find_wrapper_type(self.reg.ref_for_lean(wsym)) is not None:
                return self.reg.ref_for_lean(wsym)
        # `<expr> as a(n) <wrapper-or-variant-ref>`
        if len(clean) >= 3 and clean[-1].kind == "ref" and clean[-2].kind == "text" and re.search(r"\bas\s+an?\s*$", clean[-2].val, flags=re.I):
            tsym = self.reg.resolve_tok(clean[-1], line, required=False)
            if tsym is not None:
                if tsym.kind == "sum" and tsym.member_of:
                    return tsym.member_of
                if tsym.kind in ("type", "struct", "enum", "sum") and (clean[-1].lt or clean[-1].val).lower() != "string":
                    return self.reg.ref_for_lean(tsym)
        if full_txt in ("given value", "the given value"):
            gv = env.get("_given_value", "newValue")
            return self._var_type(gv, env) or "String"
        if re.match(r"^that\s+(?:code\s+point|code\s+unit|byte|item)$", full_txt) and "_ty__that_elem" in env:
            return env["_ty__that_elem"]
        if re.match(r"^(?:its\s+)?(?:first|second|third|fourth|fifth)\s+code\s+point$", full_txt):
            return "Option Char"
        if "_ord_seq" in env and full_txt in _ORDINAL_IDX:
            return "Option Char"
        if re.match(r"^(?:its\s+)?first\s+two\s+code\s+points$", full_txt):
            return "String"
        if re.match(r"^code\s+point\s+whose\s+value\s+is\b", full_txt):
            return "Char"
        if re.match(r"^byte\s+whose\s+value\s+is\b", full_txt):
            return "UInt8"
        if re.match(r"^byte\s+sequence\s+whose\s+first\s+byte\s+is\b", full_txt):
            return "List UInt8"
        if "shortest sequence" in full_txt and "base ten" in full_txt:
            before_rep = self._toks_before_re(clean, r"\brepresenting\b")
            return "List UInt8" if any(t.kind == "byte" for t in before_rep) else "String"
        if self._is_byte_literal_seq(clean):
            return "List UInt8"
        if any(
            t.kind == "text" and re.search(r"(?:<<|>>|(?<!\|)\|(?!\|)|(?<!&)&(?!&)|%|[×\*/\+\u2212])", t.val)
            for t in clean
        ) and not any(t.kind == "code" for t in clean):
            if not any(t.kind == "ref" and self._is_callable_ref(t, line) for t in clean):
                return "Int" if env.get("_int_arith") == "1" else "Nat"
        if (
            len(clean) >= 3
            and clean[-1].kind == "ref"
            and clean[-2].kind == "text"
            and clean[-2].val.strip().endswith(",")
        ):
            msym = self.reg.resolve_tok(clean[-1], line, required=False)
            if msym is not None and msym.kind == "algorithm":
                pre_c = clean[-2].val.strip()[:-1].strip()
                base_c = clean[:-2] + ([Tok("text", pre_c)] if pre_c else [])
                bty = self._infer_toks_type(base_c, env, line) if base_c else ""
                if msym.elem_fn and bty in ("Char", "Option Char", "UInt8"):
                    return "UInt8" if bty == "UInt8" else "Char"
                be = self._var_expr(base_c[0].val, env) if (len(base_c) == 1 and base_c[0].kind == "var") else ""
                promoted = self._promote_string_like_arg_types(msym, [bty], [be], env)
                return instantiate_sym_return_type(msym, promoted, [be]) or promoted[0]
        if clean[0].kind == "text" and re.match(r"^new\b", clean[0].val, flags=re.I) and len(clean) >= 2 and clean[1].kind == "ref":
            tsym = self.reg.resolve_tok(clean[1], line, required=False)
            if tsym is not None and tsym.kind in ("type", "struct"):
                return self.reg.ref_for_lean(tsym)
        if len(clean) == 1:
            t = clean[0]
            if t.kind == "var":
                return self._var_type(t.val, env)
            if t.kind == "cp":
                return "Char"
            if t.kind == "code":
                return "String"
            if t.kind == "byte":
                return "UInt8"
            if t.kind == "text":
                if t.val.strip() in ("true", "false"):
                    return "Bool"
                if re.match(r"^\d+$", t.val.strip()):
                    return "Nat"
                if re.match(r"^0x[0-9a-fA-F]+$", t.val.strip()):
                    return "Nat"
                if t.val.strip() in env:
                    return self._var_type(t.val.strip(), env)
                return ""
            if t.kind == "ref":
                rsym = self.reg.resolve_tok(t, line, required=False)
                if rsym is not None:
                    if rsym.manual == "Bikeshed2Lean.remaining":
                        return "List Char"
                    if rsym.manual == "c":
                        return env.get("_ty_c", "Option Char")
                    if rsym.manual == "none":
                        return "Option _"
                    return rsym.return_type or rsym.type
        # Possessive chain `<obj>'s <prop1>'s <prop2>...`
        if any(t.kind == "text" and "'s" in t.val for t in clean) or (
            clean[0].kind == "text" and re.match(r"^its\b", clean[0].val, flags=re.I)
        ):
            last_t = clean[-1]
            if last_t.kind == "ref":
                rsym = self.reg.resolve_tok(last_t, line, required=False)
                if rsym is not None:
                    return rsym.return_type or rsym.type
            if last_t.kind == "text":
                lt = re.sub(r"^'s\s+", "", last_t.val.strip().lower())
                if lt in ("size", "length", "code point length", "value"):
                    return "Nat"
                if lt in ("last item", "first item") or re.match(r"^\[[^\]]+\]$", lt):
                    # Infer element type of `<owner>'s last item` / `<owner>'s [idx]` (supports `List E` and 2-variant sum types)
                    owner_toks = self._toks_before_re(clean, r"'s\b")
                    owner_ty = self._infer_toks_type(owner_toks, env, line) if owner_toks else ""
                    if owner_ty.startswith("Option "):
                        owner_ty = owner_ty[len("Option ") :].strip()
                    # Check `<obj>'s <field>[idx]` (e.g. `base's path[0]`)
                    if len(clean) >= 2 and clean[-2].kind == "ref":
                        fsym = self.reg.resolve_tok(clean[-2], line, required=False)
                        if fsym is not None and (fsym.return_type or fsym.type):
                            owner_ty = fsym.return_type or fsym.type
                    if owner_ty.startswith("List "):
                        return owner_ty[5:].strip()
                    osym = self.reg.find_sum_type(owner_ty) if owner_ty else None
                    if osym is not None and osym.ctors:
                        list_c = next((c for c in osym.ctors if c.is_list and (c.payload_type or "").startswith("List ")), None)
                        if list_c is not None and list_c.payload_type:
                            return list_c.payload_type[5:].strip()
                    return ""
        # `(the) last/first <item> in/of <seq>` (e.g. `the last item in parts`)
        if (
            len(clean) >= 2
            and clean[0].kind == "text"
            and re.match(r"^(?:the\s+)?(?:last|first)\b", clean[0].val.strip(), flags=re.I)
            and any(t.kind == "text" and re.search(r"\b(?:in|of)\b", t.val, flags=re.I) for t in clean)
        ):
            seq_toks = self._toks_after_re(clean, r"\b(?:in|of)\b")
            owner_ty = self._infer_toks_type(seq_toks, env, line) if seq_toks else ""
            if owner_ty.startswith("Option "):
                owner_ty = owner_ty[len("Option ") :].strip()
            if owner_ty.startswith("List "):
                return owner_ty[5:].strip()
            osym = self.reg.find_sum_type(owner_ty) if owner_ty else None
            if osym is not None and osym.ctors:
                list_c = next((c for c in osym.ctors if c.is_list and (c.payload_type or "").startswith("List ")), None)
                if list_c is not None and list_c.payload_type:
                    return list_c.payload_type[5:].strip()
            return ""
        # `<seq>[idx]` (only when closing `]` is at the very end and not followed by arithmetic)
        if (
            len(clean) >= 2
            and clean[0].kind == "var"
            and clean[1].kind == "text"
            and clean[1].val.startswith("[")
            and clean[-1].kind == "text"
            and clean[-1].val.rstrip().endswith("]")
            and not any(mid.kind == "text" and "]" in mid.val for mid in clean[1:-1])
        ):
            sty = self._var_type(clean[0].val, env)
            if "×" in sty:
                m_i = re.match(r"^\[(\d+)\]$", clean[1].val.strip())
                if m_i:
                    parts = [p.strip() for p in sty.split("×")]
                    ii = int(m_i.group(1))
                    if 0 <= ii < len(parts):
                        return parts[ii]
            if sty.startswith("List "):
                return sty[5:].strip()
            if sty == "String":
                return "Char"
        if "interpreted as" in full_txt and ("decimal" in full_txt or "hexadecimal" in full_txt):
            return "Nat"
        if any(t.kind == "text" and re.search(r"[+\u2212\u00d7*/^]", t.val) for t in clean):
            return "Int" if env.get("_int_arith") == "1" else "Nat"
        # Call expression (at index 0 or after `result of [running [the]]` / `running [the]`)
        # Also support `[result of] running <owner>'s <member-ref> on <args...>`
        pos_call = self._match_member_call_prefix(clean, line)
        if pos_call is not None:
            owner_tok, member_sym, rest_args = pos_call
            if member_sym.kind in ("algorithm", "predicate", "lookup-table", "alias"):
                owner_ty = self._infer_toks_type([owner_tok], env, line)
                arg_tys = [owner_ty] + self._extract_call_arg_types(rest_args, env, line)
                return instantiate_sym_return_type(member_sym, arg_tys)
            if member_sym.field_name:
                return member_sym.return_type or member_sym.type

        call_i = None
        for idx_c, tc in enumerate(clean):
            if tc.kind == "ref":
                pre_c = " ".join(x.val.lower() for x in clean[:idx_c] if x.kind == "text").strip()
                if any(x.kind != "text" for x in clean[:idx_c]):
                    break
                if pre_c and not re.match(r"^(?:result\s+of(?:\s+running(?:\s+the)?)?|running(?:\s+the)?|value\s+of)$", pre_c):
                    break
                call_i = idx_c
                break
        if call_i is not None:
            rsym = self.reg.resolve_tok(clean[call_i], line, required=False)
            if rsym is not None and rsym.kind in ("algorithm", "predicate", "lookup-table", "alias"):
                arg_tys, arg_exprs = self._extract_call_arg_types_and_exprs(clean[call_i + 1 :], env, line)
                arg_tys = self._promote_string_like_arg_types(rsym, arg_tys, arg_exprs, env)
                ret = instantiate_sym_return_type(rsym, arg_tys, arg_exprs)
                if rsym.effect == "option" and ret and not ret.startswith("Option "):
                    return f"Option {ret}"
                return ret
        return ""

    def _match_member_call_prefix(self, toks: list[Tok], line: int) -> tuple[Tok, Symbol, list[Tok]] | None:
        """Match `[result of] running [the] <owner-var-or-ref>'s <member-ref> <on|with args...>`."""
        idx = 0
        has_running_kw = False
        if toks and toks[0].kind == "text":
            low = toks[0].val.strip().lower()
            if re.match(r"^(?:result\s+of(?:\s+running(?:\s+the)?)?|running(?:\s+the)?)$", low):
                idx = 1
                has_running_kw = True
        if (
            idx + 2 < len(toks)
            and toks[idx].kind in ("var", "ref")
            and toks[idx + 1].kind == "text"
            and toks[idx + 1].val.lstrip().startswith("'s")
            and toks[idx + 2].kind == "ref"
        ):
            owner_tok = toks[idx]
            if owner_tok.kind == "ref":
                osym = self.reg.resolve_tok(owner_tok, line, required=False)
                if osym is not None and osym.manual == "this":
                    return None
            msym = self.reg.resolve_tok(toks[idx + 2], line, required=False)
            if msym is not None and (msym.kind in ("algorithm", "predicate", "lookup-table", "alias") or msym.field_name):
                rest = toks[idx + 3 :]
                if rest and (
                    has_running_kw
                    or (rest[0].kind == "text" and bool(re.match(r"^(?:on|with|given)\b", rest[0].val.strip(), flags=re.I)))
                ):
                    return owner_tok, msym, rest
        return None

    def _extract_call_arg_types(self, arg_toks: list[Tok], env: dict[str, str], line: int) -> list[str]:
        tys, _ = self._extract_call_arg_types_and_exprs(arg_toks, env, line)
        return tys

    def _extract_call_arg_types_and_exprs(self, arg_toks: list[Tok], env: dict[str, str], line: int) -> tuple[list[str], list[str]]:
        arg_tys: list[str] = []
        arg_exprs: list[str] = []
        i = 0
        n = len(arg_toks)
        while i < n:
            t = arg_toks[i]
            if (
                t.kind in ("var", "ref")
                and i + 2 < n
                and arg_toks[i + 1].kind == "text"
                and arg_toks[i + 1].val.lstrip().startswith("'s")
                and arg_toks[i + 2].kind == "ref"
            ):
                msym = self.reg.resolve_tok(arg_toks[i + 2], line, required=False)
                arg_tys.append((msym.return_type or msym.type) if msym is not None else "")
                arg_exprs.append("")
                i += 3
                continue
            if t.kind in ("var", "code", "cp", "byte"):
                arg_tys.append(self._infer_toks_type([t], env, line))
                arg_exprs.append(self._var_expr(t.val, env) if t.kind == "var" else t.val)
            elif t.kind == "ref":
                asym = self.reg.resolve_tok(t, line, required=False)
                if asym is not None and (asym.ctor is not None or asym.kind in ("const", "set")):
                    arg_tys.append(asym.member_of or asym.type or asym.return_type)
                    arg_exprs.append("")
            elif t.kind == "text":
                low = t.val.strip().lower()
                m_b = re.search(r"\b(true|false)\b", low)
                if m_b:
                    arg_tys.append("Bool")
                    arg_exprs.append(m_b.group(1))
                else:
                    m_num = re.match(
                        r"^(?:(?:and|by|with|to|from)\s+)?(one|two|three|four|five|\d+)(?:\s+(?:bytes?|code\s+points?|items?)(?:\s+(?:from|of|in))?)?\.?$",
                        low,
                    )
                    if m_num:
                        raw_n = m_num.group(1)
                        val_s = str(_WORD_NUMS[raw_n]) if raw_n in _WORD_NUMS else raw_n
                        arg_tys.append("Nat")
                        arg_exprs.append(val_s)
            i += 1
        return arg_tys, arg_exprs

    @staticmethod
    def _has_clause_verb(toks: list[Tok], reg: SymbolRegistry | None = None) -> bool:
        rem_txt = " ".join(x.val.lower() for x in toks if x.kind in ("text", "ref"))
        if re.search(
            r"\b(?:is|are|was|does|do|has|have|starts|ends|contains|equals|points|doesn't|isn't|meets|returns|includes|cannot)\b",
            rem_txt,
        ):
            return True
        if reg is not None:
            for idx_x, x in enumerate(toks):
                if x.kind == "ref":
                    # A predicate ref only makes a standalone clause when preceded by a subject (`idx_x > 0`),
                    # not as a bare object after `is A or <pred>` or after an article (`a <pred>`).
                    if idx_x == 0:
                        continue
                    if toks[idx_x - 1].kind == "text" and re.search(r"\b(?:a|an|the)\s*$", toks[idx_x - 1].val, flags=re.I):
                        continue
                    rs = reg.resolve_tok(x, 0, required=False)
                    if rs is not None and rs.kind in ("predicate", "alias") and rs.return_type == "Bool":
                        return True
        return False

    def _extract_subject_toks(self, part: list[Tok]) -> list[Tok]:
        """Extract the leading subject tokens from a clause so omitted-subject conjuncts can inherit it."""
        subj = self._toks_before_re(
            part,
            r"\b(?:is\s+not|is|are\s+not|are|does\s+not|do\s+not|has|have|starts?|ends?|contains?|equals?|includes?)\b",
        )
        return subj

    def _starts_with_verb_only(self, part: list[Tok]) -> bool:
        if not part:
            return False
        head_txt = part[0].val.strip().lower() if part[0].kind in ("text", "ref") else ""
        return bool(
            re.match(
                r"^(?:contains?|does\s+not\s+contain|do\s+not\s+contain|starts?\s+with|does\s+not\s+start|ends?\s+with|does\s+not\s+end|has\b|have\b|does\s+not\s+have|includes?\b|equals?\b|does\s+not\s+equal|do\s+not\s+equal|is\b|are\b)",
                head_txt,
                flags=re.I,
            )
        )

    def _inherit_subjects(self, parts: list[list[Tok]]) -> list[list[Tok]]:
        if len(parts) <= 1:
            return parts
        subj = self._extract_subject_toks(parts[0])
        if not subj:
            return parts
        # If clause 0 starts with `<var>'s ...`, later clauses starting with `its ...` refer to `<var>`.
        owner_var: str | None = None
        if (
            len(subj) >= 2
            and subj[0].kind == "var"
            and subj[1].kind == "text"
            and subj[1].val.lstrip().startswith("'s")
        ):
            owner_var = subj[0].val
        out = [parts[0]]
        for p in parts[1:]:
            if self._starts_with_verb_only(p):
                out.append(list(subj) + p)
            elif (
                owner_var is not None
                and p
                and p[0].kind == "text"
                and re.match(r"^its(?:\s+|$)", p[0].val, flags=re.I)
            ):
                rem = re.sub(r"^its(?:\s+|$)", "", p[0].val, flags=re.I).strip()
                repl = [Tok("var", owner_var), Tok("text", "'s" + (f" {rem}" if rem else ""))] + p[1:]
                out.append(repl)
            else:
                out.append(p)
        return out

    def _split_comma_and_clauses(self, toks: list[Tok]) -> list[list[Tok]]:
        """Split comma-separated conjunctions (`A, B, and C` or `A, and B`) while protecting value/range lists."""
        full_txt = " ".join(t.val.lower() for t in toks if t.kind == "text")
        if ", and" not in full_txt and ",and" not in full_txt:
            return [toks]
        if "in the ranges" in full_txt or "in the range" in full_txt:
            return [toks]

        # First split at `, and ` (outermost) and check whether prefix itself has comma-separated clauses (`A, B, and C`)
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        pat = re.compile(r",\s*(?:and(?:\s+|$))?", re.I)
        for idx, t in enumerate(toks):
            if t.kind != "text":
                cur.append(t)
                continue
            pos = 0
            chunk_start = 0
            txt = t.val
            while pos < len(txt):
                m = pat.search(txt, pos)
                if not m:
                    break
                before = txt[chunk_start : m.start()].strip()
                after = txt[m.end() :].strip()
                cand_lhs = cur + ([Tok("text", before)] if before else [])
                cand_rhs = ([Tok("text", after)] if after else []) + toks[idx + 1 :]
                # Do NOT split `, or ` or `, nor ` here (handled at lower precedence)
                if re.match(r"^(?:or|nor)\b", after, flags=re.I):
                    pos = m.end()
                    continue
                if cand_lhs and cand_rhs and self._has_clause_verb(cand_lhs, self.reg) and self._has_clause_verb(cand_rhs, self.reg):
                    if before:
                        cur.append(Tok("text", before))
                    if cur:
                        parts.append(cur)
                        cur = []
                    chunk_start = m.end()
                pos = m.end()
            rem = txt[chunk_start:].strip()
            if rem:
                cur.append(Tok("text", rem))
        if cur:
            parts.append(cur)
        # Only accept if every split part is a real clause (has a verb/predicate)
        if len(parts) > 1 and all(self._has_clause_verb(p, self.reg) for p in parts):
            return parts
        return [toks]

    def _split_top_conj_disj(self, toks: list[Tok], kw: str, *, require_comma: bool = False) -> list[list[Tok]]:
        """Split a condition token list on top-level `and` or `or` without breaking `A is X or Y` / `X is not A and not B`."""
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        if require_comma:
            pat = re.compile(rf",\s*{kw}(?:\s+|$)", re.I)
        else:
            pat = re.compile(rf"(?:,\s*(?:{kw}(?:\s+|$))|(?:^|\s+)\b{kw}\b(?:\s+|$))", re.I)
        for idx, t in enumerate(toks):
            if t.kind != "text":
                cur.append(t)
                continue
            pos = 0
            chunk_start = 0
            txt = t.val
            while pos < len(txt):
                m = pat.search(txt, pos)
                if not m:
                    break
                before = txt[chunk_start : m.start()].strip()
                after = txt[m.end() :].strip()
                cur_txt = " ".join(x.val.lower() for x in cur if x.kind == "text") + " " + before.lower()
                rem_toks = ([Tok("text", after)] if after else []) + toks[idx + 1 :]
                rem_txt = " ".join(x.val.lower() for x in rem_toks if x.kind in ("text", "ref"))
                should_split = True
                if kw == "or":
                    if not self._has_clause_verb(rem_toks, self.reg):
                        should_split = False
                    # Protect `its <f1> or <f2> is ...` (factored possessive subject on LHS)
                    if not self._has_clause_verb(cur + ([Tok("text", before)] if before else []), self.reg):
                        should_split = False
                elif kw == "and":
                    if "leading and trailing" in (cur_txt + " and " + after.lower()):
                        should_split = False
                    elif re.search(r"\bbetween\b", cur_txt):
                        should_split = False
                    elif "in the ranges" in cur_txt:
                        should_split = False
                    elif "following it are" in rem_txt:
                        # Protect `contains a U+XXXX and the two code points following it are not ...`
                        should_split = False
                    elif re.match(r"^not\b", after.lower()) and not self._has_clause_verb(rem_toks, self.reg):
                        # Protect `X is not A and not B` / `contains a code point that is not A and not B`
                        should_split = False
                    elif not self._has_clause_verb(rem_toks, self.reg):
                        should_split = False
                    elif re.search(
                        r"\bare\s+(?:not\s+)?(?:equal|identical)(?:\s+to\s+each\s+other)?\s*\.?$",
                        re.split(r"\b(?:and|or)\b", rem_txt, maxsplit=1)[0].strip(),
                    ) and not self._has_clause_verb(cur + ([Tok("text", before)] if before else []), self.reg):
                        # Protect plural subjects such as `<A> and <B> are equal` / `<A> and <B> are identical`
                        should_split = False
                if should_split:
                    if before:
                        cur.append(Tok("text", before))
                    if cur:
                        parts.append(cur)
                        cur = []
                    chunk_start = m.end()
                pos = m.end()
            rem = txt[chunk_start:].strip()
            if rem:
                cur.append(Tok("text", rem))
        if cur:
            parts.append(cur)
        return parts

    def compile_cond(self, cond: Any, env: dict[str, str], line: int) -> str:
        if isinstance(cond, tuple) and cond[0] == "or":
            return " || ".join(self._paren(self.compile_cond(c, env, line)) for c in cond[1])
        if isinstance(cond, tuple) and cond[0] == "and":
            return " && ".join(self._paren(self.compile_cond(c, env, line)) for c in cond[1])
        if isinstance(cond, tuple) and cond[0] == "raw":
            return self.compile_cond_toks(cond[1], env, line)
        raise CompileError(f"Unknown condition AST: {cond!r}", source=self.source, line=line)

    def compile_cond_toks(self, toks: list[Tok], env: dict[str, str], line: int) -> str:
        toks = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
        while toks and toks[0].kind == "text":
            cleaned = re.sub(r"^(?:if|either)(?:\s+|$)", "", toks[0].val, flags=re.I).strip()
            if cleaned != toks[0].val:
                if cleaned:
                    toks[0].val = cleaned
                else:
                    toks.pop(0)
            else:
                break
        if not toks:
            return "true"

        plain_only = " ".join(t.val.lower() for t in toks if t.kind == "text").strip(" .")
        if len(toks) == 1 and toks[0].kind == "text" and plain_only in ("true", "false"):
            return plain_only

        # `A and if B`
        for idx, t in enumerate(toks):
            if t.kind == "text":
                m = re.search(r"(?:^|\s+)\band\s+if(?:\s+|$)", t.val, flags=re.I)
                if m:
                    a_tail = t.val[: m.start()].strip()
                    b_head = t.val[m.end() :].strip()
                    a_toks = toks[:idx] + ([Tok("text", a_tail)] if a_tail else [])
                    b_toks = ([Tok("text", b_head)] if b_head else []) + toks[idx + 1 :]
                    return f"{self._paren(self.compile_cond_toks(a_toks, env, line))} && {self._paren(self.compile_cond_toks(b_toks, env, line))}"

        # `neither A[, ] nor B`
        if toks and toks[0].kind == "text" and re.match(r"^neither(?:\s|$)", toks[0].val, flags=re.I):
            rest = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
            rest[0].val = re.sub(r"^neither(?:\s+|$)", "", rest[0].val, flags=re.I).strip()
            if not rest[0].val:
                rest.pop(0)
            for sep_re in (r",\s*nor(?:\s+|$)", r"(?:^|\s+)\bnor(?:\s+|$)"):
                for idx, t in enumerate(rest):
                    if t.kind == "text":
                        m = re.search(sep_re, t.val, flags=re.I)
                        if m:
                            a_tail = t.val[: m.start()].strip()
                            b_head = t.val[m.end() :].strip()
                            a_toks = rest[:idx] + ([Tok("text", a_tail)] if a_tail else [])
                            b_toks = ([Tok("text", b_head)] if b_head else []) + rest[idx + 1 :]
                            return f"!({self.compile_cond_toks(a_toks, env, line)}) && !({self.compile_cond_toks(b_toks, env, line)})"

        # Boolean connective precedence (matching English punctuation & standard logic):
        # 1. Comma-separated conjunctions (`A, B, and C` / `A, and B`)
        c_conj = self._split_comma_and_clauses(toks)
        if len(c_conj) > 1:
            c_conj = self._inherit_subjects(c_conj)
            return " && ".join(self._paren(self.compile_cond_toks(p, env, line)) for p in c_conj)

        # 2. Comma-separated disjunctions (`A, or B and C`)
        c_disj = self._split_top_conj_disj(toks, "or", require_comma=True)
        if len(c_disj) > 1:
            c_disj = self._inherit_subjects(c_disj)
            return " || ".join(self._paren(self.compile_cond_toks(p, env, line)) for p in c_disj)

        # 3. Bare `or` (lower precedence than bare `and`)
        disj = self._split_top_conj_disj(toks, "or")
        if len(disj) > 1:
            disj = self._inherit_subjects(disj)
            return " || ".join(self._paren(self.compile_cond_toks(p, env, line)) for p in disj)

        # 4. Bare `and`
        conj = self._split_top_conj_disj(toks, "and")
        if len(conj) > 1:
            conj = self._inherit_subjects(conj)
            return " && ".join(self._paren(self.compile_cond_toks(p, env, line)) for p in conj)

        return self._compile_atomic_cond(toks, env, line)

    def _compile_atomic_cond(self, toks: list[Tok], env: dict[str, str], line: int) -> str:
        txt = " ".join(t.val.lower() for t in toks if t.kind in ("text", "ref")).strip(" .")
        text_only = " ".join(t.val.lower() for t in toks if t.kind == "text").strip(" .")

        # 1. `position` / `pointer` EOF checks
        if ("past the end of" in txt or "points past the end" in txt) and any(t.kind == "var" for t in toks):
            vs = [t.val for t in toks if t.kind == "var"]
            pos_e = self._var_expr(vs[0], env)
            seq_e = self._var_expr(vs[1], env) if len(vs) > 1 else self._cs(env)
            seq_ty = self._var_type(vs[1], env) if len(vs) > 1 else ""
            if seq_ty == "String" or is_string_like_type(seq_ty, env):
                len_e = f"{to_chars_expr(seq_e, seq_ty, env)}.length"
            elif seq_like_elem_type(seq_ty, self.reg) is not None:
                len_e = f"(Bikeshed2Lean.SeqLike.toList {seq_e}).length"
            else:
                len_e = f"{seq_e}.length"
            neg = "not" in txt or "doesn't" in txt or "does not" in txt
            return f"({pos_e} < {len_e})" if neg else f"({pos_e} ≥ {len_e})"

        # 2. `<var> meets the condition <condVar>`
        if "meets the condition" in txt:
            vs = [t.val for t in toks if t.kind == "var"]
            if len(vs) >= 3:
                pos_e = self._var_expr(vs[0], env)
                seq_e = self._var_expr(vs[1], env)
                seq_ty = self._var_type(vs[1], env)
                cond_e = self._var_expr(vs[2], env)
                list_e = to_chars_expr(seq_e, seq_ty, env)
                return f"({cond_e} ({list_e}[{pos_e}]!))"
            if len(vs) == 2:
                return f"({self._var_expr(vs[1], env)} {self._var_expr(vs[0], env)})"

        # 3. `is given` / `is not given`
        if re.search(r"\bis\s+not\s+given\b", txt):
            v = next((t.val for t in toks if t.kind == "var"), None)
            if v:
                return f"{self._var_expr(v, env)}.isNone"
        if re.search(r"\bis\s+given\b", txt):
            v = next((t.val for t in toks if t.kind == "var"), None)
            if v:
                return f"{self._var_expr(v, env)}.isSome"

        # 4. `is empty` / `is not empty`
        if re.search(r"\bis\s+not\s+empty\b", txt):
            lhs_toks = self._toks_before_re(toks, r"\bis\s+not\s+empty\b")
            lhs = self.compile_expr(lhs_toks, env, line)
            return self._emit_is_empty(lhs, lhs_toks, env, negate=True)
        if re.search(r"\bis\s+empty\b", txt):
            lhs_toks = self._toks_before_re(toks, r"\bis\s+empty\b")
            lhs = self.compile_expr(lhs_toks, env, line)
            return self._emit_is_empty(lhs, lhs_toks, env, negate=False)

        # 5. `<A> [does not] contain[s] ...`
        if re.search(r"\bcontains?\b", txt):
            return self._compile_contains(toks, env, line)

        # 6. `<A> [does not] start[s] with ...` / `end[s] with ...`
        # Skip if the matching token is itself a 1-arg predicate `<ref>` (e.g. `<a>start with a ...</a>`), handled in Step 9.
        if re.search(r"\bstarts?\s+with\b", txt):
            if not self._is_unary_pred_ref_matching(toks, r"\bstarts?\s+with\b", line):
                return self._compile_starts_or_ends(toks, env, line, is_start=True)
        if re.search(r"\bends?\s+with\b", txt):
            if not self._is_unary_pred_ref_matching(toks, r"\bends?\s+with\b", line):
                return self._compile_starts_or_ends(toks, env, line, is_start=False)

        # 7. `<obj> [does not] have/has a[n] [non-null|null] <field-or-pred-ref>`
        if re.search(r"\b(?:has|have)\b", text_only):
            neg = bool(re.search(r"\b(?:does\s+not\s+have|do\s+not\s+have|not\s+have)\b", txt))
            lhs_toks = self._toks_before_re(toks, r"\b(?:does\s+not\s+have|do\s+not\s+have|has|have)\b")
            rhs_after = self._toks_after_re(toks, r"\b(?:does\s+not\s+have|do\s+not\s+have|has|have)\b")
            rhs_after_txt = " ".join(x.val.lower() for x in rhs_after if x.kind == "text")
            for t in rhs_after:
                if t.kind == "ref":
                    rsym = self.reg.resolve_tok(t, line, required=False)
                    if rsym is None:
                        continue
                    if rsym.field_name and ("non-null" in rhs_after_txt or re.search(r"\bnull\b", rhs_after_txt)):
                        lhs = self._unwrap_option_if_struct(self.compile_expr(lhs_toks, env, line), lhs_toks, env, line)
                        is_nonnull = "non-null" in rhs_after_txt
                        if neg:
                            is_nonnull = not is_nonnull
                        return f"({lhs}.{rsym.field_name}.isSome)" if is_nonnull else f"({lhs}.{rsym.field_name}.isNone)"
                    if rsym.kind in ("predicate", "algorithm") and rsym.return_type == "Bool":
                        lhs = self.compile_expr(lhs_toks, env, line)
                        lhs = self._coerce_arg_for_param(lhs, lhs_toks, rsym, env, line)
                        call = f"{self._fn_name_for(rsym)} {lhs}"
                        return f"!({call})" if neg else call

        # 8. `running <algo-ref> on/with <args> returns true/false` or `parsing <arg> as <algo-ref> does not return failure`
        if re.search(r"\b(?:does\s+not\s+)?returns?\s+(?:true|false|failure)\b", txt):
            m_ret = re.search(r"\b(?:does\s+not\s+)?returns?\s+(true|false|failure)\b", txt)
            if m_ret:
                neg = "does not" in m_ret.group(0)
                want = m_ret.group(1)
                lhs_toks = self._toks_before_re(toks, r"\b(?:does\s+not\s+)?returns?\s+(?:true|false|failure)\b")
                call_e = self.compile_expr(lhs_toks, env, line)
                if want == "failure":
                    return f"({call_e}.isSome)" if neg else f"({call_e}.isNone)"
                if want == "false":
                    neg = not neg
                return f"!({call_e})" if neg else call_e

        # 9. `<lhs> <predicate-ref> [<rhs>]`
        for idx, t in enumerate(toks):
            if t.kind == "ref":
                rsym = self.reg.resolve_tok(t, line, required=False)
                if rsym is not None and rsym.kind in ("predicate", "alias", "algorithm") and rsym.return_type == "Bool":
                    ctx_names = {cp.name for cp in rsym.context_params}
                    exp_ps = [p for p in rsym.params if not p.implicit and not p.instance and not is_proof_param(p) and p.name not in ctx_names]
                    proof_ps = [p for p in rsym.params if not p.implicit and not p.instance and is_proof_param(p)]
                    ctx_args = [env[cp.name] for cp in rsym.context_params if cp.name in env]
                    ctx_prefix = (" ".join(ctx_args) + " ") if ctx_args else ""
                    if len(exp_ps) == 1 and idx == len(toks) - 1:
                        lhs_toks = list(toks[:idx])
                        # Defer `X is A or <pred>` / `X is neither A nor <pred>` to `_compile_is_comparison`
                        if lhs_toks and lhs_toks[-1].kind == "text" and re.search(r"(?:\bor|\bnor|\band|,)\s*$", lhs_toks[-1].val, flags=re.I):
                            continue
                        sym_already_neg = bool(rsym.link_texts and re.search(r"\b(?:not|cannot|never)\b", rsym.link_texts[0], flags=re.I))
                        neg = (not sym_already_neg) and bool(re.search(r"\b(?:does\s+not|do\s+not|is\s+not|are\s+not)\b", t.val, flags=re.I))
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
                            lhs = self.compile_expr(lhs_toks, env, line)
                            lhs_ty = self._infer_toks_type(lhs_toks, env, line)
                            param_ty = exp_ps[0].type
                            if lhs_ty == "Option Char" and param_ty == "Char":
                                call = f"(match {lhs} with | some char => {self._fn_name_for(rsym)} {ctx_prefix}char | none => false)"
                                return f"!{call}" if neg else call
                            lhs = self._coerce_arg_for_param(lhs, lhs_toks, rsym, env, line)
                            lhs = self._maybe_refine_arg(lhs, lhs_ty, rsym, env)
                            proof_args = [
                                self.synthesize_call_proof_arg(pp.type, {exp_ps[0].name: lhs}, {exp_ps[0].name: lhs_ty}, env)
                                for pp in proof_ps
                            ]
                            tail_p = (" " + " ".join(proof_args)) if proof_args else ""
                            call = f"{self._fn_name_for(rsym)} {ctx_prefix}{lhs}{tail_p}"
                            return f"!({call})" if neg else call
                    req_exp_ps = [p for p in exp_ps if p.default is None and not p.optional]
                    if len(req_exp_ps) <= 2 <= len(exp_ps) and 0 < idx < len(toks) - 1:
                        lhs_toks = list(toks[:idx])
                        rhs_toks = list(toks[idx + 1 :])
                        # Defer `is ... <pred> [match] for ...` to `_compile_is_comparison` (handles `or`-lists and multiple targets)
                        if rhs_toks and rhs_toks[0].kind == "text" and (
                            re.match(r"^match\s+for\b", rhs_toks[0].val.strip(), flags=re.I)
                            or (re.search(r"\bmatch$", t.val.strip(), flags=re.I) and re.match(r"^for\b", rhs_toks[0].val.strip(), flags=re.I))
                        ):
                            continue
                        neg = bool(re.search(r"\b(?:does\s+not|do\s+not|is\s+not)\b", t.val, flags=re.I))
                        if lhs_toks and lhs_toks[-1].kind == "text":
                            m_neg = re.search(r"\b(?:is\s+not(?:\s+(?:an?|the))?|does\s+not|not)\s*$", lhs_toks[-1].val, flags=re.I)
                            if m_neg:
                                neg = True
                                rem = lhs_toks[-1].val[: m_neg.start()].strip()
                                lhs_toks = lhs_toks[:-1] + ([Tok("text", rem)] if rem else [])
                            else:
                                rem = re.sub(r"\bis(?:\s+(?:an?|the))?\s*$", "", lhs_toks[-1].val, flags=re.I).strip()
                                lhs_toks = lhs_toks[:-1] + ([Tok("text", rem)] if rem else [])
                        if rhs_toks and rhs_toks[0].kind == "text":
                            rem = re.sub(r"^(?:of|for|to|than)(?:\s+|$)", "", rhs_toks[0].val, flags=re.I).strip()
                            rhs_toks = ([Tok("text", rem)] if rem else []) + rhs_toks[1:]
                        if lhs_toks and rhs_toks:
                            lhs = self.compile_expr(lhs_toks, env, line)
                            rhs = self.compile_expr(rhs_toks, env, line)
                            lhs_ty_2 = self._infer_toks_type(lhs_toks, env, line)
                            rhs_ty_2 = self._infer_toks_type(rhs_toks, env, line)
                            lhs, lhs_ty_2 = self._coerce_narrowed_string_like(lhs, lhs_ty_2, exp_ps[0].type, env)
                            rhs, rhs_ty_2 = self._coerce_narrowed_string_like(rhs, rhs_ty_2, exp_ps[1].type, env)
                            lhs, lhs_ty_2 = self._coerce_seq_like(lhs, lhs_ty_2, exp_ps[0].type)
                            rhs, rhs_ty_2 = self._coerce_seq_like(rhs, rhs_ty_2, exp_ps[1].type)
                            proof_args = [
                                self.synthesize_call_proof_arg(
                                    pp.type,
                                    {exp_ps[0].name: lhs, exp_ps[1].name: rhs},
                                    {exp_ps[0].name: lhs_ty_2, exp_ps[1].name: rhs_ty_2},
                                    env,
                                )
                                for pp in proof_ps
                            ]
                            extra_defs = self._trailing_local_default_args(rsym, 2)
                            tail_parts = extra_defs + proof_args
                            tail_p = (" " + " ".join(tail_parts)) if tail_parts else ""
                            call = f"{self._fn_name_for(rsym)} {ctx_prefix}{lhs} {rhs}{tail_p}"
                            return f"!({call})" if neg else call

        # 10. General `is` / `identical to` / `equals` / `is equal to` / `are` comparisons
        cmp_scan_txt = " ".join(
            t.val.lower() for t in toks if t.kind == "text" or self._is_generic_cmp_ref(t, line)
        )
        if re.search(r"\b(?:is|are|equals|does\s+not\s+equal|do\s+not\s+equal)\b", cmp_scan_txt):
            return self._compile_is_comparison(toks, env, line)

        # 11. Bare boolean expression (e.g. `<var>flag</var>`)
        if len(toks) == 1 and toks[0].kind == "var":
            return self._var_expr(toks[0].val, env)

        raise CompileError(f"Unrecognized boolean condition: {tok_str(toks)}", source=self.source, line=line)

    def _is_generic_cmp_ref(self, tok: Tok, line: int) -> bool:
        """Return True if `tok` is a `<ref>` for a generic prose comparison verb (`is`, `identical to`, `equal`, `equals`)."""
        if tok.kind != "ref":
            return False
        if not _GENERIC_CMP_RE.match(tok.val.strip()):
            return False
        rsym = self.reg.resolve_tok(tok, line, required=False)
        if rsym is None:
            return True
        if rsym.kind in ("predicate", "alias", "algorithm") and rsym.return_type == "Bool":
            ctx_names = {cp.name for cp in rsym.context_params}
            exp_ps = [
                p
                for p in rsym.params
                if not p.implicit and not p.instance and not is_proof_param(p) and p.name not in ctx_names
            ]
            if exp_ps:
                return False
        return rsym.manual is not None or not rsym.params

    def _atom_arg(self, expr: str) -> str:
        s = expr.strip()
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*|(?:0x[0-9a-fA-F]+|\d+)", s):
            return s
        return self._paren(s)

    def _coerce_seq_like(self, expr: str, src_ty: str, dst_ty: str) -> tuple[str, str]:
        """Coerce between a `List`-backed expression and a nominal `SeqLike` type at explicit call boundaries."""
        if not src_ty or not dst_ty or src_ty == dst_ty:
            return expr, src_ty
        if seq_like_elem_type(dst_ty, self.reg) is not None and list_elem_type(src_ty, self.reg) is not None:
            return f"(Bikeshed2Lean.SeqLike.ofList {self._atom_arg(expr)})", dst_ty
        if list_elem_type(dst_ty, self.reg) is not None and seq_like_elem_type(src_ty, self.reg) is not None:
            return f"(Bikeshed2Lean.SeqLike.toList {self._atom_arg(expr)})", dst_ty
        return expr, src_ty

    def _resolve_converted_target_type(self, after_toks: list[Tok], line: int) -> str | None:
        """Resolve the target Lean type in `<expr>, converted to a[n] <type-ref-or-phrase>`."""
        for t in after_toks:
            if t.kind == "ref":
                rsym = self.reg.resolve_tok(t, line, required=False)
                if rsym is not None and rsym.kind in ("type", "struct", "enum", "sum"):
                    return self.reg.ref_for_lean(rsym)
        phrase = " ".join(t.val.lower() for t in after_toks if t.kind in ("text", "ref")).strip(" .,;")
        phrase = re.sub(r"^(?:a|an|the)\s+", "", phrase).strip()
        if not phrase:
            return None
        # Look up matching registered `kind == "type"` symbol by link text (local spec first, then imported specs).
        for spec_key in (self.reg.current_spec, *(sp for sp, lt in self.reg.by_text if lt == phrase and sp != self.reg.current_spec)):
            cands = self.reg.by_text.get((spec_key, phrase))
            if not cands:
                continue
            for sym in cands:
                if sym.kind == "type":
                    return self.reg.ref_for_lean(sym)
        return None

    def _is_unary_pred_ref_matching(self, toks: list[Tok], pat: str, line: int) -> bool:
        for idx, t in enumerate(toks):
            if t.kind == "ref" and idx == len(toks) - 1 and re.search(pat, t.val, flags=re.I):
                rsym = self.reg.resolve_tok(t, line, required=False)
                if rsym is not None and rsym.kind in ("predicate", "alias", "algorithm") and rsym.return_type == "Bool":
                    ctx_names = {cp.name for cp in rsym.context_params}
                    exp_ps = [p for p in rsym.params if not p.implicit and not p.instance and not is_proof_param(p) and p.name not in ctx_names]
                    if len(exp_ps) == 1:
                        return True
        return False

    def _unwrap_option_if_struct(self, expr: str, toks: list[Tok], env: dict[str, str], line: int) -> str:
        ty = self._infer_toks_type(toks, env, line)
        if ty.startswith("Option "):
            return f"({expr}.getD default)"
        return expr

    def _coerce_narrowed_string_like(self, expr: str, src_ty: str, dst_ty: str, env: dict[str, str]) -> tuple[str, str]:
        """Coerce a non-`String` (`StringLike`) expression narrowed via a `value_type == "String"` guard."""
        if dst_ty == "String" and src_ty != "String" and env.get(f"_narrowed_vt_{expr}") == "String":
            arg = expr if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", expr) else self._paren(expr)
            return f"(Bikeshed2Lean.StringLike.toString {arg})", "String"
        return expr, src_ty

    def _coerce_arg_for_param(self, expr: str, toks: list[Tok], rsym: Symbol, env: dict[str, str], line: int) -> str:
        ctx_names = {cp.name for cp in rsym.context_params}
        exp_ps = [p for p in rsym.params if not p.implicit and not p.instance and not is_proof_param(p) and p.name not in ctx_names]
        if not exp_ps:
            return expr
        want = exp_ps[0].type
        got = self._infer_toks_type(toks, env, line)
        if got.startswith("Option ") and want and not want.startswith("Option "):
            if want == "Char":
                return f"({expr}.getD '\\x00')"
            if want == "Nat":
                return f"({expr}.getD 0)"
            if want == "String":
                return f"({expr}.getD \"\")"
            return f"({expr}.getD default)"
        got_wrap = self.reg.find_wrapper_type(got)
        if got_wrap is not None and got_wrap.refined_base and want:
            if want.split(".")[-1] == got_wrap.refined_base.split(".")[-1]:
                return f"{expr}.val"
            if want == "String":
                return f"{expr}.val.val" if self.reg.find_refined_type(got_wrap.refined_base) is not None else f"{expr}.val"
        got_ref = self.reg.find_refined_type(got)
        if got_ref is not None and (got_ref.refined_base or "String") == "String" and want == "String":
            return f"({expr}).val"
        coerced, got = self._coerce_narrowed_string_like(expr, got, want, env)
        coerced, _ = self._coerce_seq_like(coerced, got, want)
        return coerced

    def _emit_is_empty(self, expr: str, lhs_toks: list[Tok], env: dict[str, str], *, negate: bool) -> str:
        ty = self._infer_toks_type(lhs_toks, env, 0)
        if ty == "String":
            return f"({expr} != \"\")" if negate else f"({expr} == \"\")"
        ref_sym = self.reg.find_refined_type(ty)
        if ref_sym is not None and (ref_sym.refined_base or "String") == "String":
            return f"({expr}.val != \"\")" if negate else f"({expr}.val == \"\")"
        wrap_sym = self.reg.find_wrapper_type(ty)
        if wrap_sym is not None and wrap_sym.refined_base:
            if self.reg.find_refined_type(wrap_sym.refined_base) is not None:
                return f"({expr}.val.val != \"\")" if negate else f"({expr}.val.val == \"\")"
            if wrap_sym.refined_base == "String":
                return f"({expr}.val != \"\")" if negate else f"({expr}.val == \"\")"
        sum_sym = self.reg.find_sum_type(ty)
        if sum_sym is not None:
            proj = self.project_sum_list(sum_sym, expr, env)
            return f"(!({proj}.isEmpty))" if negate else f"({proj}.isEmpty)"
        if seq_like_elem_type(ty, self.reg) is not None:
            lst = f"(Bikeshed2Lean.SeqLike.toList {self._atom_arg(expr)})"
            return f"(!({lst}.isEmpty))" if negate else f"({lst}.isEmpty)"
        return f"(!({expr}.isEmpty))" if negate else f"({expr}.isEmpty)"

    def impossible_sum_branch_proof(self, sum_sym: Symbol, expr: str, env: dict[str, str]) -> str:
        """Synthesize a spec-agnostic proof term discharging an unreachable sum-type match arm."""
        # Collect struct predicates and transitive invariant deps separately so `first | ...` avoids unused simp args.
        pred_defs: list[str] = []
        inv_roots: list[str] = []
        active_hints = " ".join(
            str(v)
            for k, v in env.items()
            if k.startswith("_sum_") or k.startswith("_proof_") or k == "_known_sum_preds"
        )
        for sym in self.reg.local_symbols.values():
            if sym.kind == "struct" and sym.fields and any(f.type.split(".")[-1] == sum_sym.local_name for f in sym.fields):
                if sym.invariant_fn and sym.invariant_fn not in inv_roots:
                    inv_roots.append(sym.invariant_fn)
                for ps in self.reg.local_symbols.values():
                    if ps.kind in ("predicate", "alias") and ps.local_name not in pred_defs:
                        if any(p.type.split(".")[-1] == sym.local_name for p in ps.params):
                            if not active_hints or ps.local_name in active_hints:
                                pred_defs.append(ps.local_name)
        sum_only_inv_defs = (
            self.reg.collect_focused_inv_deps(inv_roots, [sum_sym.local_name])
            if inv_roots
            else []
        )
        focused_inv_defs = (
            self.reg.collect_focused_inv_deps(inv_roots, [sum_sym.local_name] + pred_defs)
            if inv_roots
            else []
        )
        inv_defs = self.reg.collect_transitive_pred_deps(inv_roots) if inv_roots else []
        # Try bare `simp_all +zetaDelta` first, then struct predicates (with `dup_prop_hyps`), then narrowly focused
        # invariant deps, then broader tiers so `linter.unusedSimpArgs` never triggers.
        arms: list[str] = ["(simp_all +zetaDelta; done)"]
        if pred_defs or inv_defs:
            arms.append("(dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done)")
        if pred_defs:
            arms.append(f"(simp_all +zetaDelta [{', '.join(pred_defs)}]; done)")
            arms.append(
                f"(dup_prop_hyps; (try simp +zetaDelta [{', '.join(pred_defs)}] at *); simp_all +zetaDelta; done)"
            )
        inv_tiers: list[list[str]] = []
        for cand_tier in (sum_only_inv_defs, focused_inv_defs, inv_defs):
            if cand_tier and cand_tier not in inv_tiers:
                inv_tiers.append(cand_tier)
        for tier in inv_tiers:
            # Run `dup_prop_hyps` first so forward-depended hypotheses (e.g. `_h_ro_inv_<param>` locked by a later `if`)
            # are duplicated before `simp` runs, avoiding ghost `linter.unusedSimpArgs` from failed non-dup arms.
            arms.append(
                f"(dup_prop_hyps; (try simp +zetaDelta [{', '.join(tier)}] at *); simp_all +zetaDelta; done)"
            )
            combined = pred_defs + [d for d in tier if d not in pred_defs]
            if pred_defs and len(combined) > max(len(pred_defs), len(tier)):
                arms.append(
                    f"(dup_prop_hyps; (try simp +zetaDelta [{', '.join(combined)}] at *); simp_all +zetaDelta; done)"
                )
        close_tac = f"first | {' | '.join(arms)}" if len(arms) > 1 else "simp_all +zetaDelta"
        m_opt = re.search(r"\(([A-Za-z_][A-Za-z0-9_']*)\.getD\s+default\)", expr)
        if m_opt:
            opt_v = m_opt.group(1)
            none_close = "(first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done))"
            return (
                f"False.elim (by cases {opt_v} with "
                f"| none => {none_close} "
                f"| some value => {close_tac})"
            )
        return f"False.elim (by {close_tac})"

    def project_sum_list(self, sum_sym: Symbol, expr: str, env: dict[str, str]) -> str:
        """Project a sum-typed expression `expr : sum_sym` to its `is_list` payload with zero dummy fallback."""
        narrowed = env.get(f"_sum_list_{expr}")
        if narrowed:
            return narrowed
        ctors = sum_sym.ctors or []
        list_c = next((c for c in ctors if c.is_list), None)
        if list_c is None:
            return expr
        arms = [f"| .{list_c.ctor} items => items"]
        proof = self.impossible_sum_branch_proof(sum_sym, expr, env)
        for c in ctors:
            if c.ctor == list_c.ctor:
                continue
            pat = f".{c.ctor} _" if c.payload_type else f".{c.ctor}"
            arms.append(f"| {pat} => {proof}")
        return f"(match caseProof : {expr} with {' '.join(arms)})"

    def _compile_contains(self, toks: list[Tok], env: dict[str, str], line: int) -> str:
        # Only inspect negation UP TO AND INCLUDING the `contains?` verb (NOT inside RHS predicates like `that is not`)!
        before_verb = self._toks_before_re(toks, r"\bcontains?\b")
        lhs_toks = self._toks_before_re(toks, r"\b(?:does\s+not\s+|do\s+not\s+)?contains?\b")
        rhs_toks = self._toks_after_re(toks, r"\bcontains?\b")
        verb_tok = next((t for t in toks if t.kind == "ref" and re.search(r"\bcontains?\b", t.val, flags=re.I)), None)
        neg = any(
            t.kind in ("text", "ref") and re.search(r"\b(?:does\s+not|do\s+not|not)\b", t.val, flags=re.I)
            for t in (before_verb + ([verb_tok] if verb_tok is not None else []))
        )
        if lhs_toks and lhs_toks[-1].kind == "text":
            cleaned = re.sub(r"\b(?:does\s+not|do\s+not|not)\s*$", "", lhs_toks[-1].val, flags=re.I).strip()
            if cleaned:
                lhs_toks[-1] = Tok("text", cleaned)
            else:
                lhs_toks.pop()
        lhs = self.compile_expr(lhs_toks, env, line)
        lhs_ty = self._infer_toks_type(lhs_toks, env, line)
        if lhs_ty == "Option String":
            lhs = f"({lhs}.getD \"\")"
            lhs_ty = "String"
        lhs_ref = self.reg.find_refined_type(lhs_ty)
        lhs_wrap = self.reg.find_wrapper_type(lhs_ty)
        if lhs_ty == "String" or (lhs_ref is not None and (lhs_ref.refined_base or "String") == "String"):
            list_lhs = f"{lhs}.toList"
        elif lhs_wrap is not None:
            list_lhs = f"{lhs}.val.toList"
        else:
            list_lhs = lhs
        rhs_txt = " ".join(t.val.lower() for t in rhs_toks if t.kind == "text")
        rhs_full = " ".join(t.val.lower() for t in rhs_toks if t.kind in ("text", "ref"))

        # `contains at least <N> code points/bytes/items`
        m_atleast = re.search(r"\bat\s+least\s+(one|two|three|four|five|\d+)\s+(?:code\s+points?|bytes?|items?)\b", rhs_full)
        if m_atleast:
            n_raw = m_atleast.group(1)
            n_val = _WORD_NUMS[n_raw] if n_raw in _WORD_NUMS else int(n_raw)
            inner = f"{list_lhs}.length ≥ {n_val}"
            return f"!({inner})" if neg else f"({inner})"

        # `contains a U+XXXX and the two code points following it are not <set>`
        if "following it are not" in rhs_txt:
            cps = [t for t in rhs_toks if t.kind == "cp"]
            refs = [t for t in rhs_toks if t.kind == "ref"]
            pred_sym = None
            for r in refs:
                rs = self.reg.resolve_tok(r, line, required=False)
                if rs is not None and rs.kind in ("set", "predicate"):
                    pred_sym = rs
                    break
            if cps and pred_sym is not None:
                marker = lean_char(int(cps[0].meta["int"]))
                res = f"Bikeshed2Lean.hasFollowingPairViolation {marker} {self._fn_name_for(pred_sym)} {list_lhs}"
                return f"!({res})" if neg else res

        # `contains a code point that is not a radix-<R> digit`
        if "radix-" in rhs_txt and "not" in rhs_txt:
            r_vars = [t.val for t in rhs_toks if t.kind == "var"]
            r_expr = self._var_expr(r_vars[0], env) if r_vars else "10"
            inner = f"{list_lhs}.any (fun char => !(Bikeshed2Lean.isRadixDigit {r_expr} char))"
            return f"!({inner})" if neg else f"({inner})"

        # `contains a code point that is not a <set> [and not U+XXXX]`
        if re.search(r"\bthat\s+is\s+not\b", rhs_txt):
            conds: list[str] = []
            for t in rhs_toks:
                if t.kind == "ref":
                    rs = self.reg.resolve_tok(t, line, required=False)
                    if rs is not None and rs.kind in ("set", "predicate"):
                        conds.append(f"!({self._fn_name_for(rs)} char)")
                elif t.kind == "cp":
                    conds.append(f"char != {lean_char(int(t.meta['int']))}")
            if conds:
                inner = f"{list_lhs}.any (fun char => {' && '.join(conds)})"
                return f"!({inner})" if neg else f"({inner})"

        # `contains any leading or trailing <set-ref>`
        if "leading or trailing" in rhs_txt:
            r0 = next((t for t in rhs_toks if t.kind == "ref"), None)
            if r0 is not None:
                psym = self.reg.resolve_tok(r0, line, required=True)
                assert psym is not None
                res = f"Bikeshed2Lean.hasLeadingOrTrailing {self._fn_name_for(psym)} {list_lhs}"
                return f"!({res})" if neg else res

        # `contains only <set-ref>`
        if "only" in rhs_txt:
            r0 = next((t for t in rhs_toks if t.kind == "ref"), None)
            if r0 is not None:
                psym = self.reg.resolve_tok(r0, line, required=True)
                assert psym is not None
                inner = f"{list_lhs}.all {self._fn_name_for(psym)}"
                return f"!({inner})" if neg else f"({inner})"

        # `contains a <escaped-unit-ref>` or `contains any <set-ref>`
        refs = [t for t in rhs_toks if t.kind == "ref"]
        if len(refs) == 1 and not any(t.kind in ("var", "code", "cp", "byte") for t in rhs_toks):
            rsym = self.reg.resolve_tok(refs[0], line, required=True)
            assert rsym is not None
            if rsym.kind == "unit":
                fn = self._fn_name_for(rsym)
                res = f"{fn} {lhs}" if lhs_ty == "String" else f"{rsym.list_helper or fn} {list_lhs}"
                return f"!({res})" if neg else res
            if rsym.kind == "set":
                inner = f"{list_lhs}.any {self._fn_name_for(rsym)}"
                return f"!({inner})" if neg else f"({inner})"

        # General membership: `list.contains item` (or `map.any (·.1 == key)` for pair lists)
        rhs = self.compile_expr(rhs_toks, env, line)
        if re.search(r"List\s*\([^)]*×", lhs_ty) or lhs_ty.endswith("Map") or "Map " in lhs_ty:
            inner = f"{lhs}.any (fun entry => entry.1 == {rhs})"
        else:
            inner = f"{list_lhs}.contains {rhs}"
        return f"!({inner})" if neg else f"({inner})"

    def _compile_starts_or_ends(self, toks: list[Tok], env: dict[str, str], line: int, *, is_start: bool) -> str:
        kw = "starts?" if is_start else "ends?"
        before_verb = self._toks_before_re(toks, rf"\b{kw}\s+with\b")
        lhs_toks = self._toks_before_re(toks, rf"\b(?:does\s+not\s+|do\s+not\s+)?{kw}\s+with\b")
        rhs_toks = self._toks_after_re(toks, rf"\b{kw}\s+with\b")
        verb_tok = next((t for t in toks if t.kind == "ref" and re.search(rf"\b{kw}\s+with\b", t.val, flags=re.I)), None)
        neg = any(
            t.kind in ("text", "ref") and re.search(r"\b(?:does\s+not|do\s+not|not)\b", t.val, flags=re.I)
            for t in (before_verb + ([verb_tok] if verb_tok is not None else []))
        )
        if lhs_toks and lhs_toks[-1].kind == "text":
            cleaned = re.sub(r"\b(?:does\s+not|do\s+not|not)\s*$", "", lhs_toks[-1].val, flags=re.I).strip()
            if cleaned:
                lhs_toks[-1] = Tok("text", cleaned)
            else:
                lhs_toks.pop()
        lhs = self.compile_expr(lhs_toks, env, line)
        lhs_ty = self._infer_toks_type(lhs_toks, env, line)
        rhs_txt = " ".join(t.val.lower() for t in rhs_toks if t.kind == "text").strip()

        # `remaining starts with two <set-ref>`
        if is_start and re.search(r"\btwo\b", rhs_txt):
            r0 = next((t for t in rhs_toks if t.kind == "ref"), None)
            if r0 is not None:
                psym = self.reg.resolve_tok(r0, line, required=True)
                assert psym is not None
                list_lhs = f"{lhs}.toList" if lhs_ty == "String" else lhs
                res = f"Bikeshed2Lean.startsWithTwo {self._fn_name_for(psym)} {list_lhs}"
                return f"!({res})" if neg else res

        # Support `starts with A or B`
        alts = self._split_value_or_list(rhs_toks)
        parts: list[str] = []
        for alt in alts:
            # Strip leading article (`an U+002F`)
            a_clean = list(alt)
            while a_clean and a_clean[0].kind == "text":
                c = re.sub(r"^(?:an?|the)(?:\s+|$)", "", a_clean[0].val, flags=re.I).strip()
                if c != a_clean[0].val:
                    if c:
                        a_clean[0] = Tok("text", c)
                    else:
                        a_clean.pop(0)
                else:
                    break
            if lhs_ty == "List Char" and is_start:
                if len(a_clean) == 1 and a_clean[0].kind == "cp":
                    parts.append(f"({lhs}.head? == some {lean_char(int(a_clean[0].meta['int']))})")
                elif len(a_clean) == 1 and a_clean[0].kind == "code":
                    parts.append(f"((({lean_str(a_clean[0].val)} : String).toList).isPrefixOf {lhs})")
                else:
                    ae = self.compile_expr(a_clean, env, line)
                    parts.append(f"(({ae}.toList).isPrefixOf {lhs})")
            else:
                if len(a_clean) == 1 and a_clean[0].kind == "cp":
                    lit = lean_str(chr(int(a_clean[0].meta["int"])))
                elif len(a_clean) == 1 and a_clean[0].kind == "code":
                    lit = lean_str(a_clean[0].val)
                else:
                    lit = self.compile_expr(a_clean, env, line)
                method = "startsWith" if is_start else "endsWith"
                parts.append(f"({lhs}.{method} {lit})")
        if len(parts) == 1:
            inner = parts[0]
            return f"!{inner}" if neg else inner
        if neg:
            return " && ".join(f"!{p}" for p in parts)
        return " || ".join(parts)

    def _coalesce_cmp_toks(self, toks: list[Tok], line: int) -> list[Tok]:
        """Turn generic comparison `<ref>` tokens into text and merge adjacent text tokens for verb matching."""
        out: list[Tok] = []
        for t in toks:
            nt = Tok("text", t.val) if self._is_generic_cmp_ref(t, line) else t
            if nt.kind == "text" and out and out[-1].kind == "text":
                sep = " " if (out[-1].val and nt.val and not out[-1].val[-1].isspace() and not nt.val[0].isspace()) else ""
                out[-1] = Tok("text", out[-1].val + sep + nt.val)
            else:
                out.append(nt)
        return out

    @staticmethod
    def _emit_cmp(lhs_cmp: str, rhs_cmp: str, *, neg: bool, is_equality: bool) -> str:
        if is_equality:
            op = "!=" if neg else "=="
            return f"({lhs_cmp} {op} {rhs_cmp})"
        ident_e = f"(Bikeshed2Lean.isIdentical ({lhs_cmp}) ({rhs_cmp}))"
        return f"!{ident_e}" if neg else ident_e

    def _compile_is_comparison(self, toks: list[Tok], env: dict[str, str], line: int) -> str:
        toks = self._coalesce_cmp_toks(toks, line)

        # Symmetric plural form: `<A> and <B> are [not] (equal|identical) [to each other]`
        if toks and toks[-1].kind == "text":
            m_sym = re.search(
                r"\bare\s+(not\s+)?(equal|identical)(?:\s+to\s+each\s+other)?\s*\.?$",
                toks[-1].val,
                flags=re.I,
            )
            if m_sym:
                pre_tail = toks[-1].val[: m_sym.start()].strip()
                subj_toks = toks[:-1] + ([Tok("text", pre_tail)] if pre_tail else [])
                a_toks = self._toks_before_re(subj_toks, r"\band\b")
                b_toks = self._toks_after_re(subj_toks, r"\band\b")
                if a_toks and b_toks:
                    sym_neg = bool(m_sym.group(1))
                    sym_kind = m_sym.group(2).lower()
                    if sym_kind == "equal":
                        sym_verb = "is not equal to" if sym_neg else "is equal to"
                    else:
                        sym_verb = "is not identical to" if sym_neg else "is identical to"
                    a_expr = self.compile_expr(a_toks, env, line)
                    return self._compile_single_is(a_expr, a_toks, sym_verb, b_toks, env, line)

        # Find the first top-level comparison verb (`is`, `identical to`, `equals`, `is equal to`, `are`, etc.)
        verb_idx: int | None = None
        verb_match: re.Match[str] | None = None
        verb_pat = re.compile(
            r"\b(?:is\s+not\s+greater\s+than\s+or\s+equal\s+to|is\s+greater\s+than\s+or\s+equal\s+to|"
            r"is\s+less\s+than\s+or\s+equal\s+to|is\s+greater\s+than|is\s+less\s+than|"
            r"is\s+not\s+equal\s+to|is\s+equal\s+to|are\s+not\s+equal\s+to|are\s+equal\s+to|"
            r"does\s+not\s+equal|do\s+not\s+equal|equals|"
            r"is\s+not\s+identical\s+to|is\s+identical\s+to|are\s+not\s+identical\s+to|are\s+identical\s+to|"
            r"are\s+not\s+in\s+the\s+ranges|are\s+in\s+the\s+ranges|"
            r"is\s+not\s+in\s+the\s+range|is\s+in\s+the\s+range|"
            r"is\s+not|is|are\s+not|are)\b",
            re.I,
        )
        for idx, t in enumerate(toks):
            if t.kind == "text":
                m = verb_pat.search(t.val)
                if m:
                    verb_idx = idx
                    verb_match = m
                    break
        if verb_idx is None or verb_match is None:
            raise CompileError(f"Expected comparison verb in: {tok_str(toks)}", source=self.source, line=line)

        t_v = toks[verb_idx]
        pre = t_v.val[: verb_match.start()].strip()
        post = t_v.val[verb_match.end() :].strip()
        lhs_toks = toks[:verb_idx] + ([Tok("text", pre)] if pre else [])
        rhs_toks = ([Tok("text", post)] if post else []) + toks[verb_idx + 1 :]
        verb = clean_ws_lower(verb_match.group(0))

        # Special LHS 1: `the next two bytes after <byte> in <input> are [not] in the ranges ...`
        lhs_full = " ".join(t.val.lower() for t in lhs_toks if t.kind in ("text", "ref")).strip()
        if "next two bytes after" in lhs_full and "in the ranges" in verb:
            vs = [t.val for t in lhs_toks if t.kind == "var"]
            seq_e = self._var_expr(vs[-1], env) if vs else "input"
            seq_ty = self._var_type(vs[-1], env) if vs else ""
            seq_arg = f"(Bikeshed2Lean.SeqLike.toList {self._atom_arg(seq_e)})" if seq_like_elem_type(seq_ty, self.reg) is not None else seq_e
            idx_v = env.get("_idx", "_idx")
            neg = "not" in verb
            lits = [int(t.meta["int"]) for t in rhs_toks if t.kind == "byte"]
            range_clauses: list[str] = []
            for ri in range(0, len(lits) - 1, 2):
                lo, hi = lits[ri], lits[ri + 1]
                range_clauses.append(f"(0x{lo:02X} ≤ byte && byte ≤ 0x{hi:02X})")
            pred_body = " || ".join(range_clauses)
            pred_fn = f"(fun byte => {pred_body})"
            check = f"(Bikeshed2Lean.hasTwoFollowing {pred_fn} {seq_arg} {idx_v})"
            return f"!{check}" if neg else check

        # Special LHS 2: `any [but the last] item in <list> is <ineq/eq> <rhs>`
        if re.match(r"^any\s+(?:but\s+the\s+last\s+)?item\s+in\b", lhs_full):
            vs = [t.val for t in lhs_toks if t.kind == "var"]
            if vs:
                seq_e = self._var_expr(vs[-1], env)
                sty = self._var_type(vs[-1], env)
                sl_el = seq_like_elem_type(sty, self.reg)
                if sl_el is not None:
                    seq_e = f"(Bikeshed2Lean.SeqLike.toList {self._atom_arg(seq_e)})"
                if "but the last" in lhs_full:
                    seq_e = f"({seq_e}.dropLast)"
                sub_env = dict(env)
                sub_env["item"] = "item"
                if sl_el is not None:
                    sub_env["_ty_item"] = sl_el
                elif sty.startswith("List "):
                    sub_env["_ty_item"] = sty[5:].strip()
                item_cond = self._compile_single_is("item", [Tok("var", "item")], verb, rhs_toks, sub_env, line)
                return f"({seq_e}.any (fun item => {item_cond}))"

        # Special LHS 3: Factored possessive subjects (`its <f1> or <f2> <verb> <rhs>` or `<var>'s <f1> or <f2> <verb> <rhs>`)
        if any(t.kind == "text" and re.search(r"\bor\b", t.val, flags=re.I) for t in lhs_toks):
            obj_prefix: list[Tok] | None = None
            if lhs_toks and lhs_toks[0].kind == "text" and re.match(r"^its\b", lhs_toks[0].val, flags=re.I):
                obj_prefix = [Tok("text", "its")]
            elif len(lhs_toks) >= 2 and lhs_toks[0].kind == "var" and lhs_toks[1].kind == "text" and lhs_toks[1].val.lstrip().startswith("'s"):
                obj_prefix = [lhs_toks[0], Tok("text", "'s")]
            if obj_prefix is not None:
                refs = [t for t in lhs_toks if t.kind == "ref"]
                if len(refs) >= 2:
                    sub_conds = []
                    for r in refs:
                        s_lhs = obj_prefix + [r]
                        s_expr = self.compile_expr(s_lhs, env, line)
                        sub_conds.append(self._paren(self._compile_single_is(s_expr, s_lhs, verb, rhs_toks, env, line)))
                    return " || ".join(sub_conds)

        lhs_expr = self.compile_expr(lhs_toks, env, line)

        # Factored `X is neither A nor B`
        if verb in ("is", "are") and rhs_toks and rhs_toks[0].kind == "text" and re.match(r"^neither(?:\s|$)", rhs_toks[0].val, flags=re.I):
            r_rest = [Tok(t.kind, t.val, dict(t.meta)) for t in rhs_toks]
            r_rest[0].val = re.sub(r"^neither(?:\s+|$)", "", r_rest[0].val, flags=re.I).strip()
            if not r_rest[0].val:
                r_rest.pop(0)
            a_toks = self._toks_before_re(r_rest, r"\bnor\b")
            b_toks = self._toks_after_re(r_rest, r"\bnor\b")
            if a_toks and b_toks:
                ca = self._compile_single_is(lhs_expr, lhs_toks, "is not", a_toks, env, line)
                cb = self._compile_single_is(lhs_expr, lhs_toks, "is not", b_toks, env, line)
                return f"{self._paren(ca)} && {self._paren(cb)}"

        # Factored `X is not A and not B`
        if verb in ("is not", "are not", "is not identical to", "are not identical to", "is not equal to", "are not equal to"):
            rhs_txt_only = " ".join(t.val.lower() for t in rhs_toks if t.kind == "text")
            if re.search(r"\band\s+not\b", rhs_txt_only):
                a_toks = self._toks_before_re(rhs_toks, r"\band\s+not\b")
                b_toks = self._toks_after_re(rhs_toks, r"\band\s+not\b")
                if a_toks and b_toks:
                    ca = self._compile_single_is(lhs_expr, lhs_toks, verb, a_toks, env, line)
                    cb = self._compile_single_is(lhs_expr, lhs_toks, verb, b_toks, env, line)
                    return f"{self._paren(ca)} && {self._paren(cb)}"

        # Multi-value RHS: `X is [either] A, B, or C` / `X is not A or B` / `X is equal to A or B`
        if verb in (
            "is",
            "is not",
            "are",
            "are not",
            "is identical to",
            "is not identical to",
            "are identical to",
            "are not identical to",
            "is equal to",
            "is not equal to",
            "are equal to",
            "are not equal to",
            "equals",
            "does not equal",
            "do not equal",
        ):
            alts = self._split_value_or_list(rhs_toks)
            if len(alts) > 1:
                is_eq_v = "equal" in verb
                neg_v = "is not equal to" if is_eq_v else "is not"
                pos_v = "is equal to" if is_eq_v else "is"
                if "not" in verb:
                    return " && ".join(self._paren(self._compile_single_is(lhs_expr, lhs_toks, neg_v, a, env, line)) for a in alts)
                return " || ".join(self._paren(self._compile_single_is(lhs_expr, lhs_toks, pos_v, a, env, line)) for a in alts)

        return self._compile_single_is(lhs_expr, lhs_toks, verb, rhs_toks, env, line)

    @staticmethod
    def _split_value_or_list(toks: list[Tok]) -> list[list[Tok]]:
        # Strip leading `either `
        toks = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
        if toks and toks[0].kind == "text":
            cleaned = re.sub(r"^either(?:\s+|$)", "", toks[0].val, flags=re.I).strip()
            if cleaned != toks[0].val:
                if cleaned:
                    toks[0].val = cleaned
                else:
                    toks.pop(0)
        txt = " ".join(t.val.lower() for t in toks if t.kind == "text")
        if "in the range" in txt:
            return [toks]
        # If `"match for"` appears AFTER an earlier `or` (e.g. `"a" or a case-insensitive match for "b"`),
        # split ONLY before `"match for"` so `"match for a, b, or c"` stays intact as one alternative!
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        seen_match_for = False
        for t in toks:
            if t.kind == "text" and not seen_match_for:
                m_mf = re.search(r"\bmatch\s+for\b", t.val, flags=re.I)
                if m_mf:
                    prefix = t.val[: m_mf.start()]
                    suffix = t.val[m_mf.start() :]
                    segs = re.split(r"(?:,\s*(?:or(?:\s+|$))?|(?:\s+|^)\bor\b(?:\s+|$))", prefix, flags=re.I)
                    for si, sg in enumerate(segs):
                        if si > 0 and cur:
                            parts.append(cur)
                            cur = []
                        if sg.strip():
                            cur.append(Tok("text", sg.strip()))
                    if suffix.strip():
                        cur.append(Tok("text", suffix.strip()))
                    seen_match_for = True
                    continue
                segs = re.split(r"(?:,\s*(?:or(?:\s+|$))?|(?:\s+|^)\bor\b(?:\s+|$))", t.val, flags=re.I)
                for si, sg in enumerate(segs):
                    if si > 0 and cur:
                        parts.append(cur)
                        cur = []
                    if sg.strip():
                        cur.append(Tok("text", sg.strip()))
            else:
                cur.append(t)
        if cur:
            parts.append(cur)
        return [p for p in parts if p]

    def _compile_single_is(
        self,
        lhs_expr: str,
        lhs_toks: list[Tok],
        verb: str,
        rhs_toks: list[Tok],
        env: dict[str, str],
        line: int,
    ) -> str:
        neg = "not" in verb
        is_equality = "equal" in verb
        rhs_txt = " ".join(t.val.lower() for t in rhs_toks if t.kind == "text").strip(" .")
        rhs_refs = [t for t in rhs_toks if t.kind == "ref"]
        lhs_ty = self._infer_toks_type(lhs_toks, env, line)

        # Numeric inequalities (auto-unwrap `Option Nat` / convert `UIntN` to `Nat` symmetrically)
        if any(k in verb for k in ("greater than", "less than")):
            rhs = self.compile_expr(rhs_toks, env, line)
            rhs_ty = self._infer_toks_type(rhs_toks, env, line)
            lhs_is_byte_lit = len(lhs_toks) == 1 and lhs_toks[0].kind == "byte"
            rhs_is_byte_lit = len(rhs_toks) == 1 and rhs_toks[0].kind == "byte"
            lhs_num = (
                f"({lhs_expr}.getD 0)"
                if lhs_ty == "Option Nat"
                else (f"({lhs_expr}.toNat)" if (uint_bound(lhs_ty) is not None and not lhs_is_byte_lit) else lhs_expr)
            )
            rhs_num = (
                f"({rhs}.getD 0)"
                if rhs_ty == "Option Nat"
                else (f"({rhs}.toNat)" if (uint_bound(rhs_ty) is not None and not rhs_is_byte_lit) else rhs)
            )
            if "greater than or equal to" in verb:
                return f"(!({lhs_num} ≥ {rhs_num}))" if neg else f"({lhs_num} ≥ {rhs_num})"
            if "less than or equal to" in verb:
                return f"({lhs_num} ≤ {rhs_num})"
            if "greater than" in verb:
                return f"({lhs_num} > {rhs_num})"
            if "less than" in verb:
                return f"({lhs_num} < {rhs_num})"

        # Range test: `is [not] in the range X to Y, inclusive` (static literals OR dynamic expressions)
        if "in the range" in verb:
            lits = [t for t in rhs_toks if t.kind in ("cp", "byte")]
            if len(lits) == 2 and not any(t.kind in ("var", "ref") for t in rhs_toks):
                lo, hi = int(lits[0].meta["int"]), int(lits[1].meta["int"])
                if lits[0].kind == "byte":
                    cond = f"(0x{lo:02X} ≤ {lhs_expr} && {lhs_expr} ≤ 0x{hi:02X})"
                else:
                    lhs_nat = char_to_nat_expr(lhs_expr, lhs_ty, env)
                    cond = f"(0x{lo:04X} ≤ {lhs_nat} && {lhs_nat} ≤ 0x{hi:04X})"
                return f"!{cond}" if neg else cond
            lo_toks = self._toks_before_re(rhs_toks, r"\bto\b")
            hi_toks = self._toks_after_re(rhs_toks, r"\bto\b")
            if hi_toks and hi_toks[-1].kind == "text":
                cl = re.sub(r",?\s*\binclusive\b\.?$", "", hi_toks[-1].val, flags=re.I).strip()
                hi_toks = hi_toks[:-1] + ([Tok("text", cl)] if cl else [])
            if lo_toks and hi_toks:
                lo_e = self.compile_expr(lo_toks, env, line)
                hi_e = self.compile_expr(hi_toks, env, line)
                lo_ty = self._infer_toks_type(lo_toks, env, line)
                hi_ty = self._infer_toks_type(hi_toks, env, line)
                if lhs_ty and lhs_ty == lo_ty == hi_ty and (lhs_ty in ("Char", "Nat", "Int") or uint_bound(lhs_ty) is not None):
                    cond = f"({lo_e} ≤ {lhs_expr} && {lhs_expr} ≤ {hi_e})"
                else:
                    lhs_n = self._coerce_nat_arith_operand(lhs_expr, lhs_toks, env, line)
                    lo_n = self._coerce_nat_arith_operand(lo_e, lo_toks, env, line)
                    hi_n = self._coerce_nat_arith_operand(hi_e, hi_toks, env, line)
                    cond = f"({lo_n} ≤ {lhs_n} && {lhs_n} ≤ {hi_n})"
                return f"!{cond}" if neg else cond

        # `null` / `non-null` / `failure` / `failure value` / `the EOF code point`
        if rhs_txt in ("null", "failure", "failure value", "a failure value", "nothing") and not rhs_refs:
            return f"({lhs_expr}.isSome)" if neg else f"({lhs_expr}.isNone)"
        if rhs_txt == "non-null" and not rhs_refs:
            return f"({lhs_expr}.isNone)" if neg else f"({lhs_expr}.isSome)"
        if "eof code point" in rhs_txt or any((r.lt or r.val).lower() == "eof code point" for r in rhs_refs):
            return f"({lhs_expr}.isSome)" if neg else f"({lhs_expr}.isNone)"
        if len(rhs_refs) == 1 and (rhs_refs[0].lt or rhs_refs[0].val).lower() == "failure":
            return f"({lhs_expr}.isSome)" if neg else f"({lhs_expr}.isNone)"
        if len(rhs_refs) == 1 and not any(t.kind in ("var", "code", "cp", "byte") for t in rhs_toks):
            rs_opt = self.reg.resolve_tok(rhs_refs[0], line, required=False)
            if rs_opt is not None and rs_opt.manual == "none" and (lhs_ty.startswith("Option ") or not lhs_ty):
                return f"({lhs_expr}.isSome)" if neg else f"({lhs_expr}.isNone)"

        # `<lhs> is [not] a[n] <case-insensitive-pred> [match] for <rhs>`
        if rhs_refs and (
            "match for" in rhs_txt
            or (re.search(r"\bfor\b", rhs_txt) and re.search(r"\bmatch$", rhs_refs[0].val.strip(), flags=re.I))
        ):
            m_sym = self.reg.resolve_tok(rhs_refs[0], line, required=False)
            if m_sym is not None and m_sym.kind in ("predicate", "algorithm"):
                after_for = self._toks_after_re(rhs_toks, r"\b(?:match\s+)?for\b")
                targets = self._split_value_or_list(after_for)
                lhs_ref = self.reg.find_refined_type(lhs_ty)
                lhs_for_match = lhs_expr
                if lhs_ref is not None and (lhs_ref.refined_base or "String") == "String":
                    m_exps = [p for p in m_sym.params if not p.implicit and not p.instance]
                    if not m_exps or m_exps[0].type.split(".")[-1] != lhs_ref.refined_type:
                        lhs_for_match = f"{lhs_expr}.val"
                calls = [f"({self._fn_name_for(m_sym)} {lhs_for_match} {self.compile_expr(tg, env, line)})" for tg in targets]
                if neg:
                    return " && ".join(f"!{c}" for c in calls)
                return " || ".join(calls)

        # `<lhs> is [not] a[n] <set/predicate/lookup-table/sum-variant/UIntN/enum-ctor>`
        if len(rhs_refs) == 1 and not any(t.kind in ("var", "code", "cp", "byte") for t in rhs_toks):
            rsym = self.reg.resolve_tok(rhs_refs[0], line, required=False)
            if rsym is not None:
                if rsym.kind == "sum" and rsym.member_of and rsym.ctor:
                    cap = rsym.ctor[0].upper() + rsym.ctor[1:]
                    if lhs_ty.startswith("Option "):
                        call = f"(match {lhs_expr} with | some _v => {rsym.member_of}.is{cap} _v | none => false)"
                    else:
                        call = f"({rsym.member_of}.is{cap} {lhs_expr})"
                    return f"!{call}" if neg else call
                # Manual sum-type variant discriminant check (`its host is an <a>empty host</a>` / `is a <a>domain</a>`)
                manual_var = self.reg.manual_sum_variants.get(rsym.id)
                lhs_base_ty = lhs_ty[len("Option ") :].strip() if lhs_ty.startswith("Option ") else lhs_ty
                if manual_var is not None and (
                    not lhs_base_ty or lhs_base_ty.split(".")[-1] == manual_var[0].local_name.split(".")[-1]
                ):
                    _, mcspec = manual_var
                    pat_ctor = f".{mcspec.ctor} _" if mcspec.payload_type else f".{mcspec.ctor}"
                    pat = f"some ({pat_ctor})" if (lhs_ty.startswith("Option ") and mcspec.payload_type) else (f"some {pat_ctor}" if lhs_ty.startswith("Option ") else pat_ctor)
                    yes_b, no_b = ("false", "true") if neg else ("true", "false")
                    return f"(match {lhs_expr} with | {pat} => {yes_b} | _ => {no_b})"
                lhs_sum = self.reg.find_sum_type(lhs_ty)
                if lhs_sum is not None and ((rhs_refs[0].lt or rhs_refs[0].val).lower().strip() == "list" or rsym.lean_name == "List"):
                    list_c = next((c for c in (lhs_sum.ctors or []) if c.is_list), None)
                    if list_c is not None:
                        cap = list_c.ctor[0].upper() + list_c.ctor[1:]
                        call = f"({lhs_sum.local_name}.is{cap} {lhs_expr})"
                        return f"!{call}" if neg else call
                ub = uint_bound(rsym.lean_name) if rsym.kind == "type" else None
                if ub is not None:
                    return f"({lhs_expr} ≥ {ub})" if neg else f"({lhs_expr} < {ub})"
                # If `lhs` has a set-family/enum type matching `rsym.member_of` and `rsym.ctor` is set, compare constructors!
                if rsym.ctor is not None and rsym.member_of and lhs_base_ty.split(".")[-1] == rsym.member_of.split(".")[-1]:
                    rhs_ctor = f"{rsym.member_of}.{rsym.ctor}"
                    if lhs_ty.startswith("Option "):
                        rhs_ctor = f"(some {rhs_ctor})"
                    return self._emit_cmp(lhs_expr, rhs_ctor, neg=neg, is_equality=is_equality)
                if rsym.kind in ("set", "predicate", "lookup-table"):
                    fn = self._fn_name_for(rsym)
                    ctx_names = {cp.name for cp in rsym.context_params}
                    exp_ps = [p for p in rsym.params if not p.implicit and not p.instance and not is_proof_param(p) and p.name not in ctx_names]
                    proof_ps = [p for p in rsym.params if not p.implicit and not p.instance and is_proof_param(p)]
                    ctx_args = [env[cp.name] for cp in rsym.context_params if cp.name in env]
                    ctx_prefix = (" ".join(ctx_args) + " ") if ctx_args else ""
                    if lhs_ty == "Option Char":
                        call = f"(match {lhs_expr} with | some char => {fn} {ctx_prefix}char | none => false)"
                    else:
                        arg_e = self._coerce_arg_for_param(lhs_expr, lhs_toks, rsym, env, line)
                        arg_e = self._maybe_refine_arg(arg_e, lhs_ty, rsym, env)
                        proof_args = (
                            [
                                self.synthesize_call_proof_arg(pp.type, {exp_ps[0].name: arg_e}, {exp_ps[0].name: lhs_ty}, env)
                                for pp in proof_ps
                            ]
                            if proof_ps and exp_ps
                            else []
                        )
                        tail_p = (" " + " ".join(proof_args)) if proof_args else ""
                        call = f"({fn} {ctx_prefix}{arg_e}{tail_p})"
                    return f"!{call}" if neg else call
                if rsym.ctor is not None:
                    rhs_ctor = f".{rsym.ctor}"
                    if lhs_ty.startswith("Option "):
                        rhs_ctor = f"(some {rhs_ctor})"
                    return self._emit_cmp(lhs_expr, rhs_ctor, neg=neg, is_equality=is_equality)

        # `<lhs> is [not] in <set-var>`
        if rhs_txt.startswith("in") and len([t for t in rhs_toks if t.kind == "var"]) == 1:
            sv = next(t.val for t in rhs_toks if t.kind == "var")
            sv_expr = self._var_expr(sv, env)
            call = f"({sv_expr}.contains {lhs_expr})"
            return f"!{call}" if neg else call

        # Identity (`ValueIdentity`) vs Equality (`BEq`) with CharLike / SeqLike literal / Refinement / Option / UIntN auto-coercion
        if is_char_like_type(lhs_ty, env) and len(rhs_toks) == 1 and rhs_toks[0].kind == "cp":
            cp_v = int(rhs_toks[0].meta["int"])
            return self._emit_cmp(f"CharLike.toNat {lhs_expr}", f"0x{cp_v:04X}", neg=neg, is_equality=is_equality)
        rhs_expr = self.compile_expr(rhs_toks, env, line)
        rhs_ty = self._infer_toks_type(rhs_toks, env, line)
        lhs_cmp = lhs_expr
        rhs_cmp = rhs_expr
        lhs_ref = self.reg.find_refined_type(lhs_ty)
        rhs_ref = self.reg.find_refined_type(rhs_ty)
        if lhs_ref is not None and (lhs_ref.refined_base or "String") == "String" and rhs_ty == "String":
            lhs_cmp = f"{lhs_expr}.val"
        elif rhs_ref is not None and (rhs_ref.refined_base or "String") == "String" and lhs_ty == "String":
            rhs_cmp = f"{rhs_expr}.val"
        elif seq_like_elem_type(lhs_ty, self.reg) is not None and self._is_byte_literal_seq(rhs_toks):
            rhs_cmp = f"(Bikeshed2Lean.SeqLike.ofList {rhs_expr})"
        elif seq_like_elem_type(rhs_ty, self.reg) is not None and self._is_byte_literal_seq(lhs_toks):
            lhs_cmp = f"(Bikeshed2Lean.SeqLike.ofList {lhs_expr})"
        elif lhs_ty.startswith("Option ") and not rhs_ty.startswith("Option ") and rhs_expr != "none":
            inner_ty = lhs_ty[len("Option ") :].strip()
            inner_ref = self.reg.find_refined_type(inner_ty)
            inner_of_nat = uint_of_nat(inner_ty)
            if inner_of_nat is not None and rhs_ty in ("Nat", ""):
                rhs_cmp = f"(some ({inner_of_nat} {self._atom_arg(rhs_expr)}))"
            elif inner_ref is not None and (inner_ref.refined_base or "String") == "String" and rhs_ty == "String":
                rhs_cmp = f"(some ⟨{rhs_expr}, rfl⟩)"
            else:
                rhs_cmp = f"(some ({rhs_expr}))"
        elif rhs_ty.startswith("Option ") and not lhs_ty.startswith("Option ") and lhs_expr != "none":
            inner_ty = rhs_ty[len("Option ") :].strip()
            inner_ref = self.reg.find_refined_type(inner_ty)
            inner_of_nat = uint_of_nat(inner_ty)
            if inner_of_nat is not None and lhs_ty in ("Nat", ""):
                lhs_cmp = f"(some ({inner_of_nat} {self._atom_arg(lhs_expr)}))"
            elif inner_ref is not None and (inner_ref.refined_base or "String") == "String" and lhs_ty == "String":
                lhs_cmp = f"(some ⟨{lhs_expr}, rfl⟩)"
            else:
                lhs_cmp = f"(some ({lhs_expr}))"
        elif uint_of_nat(lhs_ty) is not None and rhs_ty == "Nat":
            rhs_cmp = f"({uint_of_nat(lhs_ty)} {self._atom_arg(rhs_expr)})"
        elif uint_of_nat(rhs_ty) is not None and lhs_ty == "Nat":
            lhs_cmp = f"({uint_of_nat(rhs_ty)} {self._atom_arg(lhs_expr)})"
        return self._emit_cmp(lhs_cmp, rhs_cmp, neg=neg, is_equality=is_equality)

    def compile_expr(self, toks: list[Tok], env: dict[str, str], line: int) -> str:
        toks = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
        # Strip leading articles / `instance of` / trailing `, in order` / trailing punctuation
        while toks and toks[0].kind == "text":
            cleaned = re.sub(r"^(?:the|a|an)(?:\s+|$)", "", toks[0].val, flags=re.I).strip()
            if cleaned != toks[0].val:
                if cleaned:
                    toks[0].val = cleaned
                    break
                toks.pop(0)
            else:
                break
        if toks and toks[0].kind == "text":
            cleaned_inst = re.sub(r"^instance\s+of(?:\s+|$)", "", toks[0].val, flags=re.I).strip()
            if cleaned_inst != toks[0].val:
                if cleaned_inst:
                    toks[0].val = cleaned_inst
                else:
                    toks.pop(0)
        if toks and toks[-1].kind == "text":
            toks[-1].val = re.sub(r",?\s*\bin\s+order\.?$", "", toks[-1].val, flags=re.I).rstrip(".").strip()
            if not toks[-1].val:
                toks.pop()
        if (
            len(toks) == 2
            and toks[0].kind == "text"
            and toks[0].val.strip().lower() in ("bytes", "byte", "code points", "code point", "items", "item", "pointer")
            and toks[1].kind == "var"
        ):
            toks = [toks[1]]
        if not toks:
            raise CompileError("Empty expression.", source=self.source, line=line)

        txt = " ".join(t.val.lower() for t in toks if t.kind == "text").strip()
        full_txt = " ".join(t.val.lower() for t in toks if t.kind in ("text", "ref")).strip()

        # 0a. Inline conditional: `<A>[,] if <cond>; otherwise [to] <B>`
        if "; otherwise" in txt and re.search(r"\bif\b", txt):
            cond_split = self._try_compile_inline_if(toks, env, line)
            if cond_split is not None:
                return cond_split

        # 0b. Tuple literal: `(<e1>, <e2>)`
        if (
            toks[0].kind == "text"
            and toks[0].val.startswith("(")
            and toks[-1].kind == "text"
            and toks[-1].val.endswith(")")
            and "," in txt
            and "^(" not in txt
        ):
            tup = self._try_compile_tuple(toks, env, line)
            if tup is not None:
                return tup

        # 0c. Parenthesized grouping: `(<inner>)` (without top-level comma)
        if (
            toks[0].kind == "text"
            and toks[0].val.startswith("(")
            and toks[-1].kind == "text"
            and toks[-1].val.endswith(")")
            and self._is_single_paren_group(toks)
        ):
            inner = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
            inner[0].val = inner[0].val[1:].strip()
            inner[-1].val = inner[-1].val[:-1].strip()
            inner = [t for t in inner if t.kind != "text" or t.val]
            if inner:
                return self._paren(self.compile_expr(inner, env, line))

        # 0d. String concatenation: `<e1>, followed by <e2>[, followed by <e3>...]`
        if "followed by" in txt:
            concat = self._try_compile_followed_by(toks, env, line)
            if concat is not None:
                return concat

        # 0e. `with a single leading U+XXXX removed, if any`
        if "single leading" in txt and "removed" in txt:
            cps = [t for t in toks if t.kind == "cp"]
            base_toks = self._toks_before_re(toks, r"\bwith\s+a\s+single\s+leading\b")
            if cps and base_toks:
                ch = lean_char(int(cps[0].meta["int"]))
                return f"(Bikeshed2Lean.stripLeadingChar {ch} {self.compile_expr(base_toks, env, line)})"

        # 0f. `<arg> with its leading U+XXXX and trailing U+YYYY removed` (only when not preceded by an outer call!)
        if "with its leading" in txt and "trailing" in txt and "removed" in txt:
            base_toks = self._toks_before_re(toks, r"\bwith\s+its\s+leading\b")
            if base_toks and not any(t.kind == "ref" and self._is_callable_ref(t, line) for t in base_toks):
                base_e = self.compile_expr(base_toks, env, line)
                return f"(String.ofList (({base_e}.toList.drop 1).dropLast))"

        # 0g. Postfix participial algorithm modifier: `<expr>, <algo-ref>` (e.g. `c, normalized` / `s, normalized`)
        if (
            len(toks) >= 3
            and toks[-1].kind == "ref"
            and toks[-2].kind == "text"
            and toks[-2].val.strip().endswith(",")
        ):
            msym = self.reg.resolve_tok(toks[-1], line, required=False)
            if msym is not None and msym.kind == "algorithm":
                pre_comma = toks[-2].val.strip()[:-1].strip()
                base_toks = toks[:-2] + ([Tok("text", pre_comma)] if pre_comma else [])
                if base_toks:
                    base_e = self.compile_expr(base_toks, env, line)
                    base_ty = self._infer_toks_type(base_toks, env, line)
                    if msym.elem_fn and base_ty in ("Char", "Option Char", "UInt8"):
                        fn = msym.elem_fn.split(".")[-1] if msym.spec == self.reg.current_spec else msym.elem_fn
                        arg = f"({base_e}.getD '\\x00')" if base_ty == "Option Char" else base_e
                        return f"({fn} {arg})"
                    sl_map, _ = extract_text_typeclasses(msym.params)
                    ctx_names = {cp.name for cp in msym.context_params}
                    exp_ps = [p for p in explicit_params(msym.params) if not is_proof_param(p) and p.name not in ctx_names]
                    if exp_ps and exp_ps[0].type.strip() in sl_map:
                        if self.reg.find_refined_type(base_ty) is None:
                            ref_hyp = env.get(f"_refined_hyp_{base_e}")
                            ref_ty = env.get(f"_refined_ty_{base_e}")
                            if ref_hyp and ref_ty:
                                r_sym = self.reg.find_refined_type(ref_ty)
                                if r_sym is not None and (r_sym.refined_base or "String") == "String":
                                    qual_rt = self.reg.ref_for_lean_refined(r_sym)
                                    return f"({self._fn_name_for(msym)} (⟨{base_e}, {ref_hyp}⟩ : {qual_rt}))"
                            w_sym = self.reg.find_wrapper_type(base_ty)
                            if w_sym is not None and w_sym.refined_base:
                                unwrapped = base_e if base_e.endswith(".val") else f"{base_e}.val"
                                return f"({self._fn_name_for(msym)} {unwrapped})"
                    return f"({self._fn_name_for(msym)} {base_e})"

        # 0h. Explicit sum-type constructor: `an <variant-ref> containing <expr>`
        if len(toks) >= 2 and toks[0].kind == "ref" and toks[1].kind == "text" and re.match(r"^containing\b", toks[1].val, flags=re.I):
            vsym = self.reg.resolve_tok(toks[0], line, required=False)
            if vsym is not None and vsym.kind == "sum" and vsym.member_of and vsym.ctor:
                after_c = re.sub(r"^containing(?:\s+|$)", "", toks[1].val, flags=re.I).strip()
                inner_toks = ([Tok("text", after_c)] if after_c else []) + toks[2:]
                inner_e = self.compile_expr(inner_toks, env, line)
                pay_ty = (vsym.unit_meta or {}).get("payload_type") or ""
                if pay_ty:
                    pay_ref = self.reg.find_refined_type(pay_ty)
                    if pay_ref is not None and (pay_ref.refined_base or "String") == "String" and inner_e.startswith('"'):
                        inner_e = f"⟨{inner_e}, rfl⟩"
                return f"({vsym.member_of}.{vsym.ctor} ({inner_e}))"

        # 0i. Wrapper type literal: `<wrapper-ref> "<lit>"` (e.g. `domain "localhost"`)
        if len(toks) == 2 and toks[0].kind == "ref" and toks[1].kind == "code":
            wsym = self.reg.resolve_tok(toks[0], line, required=False)
            if wsym is not None and self.reg.find_wrapper_type(self.reg.ref_for_lean(wsym)) is not None:
                wname = self.reg.ref_for_lean(wsym)
                lit = lean_str(toks[1].val)
                if wsym.refined_base and self.reg.find_refined_type(wsym.refined_base) is not None:
                    return f"({wname}.mk ⟨{lit}, rfl⟩ (by decide))"
                return f"({wname}.mk {lit} (by decide))"

        # 0j. Explicit wrapper or sum-variant cast: `<expr> as a(n) <wrapper-or-variant-ref>`
        if (
            len(toks) >= 3
            and toks[-1].kind == "ref"
            and toks[-2].kind == "text"
            and re.search(r"\bas\s+an?\s*$", toks[-2].val, flags=re.I)
            and (toks[-1].lt or toks[-1].val).lower() != "string"
        ):
            tsym = self.reg.resolve_tok(toks[-1], line, required=False)
            if tsym is not None and (
                (tsym.kind == "sum" and tsym.member_of and tsym.ctor)
                or self.reg.find_wrapper_type(self.reg.ref_for_lean(tsym)) is not None
            ):
                pre_as = re.sub(r"\bas\s+an?\s*$", "", toks[-2].val, flags=re.I).strip()
                base_toks = toks[:-2] + ([Tok("text", pre_as)] if pre_as else [])
                if base_toks:
                    base_e = self.compile_expr(base_toks, env, line)
                    if tsym.kind == "sum" and tsym.member_of and tsym.ctor:
                        return f"({tsym.member_of}.{tsym.ctor} ({base_e}))"
                    wname = self.reg.ref_for_lean(tsym)
                    hne = env.get(f"_nonempty_hyp_{base_e}")
                    if hne:
                        return f"({wname}.mk {base_e} {hne})"
                    return f"({wname}.mk {base_e} (by simp_all))"

        # 1. Simple literals & special keywords
        if full_txt in ("given value", "the given value"):
            return env.get("_given_value", "newValue")

        if not any(t.kind != "text" for t in toks):
            if txt in ("true", "false"):
                return txt
            if txt in ("null", "nothing"):
                return "none"
            if txt == "zero":
                return "0"
            if txt == "one":
                return "1"
            if txt == "two":
                return "2"
            if txt == "three":
                return "3"
            if txt == "four":
                return "4"
            if txt == "empty string":
                return "StringLike.empty" if is_string_like_type(env.get("_ret_ty", ""), env) else '""'
            if txt in ("« »", "«»", "empty list", "empty set", "empty ordered set", "empty map", "empty ordered map"):
                return "[]"
            if re.match(r"^-?(?:0x[0-9a-fA-F]+|\d+)$", txt):
                return txt
            if txt in env:
                return env[txt]

        # Consecutive byte literals: e.g. `0xEF 0xBB 0xBF` or `0x26 (&), 0x23 (#)` -> `[(0xEF : UInt8), ...]`
        if self._is_byte_literal_seq(toks):
            return "[" + ", ".join(f"({t.val} : UInt8)" for t in toks if t.kind == "byte") + "]"

        # Back-reference to current indexed element (`that code point` / `that byte` / `that code unit` / `that item`)
        if re.match(r"^that\s+(?:code\s+point|code\s+unit|byte|item)$", full_txt) and "_that_elem" in env:
            return env["_that_elem"]

        # Lookahead hex-decoded two bytes: `two bytes after <byte> in <input>, decoded, and then interpreted as a hexadecimal number`
        if "two bytes after" in full_txt and "hexadecimal" in full_txt:
            vs = [t.val for t in toks if t.kind == "var"]
            seq_e = self._var_expr(vs[-1], env) if vs else "input"
            seq_ty = self._var_type(vs[-1], env) if vs else ""
            seq_lst = f"(Bikeshed2Lean.SeqLike.toList {self._atom_arg(seq_e)})" if seq_like_elem_type(seq_ty, self.reg) is not None else seq_e
            idx_v = env.get("_idx", "_idx")
            dec_ref = next((t for t in toks if t.kind == "ref"), None)
            if dec_ref is not None:
                dsym = self.reg.resolve_tok(dec_ref, line, required=False)
                if dsym is not None and dsym.kind == "algorithm":
                    pair_list = f"[{seq_lst}[{idx_v} + 1]!, {seq_lst}[{idx_v} + 2]!]"
                    d_exps = explicit_params(dsym.params)
                    if d_exps and seq_like_elem_type(d_exps[0].type, self.reg) is not None:
                        pair_arg = f"(Bikeshed2Lean.SeqLike.ofList {pair_list})"
                    else:
                        pair_arg = pair_list
                    return f"(Bikeshed2Lean.parseRadixNat 16 ({self._fn_name_for(dsym)} {pair_arg}).toList)"
            return f"(Bikeshed2Lean.hexByteVal ({seq_lst}[{idx_v} + 1]!) * 16 + Bikeshed2Lean.hexByteVal ({seq_lst}[{idx_v} + 2]!))"

        # Radix integer parsing: `mathematical integer value that is represented by <var> in radix-<R/10> ...`
        if "mathematical integer value" in full_txt and "radix-" in full_txt:
            vs = [t.val for t in toks if t.kind == "var"]
            if vs:
                in_e = self._var_expr(vs[0], env)
                m_rd = re.search(r"radix-(\d+)", full_txt)
                if m_rd:
                    r_e = m_rd.group(1)
                elif len(vs) >= 2:
                    r_e = self._var_expr(vs[1], env)
                else:
                    r_e = "10"
                return f"(Bikeshed2Lean.parseRadixNat {r_e} {in_e}.toList)"

        # Single-char digit parse: `<a>c</a> interpreted as [a] decimal/hexadecimal number`
        # Guard against outer arithmetic (`value * 0x10 + c interpreted as ...`): let `_try_compile_arith` split `+` first!
        if "interpreted as" in full_txt and ("decimal" in full_txt or "hexadecimal" in full_txt):
            base_toks = self._toks_before_re(toks, r"\binterpreted\s+as\b")
            base_plain = " ".join(t.val for t in base_toks if t.kind == "text")
            if base_toks and not re.search(r"[+\u2212\u00d7*/]", base_plain):
                base_e = self.compile_expr(base_toks, env, line)
                base_ty = self._infer_toks_type(base_toks, env, line)
                ch_e = f"({base_e}.getD '\\x00')" if base_ty == "Option Char" else base_e
                fn = "Bikeshed2Lean.hexDigitVal" if "hexadecimal" in full_txt else "Bikeshed2Lean.decDigitVal"
                return f"({fn} {ch_e})"

        # Shortest base-10 string or byte sequence:
        # `shortest sequence of [digits | 0x30 to 0x39, inclusive,] representing <expr> in base ten`
        if "shortest sequence" in full_txt and "base ten" in full_txt:
            before_rep = self._toks_before_re(toks, r"\brepresenting\b")
            after_rep = self._toks_after_re(toks, r"\brepresenting\b")
            val_toks = self._toks_before_re(after_rep, r"\bin\s+base\s+ten\b") if after_rep else []
            num_e: str | None = None
            if val_toks:
                ve = self.compile_expr(val_toks, env, line)
                vty = self._infer_toks_type(val_toks, env, line)
                if vty == "Option Nat":
                    num_e = f"({ve}.getD 0)"
                elif vty == "Option Char":
                    num_e = f"({ve}.getD '\\x00').toNat"
                elif vty == "Char" or is_char_like_type(vty, env):
                    num_e = char_to_nat_expr(ve, vty, env)
                elif uint_bound(vty) is not None:
                    num_e = f"({ve}.toNat)"
                else:
                    num_e = ve
            else:
                vs = [t.val for t in toks if t.kind == "var"]
                if vs:
                    ve = self._var_expr(vs[0], env)
                    vty = self._var_type(vs[0], env)
                    if vty == "Option Nat":
                        num_e = f"({ve}.getD 0)"
                    elif vty == "Option Char":
                        num_e = f"({ve}.getD '\\x00').toNat"
                    elif vty == "Char" or is_char_like_type(vty, env):
                        num_e = char_to_nat_expr(ve, vty, env)
                    elif uint_bound(vty) is not None:
                        num_e = f"({ve}.toNat)"
                    else:
                        num_e = ve
            if num_e is not None:
                if any(t.kind == "byte" for t in before_rep):
                    return f"((Bikeshed2Lean.natToDecList {num_e}).map (fun char => UInt8.ofNat char.toNat))"
                return f"(String.ofList (Bikeshed2Lean.natToDecList {num_e}))"

        # Queue / nominal SeqLike / string conversions
        if "converted to" in full_txt:
            base_toks = self._toks_before_re(toks, r"\bconverted\s+to\b")
            after_toks = self._toks_after_re(toks, r"\bconverted\s+to\b")
            after_full = " ".join(t.val.lower() for t in after_toks if t.kind in ("text", "ref"))
            if base_toks:
                base_e = self.compile_expr(base_toks, env, line)
                base_ty = self._infer_toks_type(base_toks, env, line)
                dst_conv_ty = self._resolve_converted_target_type(after_toks, line)
                if dst_conv_ty and seq_like_elem_type(dst_conv_ty, self.reg) is not None:
                    if base_ty == dst_conv_ty:
                        return base_e
                    return f"((Bikeshed2Lean.SeqLike.ofList ({base_e})) : {dst_conv_ty})"
                if "queue" in after_full or "stream" in after_full:
                    if base_ty == "String":
                        return f"({base_e}.toList)"
                    if seq_like_elem_type(base_ty, self.reg) is not None:
                        return f"(Bikeshed2Lean.SeqLike.toList {self._atom_arg(base_e)})"
                    return base_e
                if "byte sequence" in after_full:
                    return base_e
        if re.search(r"\bas\s+a\s+string\b", full_txt) and not any(t.kind == "ref" and self._is_callable_ref(t, line) for t in toks):
            base_toks = self._toks_before_re(toks, r"\bas\s+a\b")
            if base_toks:
                base_e = self.compile_expr(base_toks, env, line)
                return f"(String.singleton {base_e})"

        # `a [code point] whose [value] is <expr>` / `a byte whose value is <expr>` / `a byte sequence whose first byte is <expr>`
        if re.match(r"^code\s+point\s+whose\s+value\s+is\b", full_txt):
            rhs_toks = self._toks_after_re(toks, r"\bis\b")
            if rhs_toks:
                rhs_e = self.compile_expr(rhs_toks, env, line)
                rhs_ty = self._infer_toks_type(rhs_toks, env, line)
                if rhs_ty == "Char":
                    return rhs_e
                return f"(Char.ofNat {self._coerce_nat_arith_operand(rhs_e, rhs_toks, env, line)})"
        if re.match(r"^byte\s+whose\s+value\s+is\b", full_txt):
            rhs_toks = self._toks_after_re(toks, r"\bis\b")
            if rhs_toks:
                rhs_e = self.compile_expr(rhs_toks, env, line)
                rhs_ty = self._infer_toks_type(rhs_toks, env, line)
                if rhs_ty == "UInt8":
                    return rhs_e
                return f"(UInt8.ofNat {self._coerce_nat_arith_operand(rhs_e, rhs_toks, env, line)})"
        if re.match(r"^byte\s+sequence\s+whose\s+first\s+byte\s+is\b", full_txt):
            rhs_toks = self._toks_after_re(toks, r"\bis\b")
            if rhs_toks:
                rhs_e = self.compile_expr(rhs_toks, env, line)
                rhs_ty = self._infer_toks_type(rhs_toks, env, line)
                if rhs_ty == "UInt8":
                    return f"[{rhs_e}]"
                return f"[UInt8.ofNat {self._coerce_nat_arith_operand(rhs_e, rhs_toks, env, line)}]"

        # Separated string join (`whose contents are <list>'s items, in order, separated from each other by <sep>`)
        if "whose contents are" in txt and "separated" in txt and "by" in txt:
            vs = [t.val for t in toks if t.kind == "var"]
            if len(vs) >= 2:
                list_e = self._var_expr(vs[0], env)
                sep_e = self._var_expr(vs[-1], env)
                sep_ty = self._var_type(vs[-1], env)
                sep_inner = sep_ty[len("Option ") :].strip() if sep_ty.startswith("Option ") else sep_ty
                if is_string_like_type(env.get("_ret_ty", ""), env) or is_string_like_type(sep_inner, env):
                    sep_val = f"({sep_e}.getD StringLike.empty)" if sep_ty.startswith("Option ") else sep_e
                    return f"(StringLike.intercalate {sep_val} {list_e})"
                sep_val = f"({sep_e}.getD \"\")" if sep_ty.startswith("Option ") else sep_e
                return f"(String.intercalate {sep_val} {list_e})"

        # Keyed pair-list lookup (`value of the entry in <map> whose key equals <key>`)
        if "whose" in full_txt and ("entry" in full_txt or "key" in full_txt):
            vs = [t.val for t in toks if t.kind == "var"]
            if len(vs) >= 2:
                map_e = self._var_expr(vs[0], env)
                key_e = self._var_expr(vs[-1], env)
                return f"(({map_e}.find? (fun entry => entry.1 == {key_e})).map Prod.snd)"

        # `a new <fixed-list-type> whose <prop> are all <val>` (e.g. `List.replicate 8 (0 : UInt16)`)
        if txt.startswith("new") and "whose" in full_txt and "are all" in full_txt:
            for t in toks:
                if t.kind == "ref":
                    rsym = self.reg.resolve_tok(t, line, required=False)
                    if rsym is not None and rsym.kind == "type" and rsym.fixed_len is not None:
                        val_toks = self._toks_after_re(toks, r"\bare\s+all\b")
                        val_e = self.compile_expr(val_toks, env, line) if val_toks else "0"
                        if rsym.lean_name.startswith("List "):
                            elem_ty = rsym.lean_name[5:].strip()
                            return f"(List.replicate {rsym.fixed_len} ({val_e} : {elem_ty}))"
                        return f"(List.replicate {rsym.fixed_len} {val_e})"

        # `an empty <list/set/map/string/queue/nominal-seq-ref>`
        if ("empty" in txt or "initially empty" in txt) and not any(t.kind in ("var", "code", "cp", "byte") for t in toks):
            ret_is_sl = is_string_like_type(env.get("_ret_ty", ""), env)
            head_toks = self._toks_before_re(toks, r"\bof\b") if re.search(r"\bof\b", txt) else toks
            head_txt = " ".join(t.val.lower() for t in head_toks if t.kind == "text")
            if re.search(r"\b(?:list|set|map|stack|queue)\b", head_txt):
                return "[]"
            for t in head_toks:
                if t.kind != "ref":
                    continue
                rsym = self.reg.resolve_tok(t, line, required=False)
                if rsym is not None and rsym.kind == "type":
                    if rsym.lean_name == "String":
                        return "StringLike.empty" if ret_is_sl else '""'
                    if rsym.lean_name in ("List", "Array", "ByteArray") or rsym.lean_name.startswith("List ") or rsym.type.startswith("List "):
                        return "[]"
                    rty = self.reg.ref_for_lean(rsym)
                    if seq_like_elem_type(rty, self.reg) is not None:
                        return f"(Bikeshed2Lean.SeqLike.empty : {rty})"
                tname = (t.lt or t.val).lower()
                if tname in ("list", "ordered set", "set", "ordered map", "map", "stack", "queue", "i/o queue", "byte sequence"):
                    return "[]"
                if tname == "string":
                    return "StringLike.empty" if ret_is_sl else '""'
            if re.search(r"\b(?:list|set|map|stack|queue|byte\s+sequence)\b", txt):
                return "[]"
            if re.search(r"\bstring\b", txt):
                return "StringLike.empty" if ret_is_sl else '""'
        if txt.startswith("new") and any(t.kind == "ref" for t in toks):
            for t in toks:
                if t.kind == "ref":
                    rsym = self.reg.resolve_tok(t, line, required=False)
                    if rsym is not None and rsym.kind == "struct":
                        return f"({{}} : {self.reg.ref_for_lean(rsym)})"
                    if rsym is not None and rsym.kind == "type" and (rsym.lean_name in ("List", "Array") or rsym.lean_name.startswith("List ") or rsym.type.startswith("List ")):
                        return "[]"
                    tname = (t.lt or t.val).lower()
                    if tname in ("list", "ordered set", "set", "ordered map", "map", "stack", "queue"):
                        return "[]"

        # `a position variable for <seq>` / `a pointer for <seq>`
        if "position variable" in full_txt or "pointer for" in full_txt:
            return "0"

        # `its first [two] code points` / `first|second|third code point` (implicit or explicit `its`)
        m_f2 = re.match(r"^(?:its\s+)?first\s+two\s+code\s+points$", full_txt)
        if m_f2:
            seq = self._default_seq_var(env)
            if seq is not None:
                return f"(String.ofList ({seq}.toList.take 2))"
        m_ord_cp = re.match(r"^(?:its\s+)?(first|second|third|fourth|fifth)\s+code\s+point$", full_txt)
        if m_ord_cp:
            seq = self._default_seq_var(env)
            if seq is not None:
                return f"({seq}.toList[{_ORDINAL_IDX[m_ord_cp.group(1)]}]?)"
        if "_ord_seq" in env and full_txt in _ORDINAL_IDX:
            seq = env["_ord_seq"]
            return f"({seq}.toList[{_ORDINAL_IDX[full_txt]}]?)"

        # `smallest index such that the nth <elem> of <a> is different from the nth <elem> of <b>`
        if "smallest index" in txt and "different from" in txt:
            vs = [t.val for t in toks if t.kind == "var"]
            if len(vs) >= 3:
                seq_vars = [v for v in vs if v != vs[0]]
                if len(seq_vars) >= 2:
                    a_e = self._var_expr(seq_vars[0], env)
                    b_e = self._var_expr(seq_vars[1], env)
                    a_ty = self._var_type(seq_vars[0], env)
                    if a_ty == "String" and "code unit" in full_txt:
                        return f"(Bikeshed2Lean.firstDiffIndex (Bikeshed2Lean.utf16CodeUnits {a_e}) (Bikeshed2Lean.utf16CodeUnits {b_e}))"
                    if a_ty == "String":
                        return f"(Bikeshed2Lean.firstDiffIndex {a_e}.toList {b_e}.toList)"
                    if is_string_like_type(a_ty, env) and "code unit" not in full_txt:
                        return f"(Bikeshed2Lean.firstDiffIndex (StringLike.toChars {a_e}) (StringLike.toChars {b_e}))"
                    if seq_like_elem_type(a_ty, self.reg) is not None:
                        return f"(Bikeshed2Lean.firstDiffIndex (Bikeshed2Lean.SeqLike.toList {self._atom_arg(a_e)}) (Bikeshed2Lean.SeqLike.toList {self._atom_arg(b_e)}))"
                    return f"(Bikeshed2Lean.firstDiffIndex {a_e} {b_e})"

        # Single atomic token
        if len(toks) == 1:
            t = toks[0]
            if t.kind == "var":
                return self._var_expr(t.val, env)
            if t.kind == "code":
                return lean_str(t.val)
            if t.kind == "cp":
                return lean_char(int(t.meta["int"]))
            if t.kind == "byte":
                return f"0x{int(t.meta['int']):02X}"
            if t.kind == "ref":
                rsym = self.reg.resolve_tok(t, line, required=True)
                assert rsym is not None
                if rsym.manual == "Bikeshed2Lean.remaining":
                    return env.get("_rem", "_rem")
                if rsym.manual == "c":
                    return env.get("_c", "c")
                if (
                    rsym.field_name
                    and env.get("_state_struct_var")
                    and rsym.member_of
                    and rsym.member_of.split(".")[-1] == env.get("_state_struct_type", "").split(".")[-1]
                ):
                    st_e = self._var_expr(env["_state_struct_var"], env)
                    return f"{st_e}.{rsym.field_name}"
                if rsym.ctor is not None and rsym.kind != "type":
                    return f"{rsym.member_of}.{rsym.ctor}" if rsym.member_of else f".{rsym.ctor}"
                return self._fn_name_for(rsym)

        # Conditional expression: `<v> if given, or <fallback> otherwise`
        if "if given" in txt and "otherwise" in txt:
            vs = [t.val for t in toks if t.kind == "var"]
            or_toks = self._toks_after_re(toks, r"\bor\b")
            if or_toks and or_toks[-1].kind == "text":
                or_toks[-1] = Tok("text", re.sub(r"\botherwise\s*$", "", or_toks[-1].val, flags=re.I).strip())
                if not or_toks[-1].val:
                    or_toks.pop()
            if vs and or_toks:
                return f"({self._var_expr(vs[0], env)}.getD {self.compile_expr(or_toks, env, line)})"

        # Indexed access: `the <var>i</var>th <elem> of <var>seq</var>`
        if any(t.kind == "text" and t.val.lower().startswith("th") for t in toks) and "of" in txt:
            vs = [t.val for t in toks if t.kind == "var"]
            if len(vs) >= 2:
                idx_e = self._var_expr(vs[0], env)
                seq_e = self._var_expr(vs[1], env)
                idx_ty = self._var_type(vs[0], env)
                seq_ty = self._var_type(vs[1], env)
                nat_idx = f"{idx_e}.toNat" if idx_ty == "Int" else idx_e
                if seq_ty == "String" and "code unit" in full_txt:
                    return f"((Bikeshed2Lean.utf16CodeUnits {seq_e})[{nat_idx}]!)"
                if seq_ty == "String":
                    return f"({seq_e}.toList[{nat_idx}]!)"
                if is_string_like_type(seq_ty, env) and "code unit" not in full_txt:
                    return f"((StringLike.toChars {seq_e})[{nat_idx}]!)"
                if seq_like_elem_type(seq_ty, self.reg) is not None:
                    return f"((Bikeshed2Lean.SeqLike.toList {self._atom_arg(seq_e)})[{nat_idx}]!)"
                return f"({seq_e}[{nat_idx}]!)"

        # `<seq>[<expr>]` (only when the entire expression is `<var>[...]`, not `<var>[...] × 0x100 + ...`!)
        if len(toks) >= 2 and toks[0].kind == "var" and toks[1].kind == "text" and toks[1].val.startswith("["):
            bracket_expr = self._try_compile_bracket_index(toks, env, line)
            if bracket_expr is not None:
                return bracket_expr

        # `the code point at <pos> within <input>`
        if "at" in txt and "within" in txt and len([t for t in toks if t.kind == "var"]) == 2:
            vs = [t.val for t in toks if t.kind == "var"]
            pos_e = self._var_expr(vs[0], env)
            seq_e = self._var_expr(vs[1], env)
            seq_ty = self._var_type(vs[1], env)
            return f"({to_chars_expr(seq_e, seq_ty, env)}[{pos_e}]!)"

        # `first/last item in/of <var>`
        if ("last item" in full_txt or "first item" in full_txt) and any(t.kind == "var" for t in toks):
            v = [t.val for t in toks if t.kind == "var"][-1]
            ve = self._var_expr(v, env)
            vty = self._var_type(v, env)
            if seq_like_elem_type(vty, self.reg) is not None:
                ve = f"(Bikeshed2Lean.SeqLike.toList {self._atom_arg(ve)})"
            return f"({ve}.getLast!)" if "last item" in full_txt else f"({ve}.head!)"

        # Range expression: `the range [from] <lo> to <hi>, inclusive/exclusive`
        if "range" in full_txt and "to" in txt:
            after_rng = self._toks_after_re(toks, r"\b(?:range\s+from|range)\b")
            if after_rng:
                if after_rng[0].kind == "text":
                    cleaned_from = re.sub(r"^from(?:\s+|$)", "", after_rng[0].val, flags=re.I).strip()
                    if cleaned_from:
                        after_rng = [Tok("text", cleaned_from)] + after_rng[1:]
                    else:
                        after_rng = after_rng[1:]
                lo_toks = self._toks_before_re(after_rng, r"\bto\b")
                hi_toks = self._toks_after_re(after_rng, r"\bto\b")
                if hi_toks and hi_toks[-1].kind == "text":
                    hi_toks[-1] = Tok("text", re.sub(r",?\s*(?:inclusive|exclusive)\s*$", "", hi_toks[-1].val, flags=re.I).strip())
                    if not hi_toks[-1].val:
                        hi_toks.pop()
                if lo_toks and hi_toks:
                    lo_e = self.compile_expr(lo_toks, env, line)
                    hi_e = self.compile_expr(hi_toks, env, line)
                    rng_sym = next(
                        (
                            self.reg.resolve_tok(t, line, required=False)
                            for t in toks
                            if t.kind == "ref" and "range" in t.val.lower()
                        ),
                        None,
                    )
                    if rng_sym is not None and rng_sym.kind in ("algorithm", "predicate", "alias"):
                        return f"({self._fn_name_for(rng_sym)} {lo_e} {hi_e})"
                    if "inclusive" in txt:
                        return f"(List.range' {lo_e} ({hi_e} + 1 - {lo_e}))"
                    return f"(List.range' {lo_e} ({hi_e} - {lo_e}))"

        # Function / algorithm call (checked BEFORE binary arithmetic so prepositional args stay scoped to the call)
        call_res = self._try_compile_call(toks, env, line)
        if call_res is not None:
            return call_res

        # Binary arithmetic: `+`, `-`, `−`, `*`, `×`, `/`, `^(` (exponentiation)
        arith = self._try_compile_arith(toks, env, line)
        if arith is not None:
            return arith

        # WebIDL `<a>this</a>'s <slot-ref>['s <field>...]` AND `<const/variant-ref>'s <member-ref>[...]`
        if (
            len(toks) >= 3
            and toks[0].kind == "ref"
            and toks[1].kind == "text"
            and toks[1].val.lstrip().startswith("'s")
            and toks[2].kind == "ref"
        ):
            base_sym = self.reg.resolve_tok(toks[0], line, required=False)
            slot_sym = self.reg.resolve_tok(toks[2], line, required=False)
            if base_sym is not None and base_sym.manual == "this" and slot_sym is not None and slot_sym.manual:
                slot_var = slot_sym.manual
                tail = toks[3:]
                if not tail:
                    return self._var_expr(slot_var, env)
                return self._compile_possessive([Tok("var", slot_var)] + tail, env, line)
            if (
                base_sym is not None
                and base_sym.ctor is not None
                and env.get("_last_matched_variant") == base_sym.ctor
                and env.get("_last_matched_var")
            ):
                return self._compile_possessive([Tok("var", env["_last_matched_var"])] + toks[1:], env, line)
            if base_sym is not None and base_sym.manual != "this":
                owner_e = self.compile_expr([toks[0]], env, line)
                owner_ty = self._infer_toks_type([toks[0]], env, line)
                return self._compile_possessive_from(owner_e, owner_ty, toks[1:], env, line)

        # Possessive field/property access: `<var>'s <ref>...`, `its <ref>...`, or plain-text `<param>'s <ref>...`
        if len(toks) >= 2 and toks[0].kind == "var" and toks[1].kind == "text" and toks[1].val.lstrip().startswith("'s"):
            return self._compile_possessive(toks, env, line)
        if toks and toks[0].kind == "text" and re.match(r"^its(?:\s|$)", toks[0].val, flags=re.I) and "x" in env:
            rest_its = re.sub(r"^its(?:\s+|$)", "", toks[0].val, flags=re.I).strip()
            synth = [Tok("var", "x"), Tok("text", ("'s " + rest_its).strip())] + toks[1:]
            return self._compile_possessive(synth, env, line)
        if toks and toks[0].kind == "text":
            m_tp = re.match(r"^(?:the\s+)?([A-Za-z_][A-Za-z0-9_]*)'s(?:\s+(.*))?$", toks[0].val.strip())
            if m_tp:
                cand_v = m_tp.group(1)
                if cand_v in env or cand_v.lower() in env:
                    v_key = cand_v if cand_v in env else cand_v.lower()
                    tail_s = (m_tp.group(2) or "").strip()
                    synth = [Tok("var", v_key), Tok("text", ("'s " + tail_s).strip())] + toks[1:]
                    return self._compile_possessive(synth, env, line)

        # Trailing enum / constant / state-field reference (e.g. `the <a>alpha state</a>`)
        refs = [t for t in toks if t.kind == "ref"]
        if len(refs) == 1 and not any(t.kind in ("var", "code", "cp", "byte") for t in toks):
            rsym = self.reg.resolve_tok(refs[0], line, required=True)
            assert rsym is not None
            if rsym.manual == "Bikeshed2Lean.remaining":
                return env.get("_rem", "_rem")
            if rsym.manual == "c":
                return env.get("_c", "c")
            if (
                rsym.field_name
                and env.get("_state_struct_var")
                and rsym.member_of
                and rsym.member_of.split(".")[-1] == env.get("_state_struct_type", "").split(".")[-1]
            ):
                st_e = self._var_expr(env["_state_struct_var"], env)
                return f"{st_e}.{rsym.field_name}"
            if rsym.ctor is not None and rsym.kind != "type":
                return f"{rsym.member_of}.{rsym.ctor}" if rsym.member_of else f".{rsym.ctor}"
            return self._fn_name_for(rsym)

        raise CompileError(f"Unrecognized expression: {tok_str(toks)}", source=self.source, line=line)

    def _is_callable_ref(self, tok: Tok, line: int) -> bool:
        rs = self.reg.resolve_tok(tok, line, required=False)
        return rs is not None and rs.kind in ("algorithm", "predicate", "lookup-table", "alias", "state-machine")

    def _try_compile_inline_if(self, toks: list[Tok], env: dict[str, str], line: int) -> str | None:
        # Split on `; otherwise` first
        ow_idx = None
        ow_m = None
        for idx, t in enumerate(toks):
            if t.kind == "text":
                m = re.search(r";\s*otherwise,?(?:\s+to\b)?(?:\s+|$)", t.val, flags=re.I)
                if m:
                    ow_idx, ow_m = idx, m
                    break
        if ow_idx is None or ow_m is None:
            return None
        pre_ow = toks[:ow_idx] + ([Tok("text", toks[ow_idx].val[: ow_m.start()].strip())] if toks[ow_idx].val[: ow_m.start()].strip() else [])
        else_tail = toks[ow_idx].val[ow_m.end() :].strip()
        else_toks = ([Tok("text", else_tail)] if else_tail else []) + toks[ow_idx + 1 :]
        if not pre_ow or not else_toks:
            return None
        # Find `if` inside `pre_ow`
        for idx, t in enumerate(pre_ow):
            if t.kind == "text":
                m_if = re.search(r"(?:,\s*|\s+|^)\bif(?:\s+|$)", t.val, flags=re.I)
                if m_if:
                    then_tail = t.val[: m_if.start()].strip().rstrip(",").strip()
                    cond_head = t.val[m_if.end() :].strip()
                    then_toks = pre_ow[:idx] + ([Tok("text", then_tail)] if then_tail else [])
                    cond_toks = ([Tok("text", cond_head)] if cond_head else []) + pre_ow[idx + 1 :]
                    if then_toks and cond_toks:
                        cond_e = self.compile_cond_toks(cond_toks, env, line)
                        then_e = self.compile_expr(then_toks, env, line)
                        else_e = self.compile_expr(else_toks, env, line)
                        return f"(if {cond_e} then {then_e} else {else_e})"
        return None

    def _try_compile_tuple(self, toks: list[Tok], env: dict[str, str], line: int) -> str | None:
        inner = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
        inner[0].val = inner[0].val[1:].strip()
        inner[-1].val = inner[-1].val[:-1].strip()
        inner = [t for t in inner if t.kind != "text" or t.val]
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        depth = 0
        for t in inner:
            if t.kind != "text":
                cur.append(t)
                continue
            buf: list[str] = []
            for ch in t.val:
                if ch == "(":
                    depth += 1
                    buf.append(ch)
                elif ch == ")":
                    depth = max(0, depth - 1)
                    buf.append(ch)
                elif ch == "," and depth == 0:
                    s = "".join(buf).strip()
                    if s:
                        cur.append(Tok("text", s))
                    if cur:
                        parts.append(cur)
                        cur = []
                    buf = []
                else:
                    buf.append(ch)
            s = "".join(buf).strip()
            if s:
                cur.append(Tok("text", s))
        if cur:
            parts.append(cur)
        if len(parts) >= 2:
            return "(" + ", ".join(self.compile_expr(p, env, line) for p in parts) + ")"
        return None

    @staticmethod
    def _is_single_paren_group(toks: list[Tok]) -> bool:
        depth = 0
        opened = False
        for idx, t in enumerate(toks):
            if t.kind != "text":
                continue
            for ci, ch in enumerate(t.val):
                if ch == "(":
                    depth += 1
                    opened = True
                elif ch == ")":
                    depth -= 1
                    if depth == 0 and (idx < len(toks) - 1 or ci < len(t.val) - 1):
                        return False
        return opened and depth == 0

    @staticmethod
    def _is_byte_literal_seq(toks: list[Tok]) -> bool:
        """True if `toks` consists of 2+ `byte` tokens separated only by whitespace/commas."""
        n_bytes = 0
        for t in toks:
            if t.kind == "byte":
                n_bytes += 1
            elif t.kind == "text" and re.match(r"^[\s,]*$", t.val):
                continue
            else:
                return False
        return n_bytes >= 2

    def _try_compile_followed_by(self, toks: list[Tok], env: dict[str, str], line: int) -> str | None:
        segs: list[list[Tok]] = []
        cur: list[Tok] = []
        pat = re.compile(r",?\s*\bfollowed\s+by\b\s*", re.I)
        for t in toks:
            if t.kind != "text":
                cur.append(t)
                continue
            pos = 0
            for m in pat.finditer(t.val):
                pre = t.val[pos : m.start()].strip().rstrip(",").strip()
                if pre:
                    cur.append(Tok("text", pre))
                if cur:
                    segs.append(cur)
                    cur = []
                pos = m.end()
            rem = t.val[pos:].strip()
            if rem:
                cur.append(Tok("text", rem))
        if cur:
            segs.append(cur)
        if len(segs) < 2:
            return None
        seg_infos = [(seg, self._infer_toks_type(seg, env, line)) for seg in segs]
        is_byte_concat = any(
            ty in ("UInt8", "List UInt8") or (len(seg) == 1 and seg[0].kind == "byte")
            for seg, ty in seg_infos
        )
        parts: list[str] = []
        for seg, ty in seg_infos:
            if is_byte_concat:
                if len(seg) == 1 and seg[0].kind == "byte":
                    parts.append(f"[({seg[0].val} : UInt8)]")
                else:
                    e = self.compile_expr(seg, env, line)
                    parts.append(f"[{e}]" if ty == "UInt8" else e)
            else:
                if len(seg) == 1 and seg[0].kind == "cp":
                    parts.append(lean_str(chr(int(seg[0].meta["int"]))))
                else:
                    e = self.compile_expr(seg, env, line)
                    if ty == "Char":
                        parts.append(f"(String.singleton {e})")
                    else:
                        parts.append(e)
        return "(" + " ++ ".join(parts) + ")"

    def _try_compile_bracket_index(self, toks: list[Tok], env: dict[str, str], line: int) -> str | None:
        """Compile `<var>[<idx_expr>]` ONLY if the closing `]` is at the very end of `toks`."""
        # Verify closing `]` is at the end of `toks` (no trailing `+`, `×`, etc.)
        if toks[-1].kind != "text" or not toks[-1].val.rstrip().endswith("]"):
            return None
        seq_e = self._var_expr(toks[0].val, env)
        seq_ty = self._var_type(toks[0].val, env)
        # Single token `[0]`
        if len(toks) == 2:
            m_idx = re.match(r"^\[(\d+)\]$", toks[1].val.strip())
            if m_idx:
                idx_s = m_idx.group(1)
                if "×" in seq_ty:
                    # Lean 1-based product projections (`.1`, `.2`, ...) for 0-based spec tuple indexing
                    return f"({seq_e}.{int(idx_s) + 1})"
                return f"({seq_e}.toList[{idx_s}]!)" if seq_ty == "String" else f"({seq_e}[{idx_s}]!)"
            return None
        # Check no `]` appears before the last token (otherwise it's `a[i] + b[j]`!)
        for mid in toks[1:-1]:
            if mid.kind == "text" and "]" in mid.val:
                return None
        # Strip opening `[` from toks[1] and closing `]` from toks[-1]
        inner = [Tok(t.kind, t.val, dict(t.meta)) for t in toks[1:]]
        inner[0].val = inner[0].val.lstrip()[1:].strip()
        inner[-1].val = inner[-1].val.rstrip()[:-1].strip()
        inner = [t for t in inner if t.kind != "text" or t.val]
        if not inner:
            return None
        idx_e = self.compile_expr(inner, env, line)
        idx_ty = self._infer_toks_type(inner, env, line)
        if idx_ty == "Option Nat":
            idx_e = f"({idx_e}.getD 0)"
        elif idx_ty == "Int":
            idx_e = f"({idx_e}.toNat)"
        if seq_ty == "String":
            return f"({seq_e}.toList[{idx_e}]!)"
        if seq_like_elem_type(seq_ty, self.reg) is not None:
            return f"((Bikeshed2Lean.SeqLike.toList {self._atom_arg(seq_e)})[{idx_e}]!)"
        return f"({seq_e}[{idx_e}]!)"

    def _coerce_nat_arith_operand(self, expr: str, toks: list[Tok], env: dict[str, str], line: int) -> str:
        ty = self._infer_toks_type(toks, env, line)
        if ty == "Option Nat":
            return f"({expr}.getD 0)"
        if ty == "Option Char":
            return f"(({expr}.getD '\\x00').toNat)"
        if ty == "Option UInt8":
            return f"(({expr}.getD 0).toNat)"
        if ty == "Char" or is_char_like_type(ty, env):
            return char_to_nat_expr(expr, ty, env)
        if uint_bound(ty) is not None:
            if len(toks) == 1 and toks[0].kind == "byte":
                # Hex numeral like `0x10` in `value × 0x10` or `0x10^(length - 1)` is polymorphic `OfNat`!
                return f"({expr} : Nat)"
            return f"({expr}.toNat)"
        return expr

    def _try_compile_arith(self, toks: list[Tok], env: dict[str, str], line: int) -> str | None:
        # Respect parentheses / brackets depth so operators inside `(...)` or `[...]` aren't split at top level!
        # Operator precedence levels (lowest to highest, left-associative within each level via rightmost split):
        #   `|`, `&`, `<<`/`>>`, `+`/`-`, `*`/`/`/`%`, `^`.
        levels: tuple[tuple[tuple[str, str], ...], ...] = (
            ((r"\s*(?<!\|)\|(?!\|)\s*", "|||"),),
            ((r"\s*(?<!&)&(?!&)\s*", "&&&"),),
            ((r"\s*<<\s*", "<<<"), (r"\s*>>\s*", ">>>")),
            ((r"(?:\s*\+\s*|\bplus\b)", "+"), (r"(?:\s*[\u2212\-]\s*|\bminus\b)", "-")),
            ((r"\s*[×\*]\s*", "*"), (r"\s*/\s*", "/"), (r"\s*%\s*", "%")),
            ((r"\^", "^"),),
        )
        for level in levels:
            best_match: tuple[int, int, int, str] | None = None
            depth = 0
            for idx, t in enumerate(toks):
                if t.kind != "text":
                    continue
                txt = t.val
                pos = 0
                cur_depth = depth
                while pos < len(txt):
                    ch = txt[pos]
                    if ch in "([":
                        cur_depth += 1
                        pos += 1
                        continue
                    if ch in ")]":
                        cur_depth = max(0, cur_depth - 1)
                        pos += 1
                        continue
                    if cur_depth == 0:
                        matched_here = False
                        for op_pat, lean_op in level:
                            m = re.match(op_pat, txt[pos:])
                            if not m:
                                continue
                            m_start = pos
                            m_end = pos + m.end()
                            # Avoid splitting hyphenated words like `code-point` or negative literal `-1`
                            if lean_op == "-" and m_start > 0 and m_end < len(txt) and txt[m_start - 1].isalpha() and txt[m_end].isalpha():
                                continue
                            pre = txt[:m_start].strip()
                            post = txt[m_end:].strip()
                            lhs_t = toks[:idx] + ([Tok("text", pre)] if pre else [])
                            rhs_t = ([Tok("text", post)] if post else []) + toks[idx + 1 :]
                            if lhs_t and rhs_t:
                                best_match = (idx, m_start, m_end, lean_op)
                                pos = m_end
                                matched_here = True
                                break
                        if matched_here:
                            continue
                    pos += 1
                depth = cur_depth
            if best_match is not None:
                idx, m_start, m_end, lean_op = best_match
                txt = toks[idx].val
                pre = txt[:m_start].strip()
                post = txt[m_end:].strip()
                lhs_t = toks[:idx] + ([Tok("text", pre)] if pre else [])
                rhs_t = ([Tok("text", post)] if post else []) + toks[idx + 1 :]
                lhs = self.compile_expr(lhs_t, env, line)
                rhs = self.compile_expr(rhs_t, env, line)
                if lean_op == "-" and env.get("_int_arith") == "1":
                    return f"(({lhs} : Int) - ({rhs} : Int))"
                lhs = self._coerce_nat_arith_operand(lhs, lhs_t, env, line)
                rhs = self._coerce_nat_arith_operand(rhs, rhs_t, env, line)
                return f"({lhs} {lean_op} {rhs})"
        return None

    def _compile_possessive(self, toks: list[Tok], env: dict[str, str], line: int) -> str:
        """Compile single or chained possessives (`a's b`, `a's b's c`, `a's b[0]`)."""
        obj_expr = self._var_expr(toks[0].val, env)
        obj_ty = self._var_type(toks[0].val, env)
        return self._compile_possessive_from(obj_expr, obj_ty, toks[1:], env, line)

    def _compile_possessive_from(
        self,
        obj_expr: str,
        obj_ty: str,
        tail_toks: list[Tok],
        env: dict[str, str],
        line: int,
    ) -> str:
        rest = [Tok("text", re.sub(r"^'s\s*", "", tail_toks[0].val).strip())] + tail_toks[1:]
        rest = [t for t in rest if t.kind != "text" or t.val]
        if not rest:
            raise CompileError(f"Empty possessive access on {obj_expr}", source=self.source, line=line)

        # Split chained `'s` segments: e.g. `[ref(tag), text("'s"), ref(default val)]` -> `[[ref(tag)], [ref(default val)]]`
        segments: list[list[Tok]] = []
        cur: list[Tok] = []
        for t in rest:
            if t.kind == "text" and "'s" in t.val:
                parts = re.split(r"'s(?:\s+|$)", t.val)
                for pi, part in enumerate(parts):
                    if pi > 0:
                        if cur:
                            segments.append(cur)
                            cur = []
                    if part.strip():
                        cur.append(Tok("text", part.strip()))
            else:
                cur.append(t)
        if cur:
            segments.append(cur)

        cur_expr = obj_expr
        cur_ty = obj_ty
        for seg in segments:
            # Handle trailing `[0]` / `[idx]` attached to the property (`rec's items[0]`)
            idx_suffix: list[Tok] | None = None
            if len(seg) >= 2 and seg[-1].kind == "text" and seg[-1].val.startswith("[") and seg[-1].val.endswith("]"):
                idx_suffix = [seg[-1]]
                seg = seg[:-1]
            elif len(seg) >= 3 and seg[-1].kind == "text" and seg[-1].val.endswith("]"):
                # Find opening `[`
                br_i = next((k for k, x in enumerate(seg) if x.kind == "text" and x.val.startswith("[")), None)
                if br_i is not None and br_i > 0:
                    idx_suffix = seg[br_i:]
                    seg = seg[:br_i]

            cur_expr, cur_ty = self._apply_possessive_step(cur_expr, cur_ty, seg, env, line)
            if idx_suffix is not None:
                cur_sum = self.reg.find_sum_type(cur_ty)
                if cur_sum is not None:
                    list_c = next((c for c in (cur_sum.ctors or []) if c.is_list), None)
                    if list_c is not None and list_c.payload_type:
                        cur_expr = self.project_sum_list(cur_sum, cur_expr, env)
                        cur_ty = list_c.payload_type
                if len(idx_suffix) == 1:
                    m_i = re.match(r"^\[(\d+)\]$", idx_suffix[0].val.strip())
                    if m_i:
                        cur_expr = f"({cur_expr}[{m_i.group(1)}]!)"
                        if cur_ty.startswith("List "):
                            cur_ty = cur_ty[5:].strip()
                        else:
                            cur_ty = ""
                        continue
                inner = [Tok(x.kind, x.val, dict(x.meta)) for x in idx_suffix]
                inner[0].val = inner[0].val.lstrip()[1:].strip()
                inner[-1].val = inner[-1].val.rstrip()[:-1].strip()
                inner = [x for x in inner if x.kind != "text" or x.val]
                idx_e = self.compile_expr(inner, env, line)
                cur_expr = f"({cur_expr}[{idx_e}]!)"
                cur_ty = cur_ty[5:].strip() if cur_ty.startswith("List ") else ""
        return cur_expr

    def _apply_possessive_step(
        self,
        obj_expr: str,
        obj_ty: str,
        seg: list[Tok],
        env: dict[str, str],
        line: int,
    ) -> tuple[str, str]:
        # Unwrap `Option T` when accessing a field/property of `T` (e.g. `base's tag` where `base : Option Record`)
        eff_expr = obj_expr
        eff_ty = obj_ty
        if eff_ty.startswith("Option "):
            eff_expr = f"({obj_expr}.getD default)"
            eff_ty = eff_ty[len("Option ") :].strip()

        if seg and seg[0].kind == "ref":
            rsym = self.reg.resolve_tok(seg[0], line, required=False)
            if rsym is not None:
                if rsym.kind == "type" and f"_payload_{obj_expr}" in env:
                    return env[f"_payload_{obj_expr}"], env.get(f"_payload_ty_{obj_expr}", "")
                if rsym.field_name:
                    return f"{eff_expr}.{rsym.field_name}", (rsym.type or rsym.return_type)
                if rsym.kind in ("lookup-table", "algorithm", "predicate", "alias"):
                    fn = self._fn_name_for(rsym)
                    # When a container-size helper (e.g. `listSize : List α → Nat`) is called on a sum type
                    # with a list variant, project the list variant and take `.length` directly.
                    if rsym.local_name.lower().endswith("size"):
                        eff_sum = self.reg.find_sum_type(eff_ty)
                        if eff_sum is not None:
                            return f"({self.project_sum_list(eff_sum, eff_expr, env)}.length)", "Nat"
                        if eff_ty and " " not in eff_ty and eff_ty != "String":
                            return f"({eff_expr}.length)", "Nat"
                    ctx_args = [env[cp.name] for cp in rsym.context_params if cp.name in env and not fn.startswith(f"{cp.name}.")]
                    ctx_prefix = (" ".join(ctx_args) + " ") if ctx_args else ""
                    extra_defs = self._trailing_local_default_args(rsym, 1)
                    extra_suffix = (" " + " ".join(extra_defs)) if extra_defs else ""
                    return f"({fn} {ctx_prefix}{eff_expr}{extra_suffix})", (rsym.return_type or rsym.type)
                if rsym.kind == "type" and rsym.manual is not None:
                    extra_defs = self._trailing_local_default_args(rsym, 1)
                    extra_suffix = (" " + " ".join(extra_defs)) if extra_defs else ""
                    return f"({rsym.manual} {eff_expr}{extra_suffix})", (rsym.return_type or rsym.type)
        prop_txt = " ".join(t.val.lower() for t in seg if t.kind in ("text", "ref")).strip()
        if prop_txt in ("size", "length"):
            if eff_ty == "String":
                return f"({eff_expr}.toList.length)", "Nat"
            eff_sum = self.reg.find_sum_type(eff_ty)
            if eff_sum is not None:
                return f"({self.project_sum_list(eff_sum, eff_expr, env)}.length)", "Nat"
            if seq_like_elem_type(eff_ty, self.reg) is not None:
                return f"((Bikeshed2Lean.SeqLike.toList {self._atom_arg(eff_expr)}).length)", "Nat"
            return f"({eff_expr}.length)", "Nat"
        if prop_txt == "code point length":
            return f"({to_chars_expr(eff_expr, eff_ty, env, force_string_like=(eff_ty != 'String'))}.length)", "Nat"
        if prop_txt == "value":
            return f"({char_to_nat_expr(eff_expr, eff_ty, env)})", "Nat"
        if prop_txt == "indices":
            if seq_like_elem_type(eff_ty, self.reg) is not None:
                return f"(List.range (Bikeshed2Lean.SeqLike.toList {self._atom_arg(eff_expr)}).length)", "List Nat"
            return f"(List.range {eff_expr}.length)", "List Nat"
        if prop_txt == "last item":
            sl_et = seq_like_elem_type(eff_ty, self.reg)
            if sl_et is not None:
                return f"((Bikeshed2Lean.SeqLike.toList {self._atom_arg(eff_expr)}).getLast!)", sl_et
            return f"({eff_expr}.getLast!)", (eff_ty[5:].strip() if eff_ty.startswith("List ") else "")
        if prop_txt == "first item":
            sl_et = seq_like_elem_type(eff_ty, self.reg)
            if sl_et is not None:
                return f"((Bikeshed2Lean.SeqLike.toList {self._atom_arg(eff_expr)}).head!)", sl_et
            return f"({eff_expr}.head!)", (eff_ty[5:].strip() if eff_ty.startswith("List ") else "")
        if prop_txt == "first two code points":
            return f"(String.ofList ({eff_expr}.toList.take 2))", "String"
        m_ord = re.match(r"^(first|second|third|fourth|fifth)\s+code\s+point$", prop_txt)
        if m_ord:
            return f"({eff_expr}.toList[{_ORDINAL_IDX[m_ord.group(1)]}]?)", "Option Char"
        st_sym = self.reg.find_by_type_name(eff_ty) if eff_ty else None
        if st_sym and st_sym.fields:
            for fld in st_sym.fields:
                if fld.name.lower() == sanitize_ident(prop_txt).lower():
                    return f"{eff_expr}.{fld.name}", fld.type
        raise CompileError(f"Unrecognized possessive property '{prop_txt}' on '{obj_expr}'", source=self.source, line=line)

    def _try_compile_call(self, toks: list[Tok], env: dict[str, str], line: int) -> str | None:
        # Pattern A: `parsing <arg> as a[n] <algo-ref>` (e.g. `parsing tok as a [radix number]`)
        if toks and toks[0].kind == "text" and re.match(r"^parsing\b", toks[0].val, flags=re.I):
            as_toks = self._toks_after_re(toks, r"\bas(?:\s+an?)?\b")
            arg_part = self._toks_before_re(toks, r"\bas(?:\s+an?)?\b")
            if as_toks and as_toks[0].kind == "ref" and arg_part:
                rsym = self.reg.resolve_tok(as_toks[0], line, required=False)
                if rsym is not None and rsym.kind in ("algorithm", "predicate"):
                    if arg_part[0].kind == "text":
                        cleaned = re.sub(r"^parsing(?:\s+|$)", "", arg_part[0].val, flags=re.I).strip()
                        arg_part = ([Tok("text", cleaned)] if cleaned else []) + arg_part[1:]
                    if arg_part:
                        ctx_args = [env[cp.name] for cp in rsym.context_params if cp.name in env]
                        arg_e = self.compile_expr(arg_part, env, line)
                        return f"({self._fn_name_for(rsym)} {' '.join(ctx_args + [arg_e])})"

        # Pattern B: `[result of] [running] <owner>'s <member-ref> on/with <args...>`
        pos_call = self._match_member_call_prefix(toks, line)
        pre_owner_arg: tuple[str, str] | None = None
        if pos_call is not None:
            owner_tok, member_sym, rest_args = pos_call
            owner_e = self.compile_expr([owner_tok], env, line)
            owner_ty = self._infer_toks_type([owner_tok], env, line)
            if member_sym.field_name and member_sym.kind not in ("algorithm", "predicate", "lookup-table", "alias"):
                rest_exprs = [
                    self.compile_expr([x], env, line)
                    for x in rest_args
                    if x.kind in ("var", "code", "cp", "byte")
                ]
                return f"({owner_e}.{member_sym.field_name}" + (f" {' '.join(rest_exprs)}" if rest_exprs else "") + ")"
            call_sym = member_sym
            arg_toks = list(rest_args)
            pre_owner_arg = (owner_e, owner_ty)
        else:
            # Find primary callable `<ref>` at index 0 or after `result of [running [the]]` / `running [the]` / `value of`
            call_idx: int | None = None
            call_sym = None
            for idx, t in enumerate(toks):
                if t.kind == "ref":
                    prefix_txt = " ".join(x.val.lower() for x in toks[:idx] if x.kind == "text").strip()
                    prefix_non_text = [x for x in toks[:idx] if x.kind != "text"]
                    if prefix_non_text:
                        break
                    if prefix_txt and not re.match(r"^(?:result\s+of(?:\s+running(?:\s+the)?)?|running(?:\s+the)?|value\s+of)$", prefix_txt):
                        break
                    rsym = self.reg.resolve_tok(t, line, required=False)
                    if rsym is not None and rsym.kind in ("algorithm", "predicate", "lookup-table", "alias", "state-machine"):
                        call_idx = idx
                        call_sym = rsym
                        break
            if call_idx is None or call_sym is None:
                return None
            arg_toks = list(toks[call_idx + 1 :])

        # Strip trailing `, exclusive` / `, inclusive`
        if arg_toks and arg_toks[-1].kind == "text":
            cleaned_tail = re.sub(r",?\s*(?:inclusive|exclusive)\s*$", "", arg_toks[-1].val, flags=re.I).strip()
            if cleaned_tail:
                arg_toks[-1] = Tok("text", cleaned_tail)
            else:
                arg_toks.pop()

        fn_name = self._fn_name_for(call_sym)
        args: list[str] = []
        for cp in call_sym.context_params:
            if cp.name in env and not fn_name.startswith(f"{cp.name}."):
                args.append(env[cp.name])

        arg_txt = " ".join(t.val.lower() for t in arg_toks if t.kind == "text")
        ctx_names = {cp.name for cp in call_sym.context_params}
        exp_ps = [p for p in call_sym.params if not p.implicit and not p.instance and p.name not in ctx_names]
        req_exp_ps = [p for p in exp_ps if not is_proof_param(p) and p.default is None and not p.optional]
        sl_map_call, _ = extract_text_typeclasses(call_sym.params)
        impl_names_call = {p.name for p in call_sym.params if p.implicit and p.name}

        def _coerce_string_char_list(ae_s: str, src_ty: str, dst_ty: str) -> tuple[str, str]:
            if list_elem_type(dst_ty, self.reg) == "Char":
                if src_ty == "String":
                    return f"({ae_s}.toList)", "List Char"
                s_ref = self.reg.find_refined_type(src_ty)
                if s_ref is not None and (s_ref.refined_base or "String") == "String":
                    return f"({ae_s}.val.toList)", "List Char"
            elif dst_ty == "String" and list_elem_type(src_ty, self.reg) == "Char":
                return f"(String.ofList {ae_s})", "String"
            return ae_s, src_ty

        # Special case: `a [clone] of <expr>` where `call_sym` expects `List α` and `<expr>` is a non-generic nominal type (e.g. sum type / struct)
        if call_sym.local_name.lower().endswith("clone") and arg_toks:
            sub_toks = self._toks_after_re(arg_toks, r"\bof\b") if "of" in arg_txt else arg_toks
            if sub_toks:
                sub_e = self.compile_expr(sub_toks, env, line)
                sub_ty = self._infer_toks_type(sub_toks, env, line)
                if sub_ty and " " not in sub_ty and sub_ty != "String":
                    return sub_e
                return f"({self._fn_name_for(call_sym)} {sub_e})"

        # Single-argument nested expression:
        # `of the result of [running] <inner>`, `on the <algo2> of <arg>`, or `<arg> with its leading ... removed`
        if pre_owner_arg is None and len(req_exp_ps) <= 1 and arg_toks:
            if re.search(r"\bresult\s+of\b", arg_txt) or (
                any(t.kind == "ref" and self._is_callable_ref(t, line) for t in arg_toks)
                and re.search(r"\b(?:on|of)\b", arg_txt)
            ) or ("with its leading" in arg_txt and "removed" in arg_txt):
                sub_toks = arg_toks
                if sub_toks and sub_toks[0].kind == "text":
                    cleaned = re.sub(r"^(?:on|of|with)(?:\s+the)?(?:\s+|$)", "", sub_toks[0].val, flags=re.I).strip()
                    sub_toks = ([Tok("text", cleaned)] if cleaned else []) + sub_toks[1:]
                if sub_toks:
                    sub_e = self.compile_expr(sub_toks, env, line)
                    sub_ty = self._infer_toks_type(sub_toks, env, line)
                    if exp_ps:
                        sub_e, sub_ty = _coerce_string_char_list(sub_e, sub_ty, exp_ps[0].type)
                        sub_e, sub_ty = self._coerce_narrowed_string_like(sub_e, sub_ty, exp_ps[0].type, env)
                        sub_e, _ = self._coerce_seq_like(sub_e, sub_ty, exp_ps[0].type)
                    args.append(sub_e)
                    args.extend(self._trailing_local_default_args(call_sym, 1))
                    return f"({self._fn_name_for(call_sym)} {' '.join(args)})"

        # Structured prepositional clauses (`from <e1> with length <e2> within <e3>`, `from <ptr> to the end of <input>`)
        if pre_owner_arg is None and re.search(r"\b(?:from|with\s+length|within)\b", arg_txt) and (
            re.search(r"\b(?:with\s+length|to\s+the\s+end\s+of|to|within)\b", arg_txt)
        ):
            segs = self._split_prep_args(arg_toks)
            if len(segs) >= 2:
                use_named = (
                    call_sym.manual is None
                    and call_sym.id not in self.inject_overrides
                    and len(segs) <= len(exp_ps)
                    and len({p.name for p in exp_ps[: len(segs)]}) == len(segs)
                    and all(bool(p.name) and p.name != "_" for p in exp_ps[: len(segs)])
                )
                for si, seg in enumerate(segs):
                    se = self.compile_expr(seg, env, line)
                    sty = self._infer_toks_type(seg, env, line)
                    if si < len(exp_ps):
                        if exp_ps[si].type == "Nat" and sty == "Int":
                            se = f"({se}.toNat)"
                        else:
                            se, sty = self._coerce_narrowed_string_like(se, sty, exp_ps[si].type, env)
                            se, _ = self._coerce_seq_like(se, sty, exp_ps[si].type)
                    if use_named:
                        args.append(f"({exp_ps[si].name} := {se})")
                    else:
                        args.append(se)
                args.extend(self._trailing_local_default_args(call_sym, len(segs)))
                return f"({self._fn_name_for(call_sym)} {' '.join(args)})"

        # General positional argument extraction
        i = 0
        n_args = len(arg_toks)
        pos_idx = 0
        pos_arg_types: list[str] = []
        pos_arg_exprs: list[str] = []
        pos_arg_cp_int: list[int | None] = []

        def add_pos_arg(expr: str, ty: str, cp_int: int | None = None) -> None:
            nonlocal pos_idx
            args.append(expr)
            pos_arg_exprs.append(expr)
            pos_arg_types.append(ty)
            pos_arg_cp_int.append(cp_int)
            pos_idx += 1

        if pre_owner_arg is not None:
            owner_e, owner_ty = pre_owner_arg
            if exp_ps:
                owner_e, owner_ty = self._coerce_narrowed_string_like(owner_e, owner_ty, exp_ps[0].type, env)
                owner_e, owner_ty = self._coerce_seq_like(owner_e, owner_ty, exp_ps[0].type)
            add_pos_arg(owner_e, owner_ty)

        while i < n_args:
            tok = arg_toks[i]
            # `<a>this</a>'s <slot-ref>` or `<const-ref>'s <member-ref>`
            if (
                tok.kind == "ref"
                and i + 2 < n_args
                and arg_toks[i + 1].kind == "text"
                and arg_toks[i + 1].val.lstrip().startswith("'s")
                and arg_toks[i + 2].kind == "ref"
            ):
                bs = self.reg.resolve_tok(tok, line, required=False)
                ss = self.reg.resolve_tok(arg_toks[i + 2], line, required=False)
                if bs is not None and bs.manual == "this" and ss is not None and ss.manual:
                    add_pos_arg(self._var_expr(ss.manual, env), self._var_type(ss.manual, env))
                    i += 3
                    continue
                if bs is not None and bs.manual != "this":
                    owner_e_p = self.compile_expr([tok], env, line)
                    owner_ty_p = self._infer_toks_type([tok], env, line)
                    ae, aty = self._apply_possessive_step(owner_e_p, owner_ty_p, [arg_toks[i + 2]], env, line)
                    add_pos_arg(ae, aty)
                    i += 3
                    continue
            # `<var> as a [string]`
            if (
                tok.kind == "var"
                and i + 2 < n_args
                and arg_toks[i + 1].kind == "text"
                and re.match(r"^\s*as\s+a\s*$", arg_toks[i + 1].val, flags=re.I)
                and arg_toks[i + 2].kind == "ref"
                and (arg_toks[i + 2].lt or arg_toks[i + 2].val).lower() == "string"
            ):
                add_pos_arg(f"(String.singleton {self._var_expr(tok.val, env)})", "String")
                i += 3
                continue
            # `<var> <unary-bool-pred-ref>` (e.g. `item is not active`)
            if tok.kind == "var" and i + 1 < n_args and arg_toks[i + 1].kind == "ref":
                psym = self.reg.resolve_tok(arg_toks[i + 1], line, required=False)
                if psym is not None and psym.kind in ("predicate", "alias") and psym.return_type == "Bool":
                    ve_arg = self._coerce_arg_for_param(self._var_expr(tok.val, env), [tok], psym, env, line)
                    add_pos_arg(f"({self._fn_name_for(psym)} {ve_arg})", "Bool")
                    i += 2
                    continue
            # `<var>'s <ref>` possessive
            if (
                tok.kind == "var"
                and i + 2 < n_args
                and arg_toks[i + 1].kind == "text"
                and arg_toks[i + 1].val.lstrip().startswith("'s")
                and arg_toks[i + 2].kind == "ref"
            ):
                ae = self._compile_possessive(arg_toks[i : i + 3], env, line)
                aty = self._infer_toks_type(arg_toks[i : i + 3], env, line)
                if pos_idx < len(exp_ps):
                    ae, aty = self._coerce_narrowed_string_like(ae, aty, exp_ps[pos_idx].type, env)
                    ae, aty = self._coerce_seq_like(ae, aty, exp_ps[pos_idx].type)
                add_pos_arg(ae, aty)
                i += 3
                continue
            # `<var>'s <plain-prop>`
            if (
                tok.kind == "var"
                and i + 1 < n_args
                and arg_toks[i + 1].kind == "text"
                and re.match(r"^\s*'s\s+\S+", arg_toks[i + 1].val)
            ):
                m_prop = re.match(r"^\s*'s\s+(size|length|value|indices|last\s+item|first\s+item|code\s+point\s+length)\b", arg_toks[i + 1].val, flags=re.I)
                if m_prop:
                    ae = self._compile_possessive([tok, Tok("text", f"'s {m_prop.group(1)}")], env, line)
                    add_pos_arg(ae, "Nat" if m_prop.group(1) in ("size", "length", "value", "code point length") else "")
                    i += 2
                    continue
            if tok.kind == "var":
                ae = self._var_expr(tok.val, env)
                aty = self._var_type(tok.val, env)
                if pos_idx < len(exp_ps):
                    exp_ty = exp_ps[pos_idx].type
                    if exp_ty == "Char" and aty == "Option Char":
                        ae = f"({ae}.getD '\\x00')"
                    else:
                        ae, aty = _coerce_string_char_list(ae, aty, exp_ty)
                        ae, aty = self._coerce_narrowed_string_like(ae, aty, exp_ty, env)
                        ae, aty = self._coerce_seq_like(ae, aty, exp_ty)
                        w_sym = self.reg.find_wrapper_type(aty)
                        if w_sym is not None and w_sym.refined_base and exp_ty.split(".")[-1] == w_sym.refined_base.split(".")[-1]:
                            ae = f"{ae}.val"
                        else:
                            ae = self._maybe_refine_expr(ae, aty, exp_ty, env)
                            ae = self._maybe_widen_refinement(ae, aty, exp_ty)
                add_pos_arg(ae, aty)
            elif tok.kind == "code":
                exp_ty = exp_ps[pos_idx].type if pos_idx < len(exp_ps) else ""
                if (
                    exp_ty
                    and exp_ty not in ("String", "Char", "Nat", "Int", "Bool")
                    and " " not in exp_ty
                    and exp_ty not in sl_map_call
                    and exp_ty not in impl_names_call
                    and self.reg.find_refined_type(exp_ty) is None
                    and self.reg.find_wrapper_type(exp_ty) is None
                ):
                    add_pos_arg(f".{sanitize_ident(tok.val.lower())}", exp_ty)
                else:
                    add_pos_arg(lean_str(tok.val), "String")
            elif tok.kind == "cp":
                cp_int = int(tok.meta["int"])
                add_pos_arg(lean_char(cp_int), "Char", cp_int=cp_int)
            elif tok.kind == "byte":
                add_pos_arg(f"0x{int(tok.meta['int']):02X}", "UInt8")
            elif tok.kind == "ref":
                asym = self.reg.resolve_tok(tok, line, required=False)
                if asym is not None:
                    if asym.manual == "c":
                        ce = env.get("_c", "c")
                        cty = env.get("_ty_c", "Option Char")
                        if pos_idx < len(exp_ps) and exp_ps[pos_idx].type == "Char" and cty == "Option Char":
                            ce = f"({ce}.getD '\\x00')"
                            cty = "Char"
                        add_pos_arg(ce, cty)
                    elif asym.ctor is not None and asym.kind != "type":
                        ae = f"{asym.member_of}.{asym.ctor}" if asym.member_of else f".{asym.ctor}"
                        add_pos_arg(ae, asym.member_of or asym.type)
                    elif asym.kind in ("const", "set"):
                        add_pos_arg(self._fn_name_for(asym), asym.type or asym.return_type)
            elif tok.kind == "text":
                low = tok.val.strip().lower()
                if "the given value" in low or low == "given value":
                    gv = env.get("_given_value", "newValue")
                    add_pos_arg(gv, self._var_type(gv, env) or "String")
                elif low in ("true", "false"):
                    add_pos_arg(low, "Bool")
                elif re.search(r"\b(?:and\s+)?(true|false)\b", low):
                    m_b = re.search(r"\b(true|false)\b", low)
                    assert m_b is not None
                    add_pos_arg(m_b.group(1), "Bool")
                elif re.match(
                    r"^(?:(?:and|by|with|to|from)\s+)?(one|two|three|four|five|\d+)(?:\s+(?:bytes?|code\s+points?|items?)(?:\s+(?:from|of|in))?)?\.?$",
                    low,
                ):
                    m_n = re.match(
                        r"^(?:(?:and|by|with|to|from)\s+)?(one|two|three|four|five|\d+)(?:\s+(?:bytes?|code\s+points?|items?)(?:\s+(?:from|of|in))?)?\.?$",
                        low,
                    )
                    assert m_n is not None
                    raw_n = m_n.group(1)
                    add_pos_arg(str(_WORD_NUMS[raw_n]) if raw_n in _WORD_NUMS else raw_n, "Nat")
                else:
                    m_bv = re.search(r"\b(?:on|of|with|to|from|in)\s+the\s+([A-Za-z_][A-Za-z0-9_]*)\b", tok.val, flags=re.I)
                    if m_bv:
                        bv = m_bv.group(1)
                        if bv in env:
                            add_pos_arg(env[bv], self._var_type(bv, env))
                        elif bv.lower() in env:
                            add_pos_arg(env[bv.lower()], self._var_type(bv.lower(), env))
            i += 1

        # Polymorphic `[StringLike S C]` / `[CharLike C]` call-site dispatch:
        # promote narrowed/wrapped string arguments and adapt char arguments for non-`String` targets.
        ctx_arg_count = len(args) - len(pos_arg_exprs)
        sl_map, cl_set = extract_text_typeclasses(call_sym.params)
        if sl_map:
            val_exp_ps = [p for p in exp_ps if not is_proof_param(p)]
            s_subst: dict[str, str] = {}
            for j, (ae, aty) in enumerate(zip(pos_arg_exprs, pos_arg_types)):
                if j >= len(val_exp_ps):
                    break
                pty = val_exp_ps[j].type.strip()
                if pty in sl_map:
                    if self.reg.find_refined_type(aty) is None:
                        promoted = False
                        ref_hyp = env.get(f"_refined_hyp_{ae}")
                        ref_ty = env.get(f"_refined_ty_{ae}")
                        if ref_hyp and ref_ty:
                            r_sym = self.reg.find_refined_type(ref_ty)
                            if r_sym is not None and (r_sym.refined_base or "String") == "String":
                                qual_rt = self.reg.ref_for_lean_refined(r_sym)
                                wrapped = f"(⟨{ae}, {ref_hyp}⟩ : {qual_rt})"
                                args[ctx_arg_count + j] = wrapped
                                pos_arg_exprs[j] = wrapped
                                pos_arg_types[j] = qual_rt
                                aty = qual_rt
                                promoted = True
                        if not promoted:
                            w_sym = self.reg.find_wrapper_type(aty)
                            if w_sym is not None and w_sym.refined_base:
                                unwrapped = ae if ae.endswith(".val") else f"{ae}.val"
                                args[ctx_arg_count + j] = unwrapped
                                pos_arg_exprs[j] = unwrapped
                                pos_arg_types[j] = w_sym.refined_base
                                aty = w_sym.refined_base
                    s_subst[pty] = aty
            for k, (ae, aty, cp_val) in enumerate(zip(pos_arg_exprs, pos_arg_types, pos_arg_cp_int)):
                if k >= len(val_exp_ps):
                    break
                pty = val_exp_ps[k].type.strip()
                concrete_s = next(
                    (s_subst.get(s_var) for s_var, c_var in sl_map.items() if c_var == pty and c_var in cl_set),
                    None,
                )
                if concrete_s and concrete_s != "String":
                    if cp_val is not None:
                        adapted = cp_lit_expr(cp_val, "Char", env, force_char_like=True)
                        args[ctx_arg_count + k] = adapted
                        pos_arg_exprs[k] = adapted
                    elif aty == "Char":
                        adapted = f"(CharLike.ofChar {ae})"
                        args[ctx_arg_count + k] = adapted
                        pos_arg_exprs[k] = adapted

        # For `lean-manual` combinators whose omitted trailing defaulted params reference locally compiled
        # generated symbols, emit those defaults at the call site so `Prelude.lean` stays decoupled from `Generated.lean`.
        args.extend(self._trailing_local_default_args(call_sym, len(pos_arg_exprs)))

        # Synthesize proof arguments for trailing `Assert:` proof parameters on `call_sym`
        val_ps = [p for p in exp_ps if not is_proof_param(p)]
        proof_ps = [p for p in exp_ps if is_proof_param(p)]
        if proof_ps and len(req_exp_ps) <= len(pos_arg_exprs) <= len(val_ps):
            param_map = {p.name: ae for p, ae in zip(val_ps, pos_arg_exprs)}
            ty_map = {p.name: aty for p, aty in zip(val_ps, pos_arg_types)}
            for pp in proof_ps:
                args.append(self.synthesize_call_proof_arg(pp.type, param_map, ty_map, env))

        fn = self._fn_name_for(call_sym)
        if call_sym.elem_fn and len(args) == 1:
            v_arg = next((t.val for t in arg_toks if t.kind == "var"), None)
            if v_arg and self._var_type(v_arg, env) in ("Char", "UInt8"):
                fn = call_sym.elem_fn.split(".")[-1] if call_sym.spec == self.reg.current_spec else call_sym.elem_fn

        if args:
            return f"({fn} {' '.join(args)})"
        return fn

    def _trailing_local_default_args(self, call_sym: Symbol, supplied_count: int) -> list[str]:
        """Emit omitted trailing defaults on `lean-manual` symbols when they reference locally generated symbols."""
        if call_sym.manual is None:
            return []
        ctx_names = {cp.name for cp in call_sym.context_params}
        val_ps = [
            p
            for p in call_sym.params
            if not p.implicit and not p.instance and not is_proof_param(p) and p.name not in ctx_names
        ]
        if supplied_count >= len(val_ps):
            return []
        omitted = val_ps[supplied_count:]
        if not all(p.default is not None for p in omitted):
            return []
        earlier_names = {p.name for p in val_ps[:supplied_count] if p.name}
        # Never emit a default that references an earlier parameter name (not in scope at the call site).
        if any(
            re.search(rf"\b{re.escape(en)}\b", p.default or "")
            for p in omitted
            for en in earlier_names
        ):
            return []
        # Only emit when at least one omitted default references a locally compiled (non-manual) symbol,
        # so `Prelude.lean` does not have to depend on `Generated.lean`.
        local_gen_names = {
            nm
            for lsym in self.reg.local_symbols.values()
            if lsym.manual is None
            for nm in (lsym.local_name, lsym.lean_name)
            if nm
        }
        if not any(
            re.search(rf"\b{re.escape(ln)}\b", p.default or "")
            for p in omitted
            for ln in local_gen_names
        ):
            return []
        out: list[str] = []
        for p in omitted:
            d = (p.default or "").strip()
            out.append(d if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", d) else self._paren(d))
        return out

    def _maybe_refine_expr(self, arg_expr: str, src_ty: str, dst_ty: str, env: dict[str, str]) -> str:
        """If `dst_ty` is a refinement type and `arg_expr` has an in-scope refinement proof, wrap `⟨arg_expr, h⟩`."""
        dst_ref = self.reg.find_refined_type(dst_ty)
        if dst_ref is None:
            return arg_expr
        if self.reg.find_refined_type(src_ty) is not None or self.reg.find_wrapper_type(src_ty) is not None:
            return arg_expr
        h_ref = env.get(f"_refined_hyp_{arg_expr}")
        if h_ref:
            return f"⟨{arg_expr}, {h_ref}⟩"
        return arg_expr

    def _maybe_refine_arg(self, arg_expr: str, src_ty: str, rsym: Symbol, env: dict[str, str]) -> str:
        ctx_names = {cp.name for cp in rsym.context_params}
        exp_ps = [p for p in rsym.params if not p.implicit and not p.instance and not is_proof_param(p) and p.name not in ctx_names]
        if not exp_ps:
            return arg_expr
        return self._maybe_refine_expr(arg_expr, src_ty, exp_ps[0].type, env)

    @staticmethod
    def _strip_outer_parens(s: str) -> str:
        """Strip balanced redundant outer parentheses from a Lean expression string."""
        s = s.strip()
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
            if not balanced or depth != 0:
                break
            s = s[1:-1].strip()
        return s

    @classmethod
    def _extract_is_identical_eq(cls, s: str) -> tuple[str, str, str] | None:
        """Parse `Bikeshed2Lean.isIdentical (<lhs>) (<rhs>) = <true|false>` into `(lhs, rhs, want)`."""
        s = cls._strip_outer_parens(s)
        prefix = "Bikeshed2Lean.isIdentical "
        if not s.startswith(prefix):
            return None
        rest = s[len(prefix) :].strip()
        args: list[str] = []
        for _ in range(2):
            if not rest.startswith("("):
                return None
            depth = 0
            end = -1
            for idx, ch in enumerate(rest):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0:
                        end = idx
                        break
            if end < 0:
                return None
            args.append(rest[1:end].strip())
            rest = rest[end + 1 :].strip()
        if rest == "= true":
            return args[0], args[1], "true"
        if rest == "= false":
            return args[0], args[1], "false"
        return None

    def synthesize_call_proof_arg(
        self,
        proof_ty: str,
        param_map: dict[str, str],
        ty_map: dict[str, str],
        env: dict[str, str],
    ) -> str:
        """Synthesize a Lean proof argument for a trailing `Assert:` proof parameter at a call site."""
        # Substitute formal param names with actual expressions
        goal = proof_ty
        for pnm, aexpr in param_map.items():
            goal = re.sub(rf"\b{re.escape(pnm)}\b", aexpr, goal)
        # 1. Non-empty check `Bikeshed2Lean.isIdentical (<x>) ("") = false` (or `(<x>).val ≠ ""`)
        #    when `x` comes from a wrapper type carrying `.nonEmpty` or a local non-empty hypothesis
        ident_goal = self._extract_is_identical_eq(goal)
        ne_expr: str | None = None
        is_ident_ne = False
        if ident_goal is not None and ident_goal[1] == '""' and ident_goal[2] == "false":
            ne_expr = self._strip_outer_parens(ident_goal[0])
            is_ident_ne = True
        else:
            m_ne = re.match(r"^\(?([A-Za-z_][A-Za-z0-9_'.]*)\)?\.val\s*(?:≠|!=)\s*\"\"$", goal.strip())
            if m_ne:
                ne_expr = f"{m_ne.group(1)}.val"
        if ne_expr is not None:
            x_e = self._strip_outer_parens(ne_expr[:-4]) if ne_expr.endswith(".val") else ne_expr

            def _wrap_ne(proof_expr: str) -> str:
                if is_ident_ne:
                    if proof_expr.startswith("(by "):
                        return proof_expr
                    return f"(by simpa [Bikeshed2Lean.isIdentical] using {proof_expr})"
                return proof_expr if proof_expr.startswith("(") else f"({proof_expr})"

            for pnm, aexpr in param_map.items():
                a_clean = self._strip_outer_parens(aexpr)
                if a_clean in (x_e, ne_expr):
                    x_ty = ty_map.get(pnm, "")
                    if self.reg.find_wrapper_type(x_ty) is not None:
                        base_w = a_clean[:-4] if a_clean.endswith(".val") else a_clean
                        return _wrap_ne(f"{base_w}.nonEmpty")
            hne = env.get(f"_nonempty_hyp_{x_e}") or env.get(f"_nonempty_hyp_{ne_expr}")
            if hne:
                return _wrap_ne(hne)
            for cand in (x_e, ne_expr):
                if cand.endswith(".val"):
                    base_w = self._strip_outer_parens(cand[:-4])
                    if self.reg.find_wrapper_type(env.get(f"_ty_{base_w}", "")) is not None:
                        return _wrap_ne(f"{base_w}.nonEmpty")
                elif self.reg.find_wrapper_type(env.get(f"_ty_{cand}", "")) is not None:
                    return _wrap_ne(f"{cand}.nonEmpty")
        # 2. Disjunction `A ∨ B ...` where a disjunct is syntactically reflexive
        #    (`X = X` or `Bikeshed2Lean.isIdentical (X) (X) = true`)
        disjs = [d.strip() for d in goal.split("∨")]
        if len(disjs) >= 2:
            for idx, d in enumerate(disjs):
                d_clean = self._strip_outer_parens(d)
                leaf_proof: str | None = None
                ident_d = self._extract_is_identical_eq(d_clean)
                if ident_d is not None and ident_d[2] == "true":
                    lhs_d = self._strip_outer_parens(ident_d[0])
                    rhs_d = self._strip_outer_parens(ident_d[1])
                    lhs_norm = re.sub(r"^some\s+\(([A-Za-z_][A-Za-z0-9_'.]*)\)$", r"some \1", lhs_d)
                    rhs_norm = re.sub(r"^some\s+\(([A-Za-z_][A-Za-z0-9_'.]*)\)$", r"some \1", rhs_d)
                    if lhs_norm == rhs_norm:
                        # Closed constructors/literals reduce definitionally (`rfl`), whereas
                        # symbolic variables (`a : Nat`) need `simp` via `LawfulBEq`.
                        is_closed_const = bool(
                            re.match(
                                r'^(?:true|false|none|\d+|"[^"]*"|\'[^\']*\'|(?:some\s+)?[A-Z][A-Za-z0-9_.\']*)$',
                                lhs_norm,
                            )
                        )
                        leaf_proof = "rfl" if is_closed_const else "(by first | rfl | simp [Bikeshed2Lean.isIdentical])"
                else:
                    parts = [x.strip() for x in d_clean.split("=", 1)]
                    if len(parts) == 2 and parts[0] == parts[1]:
                        leaf_proof = "rfl"
                if leaf_proof is not None:
                    if idx == 0:
                        return f"(Or.inl {leaf_proof})"
                    # Construct right-nested Or.inr ... (Or.inl leaf) / Or.inr leaf
                    term = leaf_proof if idx == len(disjs) - 1 else f"Or.inl {leaf_proof}"
                    for _ in range(idx):
                        term = f"Or.inr ({term})"
                    return f"({term})"
        # 3. General tactic discharge using local context + struct predicates (`S.is<Ctor>` are `@[simp]`).
        # Try bare `simp_all +zetaDelta` first so unused simp defs never trigger `linter.unusedSimpArgs`.
        simp_defs: list[str] = []
        join_ctx = env.get("_active_join_props", "")
        for sym in self.reg.local_symbols.values():
            if sym.kind == "struct" and sym.invariant_fn and sym.invariant_fn not in simp_defs:
                if sym.invariant_fn in goal:
                    simp_defs.append(sym.invariant_fn)
            elif sym.kind in ("predicate", "alias", "lookup-table") and sym.local_name not in simp_defs:
                if any(tok in goal for tok in (sym.local_name, sym.local_name.split(".")[-1])) or (
                    join_ctx and sym.local_name in join_ctx
                ):
                    simp_defs.append(sym.local_name)
        m_opt = re.search(r"\(([A-Za-z_][A-Za-z0-9_']*)\.getD\s+default\)", goal)
        if m_opt:
            opt_v = m_opt.group(1)
            opt_arms = ["(simp_all +zetaDelta; done)"]
            if simp_defs:
                opt_arms.append(f"(simp_all +zetaDelta [{', '.join(simp_defs)}]; done)")
            return f"(by cases {opt_v} with | none => simp_all +zetaDelta | some value => first | {' | '.join(opt_arms)})"
        disj_close = "(apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)"
        arms: list[str] = [
            "(simp_all +zetaDelta; done)",
            f"((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try {disj_close}); done)",
        ]
        if simp_defs:
            defs_s = ", ".join(simp_defs)
            arms.append(
                f"((try simp_all +zetaDelta [{defs_s}]); "
                f"(try split <;> simp_all +zetaDelta); "
                f"(try {disj_close}); done)"
            )
        # Fallback for calls relying on a read-only `Option <Struct>` invariant (e.g. `base` carrying `Option.elim base True Struct.Invariant`)
        opt_ro_vars = [v.strip() for v in env.get("_opt_struct_ro", "").split(",") if v.strip()]
        h_inv_fn = env.get("_h_struct_inv", "")
        if opt_ro_vars and h_inv_fn:
            # Prefer narrow sum-type clause deps first (e.g. `isTagged -> isList payload`), then goal-predicate clauses, then full deps
            sum_markers: list[str] = []
            for lsym in self.reg.local_symbols.values():
                if lsym.kind == "sum" and lsym.local_name not in sum_markers:
                    if any(
                        st.kind == "struct"
                        and st.invariant_fn == h_inv_fn
                        and st.fields
                        and any(f.type.split(".")[-1] == lsym.local_name for f in st.fields)
                        for st in self.reg.local_symbols.values()
                    ):
                        sum_markers.append(lsym.local_name)
            sum_deps = self.reg.collect_focused_inv_deps([h_inv_fn], sum_markers) if sum_markers else []
            focused_deps = self.reg.collect_focused_inv_deps([h_inv_fn], sum_markers + list(simp_defs))
            inv_deps = self.reg.collect_transitive_pred_deps([h_inv_fn])
            dep_tiers: list[list[str]] = []
            for cand_deps in (sum_deps, focused_deps, inv_deps):
                if not cand_deps:
                    continue
                merged = list(simp_defs) + [d for d in cand_deps if d not in simp_defs]
                if merged and merged not in dep_tiers:
                    dep_tiers.append(merged)
            for tier in dep_tiers:
                all_s = ", ".join(tier)
                for ov in opt_ro_vars:
                    arms.append(
                        f"(cases {ov} with "
                        f"| none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) "
                        f"| some value => (first | (simp_all +zetaDelta [{all_s}]; done) | (dup_prop_hyps; (try simp +zetaDelta [{all_s}] at *); (try simp_all +zetaDelta); done)))"
                    )
        # Fallback for disjunctions containing `<lhs> = <rhs>` or `Bikeshed2Lean.isIdentical (<lhs>) (<rhs>) = ...`
        # where `<lhs>` has custom non-`LawfulBEq` `BEq` (`cases _hc : <lhs>`)
        first_disj = self._strip_outer_parens(disjs[0]) if disjs else goal.strip()
        lhs_e_fb: str | None = None
        ident_fb = self._extract_is_identical_eq(first_disj)
        if ident_fb is not None:
            cand_lhs = self._strip_outer_parens(ident_fb[0])
            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$", cand_lhs):
                lhs_e_fb = cand_lhs
        else:
            m_eq_lhs = re.match(r"^([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)\s*=", first_disj)
            if m_eq_lhs:
                lhs_e_fb = m_eq_lhs.group(1)
        if lhs_e_fb and len(disjs) >= 2:
            lhs_e = lhs_e_fb
            case_close_arms: list[str] = [
                "(simp_all +zetaDelta; done)",
                "(simp_all +zetaDelta [BEq.beq]; done)",
            ]
            if simp_defs:
                defs_s = ", ".join(simp_defs)
                case_close_arms.append(f"(simp_all +zetaDelta [{defs_s}]; done)")
                case_close_arms.append(f"(simp_all +zetaDelta [{defs_s}, BEq.beq]; done)")
            case_close_arms.append("(simp_all +zetaDelta [bne, BEq.beq]; done)")
            if simp_defs:
                defs_s = ", ".join(simp_defs)
                case_close_arms.append(f"(simp_all +zetaDelta [{defs_s}, bne, BEq.beq]; done)")
            arms.append(
                f"((cases caseEq : {lhs_e}) <;> (try simp_all +zetaDelta) <;> (try split) <;> (first | {' | '.join(case_close_arms)}))"
            )
        return f"(by first | {' | '.join(arms)})"

    def _maybe_widen_refinement(self, arg_expr: str, src_ty: str, dst_ty: str) -> str:
        """If `src_ty` and `dst_ty` are distinct refinement structures over `String`, synthesize a proof-carrying widening coercion."""
        src_ref = self.reg.find_refined_type(src_ty)
        dst_ref = self.reg.find_refined_type(dst_ty)
        if (
            src_ref is None
            or dst_ref is None
            or src_ref.refined_type == dst_ref.refined_type
            or (src_ref.refined_base or "String") != "String"
            or (dst_ref.refined_base or "String") != "String"
        ):
            return arg_expr
        preds = self.reg.collect_transitive_pred_deps([src_ref.local_name, dst_ref.local_name])
        uses_sl = False
        uses_cl = False
        for pnm in preds:
            ps = self.reg.by_local_name.get(pnm)
            if ps is not None:
                sl, cl = extract_text_typeclasses(ps.params)
                if sl:
                    uses_sl = True
                if cl:
                    uses_cl = True
        simp_items: list[str] = list(preds)
        if uses_sl:
            simp_items.append("Bikeshed2Lean.StringLike.toChars_string")
        if uses_cl:
            simp_items.append("Bikeshed2Lean.CharLike.toNat_char")
        simp_items.extend(["List.all_eq_true", "Bool.and_eq_true", "decide_eq_true_eq"])
        return (
            f"(⟨({arg_expr}).val, by "
            f"have validProof := ({arg_expr}).valid; "
            f"simp only [{', '.join(simp_items)}] at validProof ⊢; "
            f"intro char charMem; have := validProof char charMem; omega⟩ : {dst_ty})"
        )

    @staticmethod
    def _split_prep_args(toks: list[Tok]) -> list[list[Tok]]:
        """Split prepositional argument clauses (`from`, `with length`, `to the end of`, `to`, `within`)."""
        prep_re = re.compile(r"\b(?:with\s+length|to\s+the\s+end\s+of|from|within|to)\b", flags=re.I)
        segs: list[list[Tok]] = []
        cur: list[Tok] = []
        for t in toks:
            if t.kind != "text":
                cur.append(t)
                continue
            pos = 0
            for m in prep_re.finditer(t.val):
                pre = t.val[pos : m.start()].strip(" ,")
                if pre:
                    cur.append(Tok("text", pre))
                if cur:
                    segs.append(cur)
                    cur = []
                pos = m.end()
            rem = t.val[pos:].strip(" ,")
            if rem:
                cur.append(Tok("text", rem))
        if cur:
            segs.append(cur)
        return segs

    @staticmethod
    def _toks_before_re(toks: list[Tok], pat: str) -> list[Tok]:
        out: list[Tok] = []
        for t in toks:
            if t.kind in ("text", "ref"):
                m = re.search(pat, t.val, flags=re.I)
                if m:
                    pre = t.val[: m.start()].strip()
                    if pre and t.kind == "text":
                        out.append(Tok("text", pre))
                    return out
            out.append(t)
        return out

    @staticmethod
    def _toks_after_re(toks: list[Tok], pat: str) -> list[Tok]:
        for idx, t in enumerate(toks):
            if t.kind in ("text", "ref"):
                m = re.search(pat, t.val, flags=re.I)
                if m:
                    post = t.val[m.end() :].strip()
                    return ([Tok("text", post)] if (post and t.kind == "text") else []) + toks[idx + 1 :]
        return []


def clean_ws_lower(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip().lower()
