"""Spec-agnostic prose expression & condition compiler (`list[Tok]` -> Lean 4 expression)."""

from __future__ import annotations

import re
from typing import Any

from .dom import (
    WORD_NUMS,
    CompileError,
    Tok,
    lean_char,
    lean_str,
    sanitize_ident,
    tokens_to_str,
)
from .symbols import (
    Symbol,
    SymbolRegistry,
    char_to_nat_expr,
    code_point_literal_expr,
    explicit_params,
    extract_text_typeclasses,
    instantiate_symbol_return_type,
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
        registry: SymbolRegistry,
        source: str,
        *,
        active_state_type: str | None = None,
    ) -> None:
        self.registry = registry
        self.source = source
        self.active_state_type = active_state_type

    def _var_expr(self, name: str, env: dict[str, str]) -> str:
        if name in env:
            return env[name]
        s_name = sanitize_ident(name)
        if s_name in env:
            return env[s_name]
        return s_name

    def _var_type(self, name: str, env: dict[str, str]) -> str:
        return env.get(f"_ty_{name}") or env.get(f"_ty_{sanitize_ident(name)}") or ""

    def _cs(self, env: dict[str, str]) -> str:
        return env.get("_cs", "cs")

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

    def _function_name_for(self, symbol: Symbol) -> str:
        ref = self.registry.ref_for_lean(symbol)
        return f"({ref})" if " " in ref and not (ref.startswith("(") and ref.endswith(")")) else ref

    def _promote_string_like_arg_types(
        self,
        symbol: Symbol,
        arg_types: list[str],
        arg_exprs: list[str],
        env: dict[str, str],
    ) -> list[str]:
        """Promote `[StringLike S C]` positional arg types via in-scope refinement hypotheses or wrapper `refined_base`."""
        sl_map, _ = extract_text_typeclasses(symbol.params)
        if not sl_map:
            return arg_types
        context_names = {context_param.name for context_param in symbol.context_params}
        explicit_param_list = [param for param in explicit_params(symbol.params) if not is_proof_param(param) and param.name not in context_names]
        out = list(arg_types)
        for j, (arg_expr, arg_type) in enumerate(zip(arg_exprs, arg_types)):
            if j >= len(explicit_param_list):
                break
            if explicit_param_list[j].type.strip() not in sl_map:
                continue
            if self.registry.find_refined_type(arg_type) is not None:
                continue
            ref_type = env.get(f"_refined_ty_{arg_expr}") if arg_expr else None
            if ref_type:
                refined_symbol = self.registry.find_refined_type(ref_type)
                if refined_symbol is not None and (refined_symbol.refined_base or "String") == "String":
                    out[j] = self.registry.ref_for_lean_refined(refined_symbol)
                    continue
            wrapper_symbol = self.registry.find_wrapper_type(arg_type)
            if wrapper_symbol is not None and wrapper_symbol.refined_base:
                out[j] = wrapper_symbol.refined_base
        return out

    def _container_elem_type(self, owner_type: str) -> str:
        """Infer element type from `List E`, list-backed aliases, or single-parameter container types (e.g. `Queue Elem`)."""
        elem = list_elem_type(owner_type, self.registry)
        if elem:
            return elem
        s = owner_type.strip()
        if s.startswith("(") and s.endswith(")"):
            s = s[1:-1].strip()
        parts = s.split(None, 1)
        if len(parts) == 2 and parts[0] not in ("Option", "Sum", "Except"):
            sym = self.registry.find_by_type_name(parts[0]) or self.registry.by_local_name.get(parts[0].split(".")[-1])
            if sym is not None and sym.kind == "type":
                return parts[1].strip()
        return ""

    @staticmethod
    def _split_sum_type(lean_type: str) -> tuple[str, str] | None:
        """Split `Sum TypeA TypeB` into `(TypeA, TypeB)`, respecting nested parentheses."""
        s = lean_type.strip()
        if s.startswith("(") and s.endswith(")"):
            s = s[1:-1].strip()
        if not s.startswith("Sum "):
            return None
        rest = s[4:].strip()
        parts: list[str] = []
        cur: list[str] = []
        depth = 0
        for ch in rest:
            if ch == "(":
                depth += 1
                cur.append(ch)
            elif ch == ")":
                depth = max(0, depth - 1)
                cur.append(ch)
            elif ch.isspace() and depth == 0:
                if cur:
                    part = "".join(cur).strip()
                    if part.startswith("(") and part.endswith(")"):
                        part = part[1:-1].strip()
                    parts.append(part)
                    cur = []
            else:
                cur.append(ch)
        if cur:
            part = "".join(cur).strip()
            if part.startswith("(") and part.endswith(")"):
                part = part[1:-1].strip()
            parts.append(part)
        if len(parts) == 2:
            return parts[0], parts[1]
        return None

    @staticmethod
    def _skip_lean_literal(expr: str, idx: int) -> int | None:
        """If `expr[idx]` starts a Lean string or char literal, return the index just past it."""
        length = len(expr)
        ch = expr[idx]
        if ch == '"':
            idx += 1
            while idx < length:
                if expr[idx] == "\\":
                    idx += 2
                elif expr[idx] == '"':
                    return idx + 1
                else:
                    idx += 1
            return length
        if ch == "'" and (idx == 0 or not (expr[idx - 1].isalnum() or expr[idx - 1] in ("_", "'"))):
            if idx + 2 < length and expr[idx + 1] not in ("\\", "'") and expr[idx + 2] == "'":
                return idx + 3
            if idx + 2 < length and expr[idx + 1] == "\\":
                end_idx = idx + 3
                while end_idx < length and expr[end_idx].isalnum():
                    end_idx += 1
                if end_idx < length and expr[end_idx] == "'":
                    return end_idx + 1
        return None

    @classmethod
    def _split_top_level_op(cls, expr: str, op: str) -> tuple[str, str] | None:
        """Split `expr` on the first top-level occurrence of `op` outside brackets and literals."""
        depth = 0
        op_len = len(op)
        idx = 0
        length = len(expr)
        while idx <= length - op_len:
            next_literal = cls._skip_lean_literal(expr, idx)
            if next_literal is not None:
                idx = next_literal
                continue
            ch = expr[idx]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0 and expr[idx : idx + op_len] == op:
                if op == "=":
                    prev_ch = expr[idx - 1] if idx > 0 else ""
                    next_ch = expr[idx + 1] if idx + 1 < length else ""
                    if prev_ch in ("=", "!", ":", "<", ">") or next_ch in ("=", ">"):
                        idx += 1
                        continue
                lhs = expr[:idx].strip()
                rhs = expr[idx + op_len :].strip()
                if lhs and rhs:
                    return lhs, rhs
            idx += 1
        return None

    @classmethod
    def _has_top_level_binder_or_branch(cls, expr: str) -> bool:
        """Return True if `expr` has a depth-0 Lean binder or branch keyword outside brackets/literals."""
        depth = 0
        idx = 0
        length = len(expr)
        while idx < length:
            next_literal = cls._skip_lean_literal(expr, idx)
            if next_literal is not None:
                idx = next_literal
                continue
            ch = expr[idx]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0:
                if ch in ("∀", "∃", "λ"):
                    return True
                for keyword in ("forall", "exists", "fun", "let", "if", "match", "have"):
                    keyword_len = len(keyword)
                    if expr.startswith(keyword, idx):
                        prev_ok = idx == 0 or not (expr[idx - 1].isalnum() or expr[idx - 1] in ("_", "'"))
                        next_idx = idx + keyword_len
                        next_ok = next_idx == length or not (expr[next_idx].isalnum() or expr[next_idx] in ("_", "'"))
                        if prev_ok and next_ok:
                            return True
            idx += 1
        return False

    @classmethod
    def _has_top_level_lower_eq_op(cls, expr: str) -> bool:
        """Return True if `expr` has a depth-0 operator with lower precedence than `=` outside brackets/literals."""
        depth = 0
        idx = 0
        length = len(expr)
        while idx < length:
            next_literal = cls._skip_lean_literal(expr, idx)
            if next_literal is not None:
                idx = next_literal
                continue
            ch = expr[idx]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0 and (ch in ("↔", "→", "∨", "∧", "¬", ";") or expr.startswith(("->", "<->"), idx)):
                return True
            idx += 1
        return False

    @staticmethod
    def _split_followed_by_segments(tokens: list[Tok]) -> list[list[Tok]]:
        """Split a token list into operand segments separated by `,? followed by`."""
        segments: list[list[Tok]] = []
        cur: list[Tok] = []
        pat = re.compile(r",?\s*\bfollowed\s+by\b\s*", re.I)
        for token in tokens:
            if token.kind != "text":
                cur.append(token)
                continue
            pos = 0
            for match in pat.finditer(token.val):
                pre = token.val[pos : match.start()].strip().rstrip(",").strip()
                if pre:
                    cur.append(Tok("text", pre))
                if cur:
                    segments.append(cur)
                    cur = []
                pos = match.end()
            remaining = token.val[pos:].strip()
            if remaining:
                cur.append(Tok("text", remaining))
        if cur:
            segments.append(cur)
        return segments

    def _coerce_call_arg_basic(self, arg_expr: str, arg_type: str, exp_type: str) -> tuple[str, str]:
        """Coerce `UIntN -> Nat` and `TypeA/TypeB -> Sum TypeA TypeB` at call sites."""
        exp_clean = exp_type.strip()
        arg_clean = arg_type.strip()
        if exp_clean == "Nat" and uint_bound(arg_clean) is not None:
            return f"({self._atom_arg(arg_expr)}.toNat)", "Nat"
        sum_parts = self._split_sum_type(exp_clean)
        if sum_parts is not None and arg_clean and not arg_clean.startswith("Sum "):
            type_a, type_b = sum_parts
            if arg_clean == type_a or arg_clean.split(".")[-1] == type_a.split(".")[-1]:
                return f"(Sum.inl {self._atom_arg(arg_expr)})", exp_clean
            if arg_clean == type_b or arg_clean.split(".")[-1] == type_b.split(".")[-1]:
                return f"(Sum.inr {self._atom_arg(arg_expr)})", exp_clean
        return arg_expr, arg_type

    def _infer_tokens_type(self, tokens: list[Tok], env: dict[str, str], line: int) -> str:
        """Best-effort Lean type inference for an expression token sequence (used for Option/UInt coercions)."""
        clean = [token for token in tokens if token.kind != "text" or token.val.strip(" .")]
        if not clean:
            return ""
        # Strip leading articles and trailing `, in order` / punctuation
        while clean and clean[0].kind == "text":
            char = re.sub(r"^(?:the|a|an)(?:\s+|$)", "", clean[0].val, flags=re.I).strip()
            if char != clean[0].val:
                if char:
                    clean = [Tok("text", char)] + clean[1:]
                else:
                    clean = clean[1:]
            else:
                break
        if clean and clean[-1].kind == "text":
            trimmed_tail = re.sub(r",?\s*\bin\s+order\.?$", "", clean[-1].val, flags=re.I).rstrip(".,").strip()
            clean = clean[:-1] + ([Tok("text", trimmed_tail)] if trimmed_tail else [])
        if (
            len(clean) == 2
            and clean[0].kind == "text"
            and clean[0].val.strip().lower() in ("bytes", "byte", "code points", "code point", "items", "item", "pointer")
            and clean[1].kind == "var"
        ):
            clean = [clean[1]]
        if not clean:
            return ""
        text = " ".join(token.val.lower() for token in clean if token.kind == "text").strip(" .")
        full_text = " ".join(token.val.lower() for token in clean if token.kind in ("text", "ref")).strip(" .")

        # Inline conditional (`<then> if <cond>; otherwise <else>`): infer branch type (with Sum-narrowing)
        if "; otherwise" in text and re.search(r"\bif\b", text):
            for ow_idx, ow_tok in enumerate(clean):
                if ow_tok.kind == "text":
                    ow_match = re.search(r";\s*otherwise,?(?:\s+to\b)?(?:\s+|$)", ow_tok.val, flags=re.I)
                    if ow_match:
                        else_tail = ow_tok.val[ow_match.end() :].strip()
                        else_toks = ([Tok("text", else_tail)] if else_tail else []) + clean[ow_idx + 1 :]
                        if len(else_toks) == 1 and else_toks[0].kind == "var":
                            sum_parts = self._split_sum_type(self._var_type(else_toks[0].val, env))
                            if sum_parts is not None:
                                return sum_parts[1]
                        if else_toks:
                            return self._infer_tokens_type(else_toks, env, line)
                        break

        if full_text in ("empty string", "the empty string"):
            return "String"
        # String/byte/sequence concatenation `<e1>, followed by <e2>...`
        if "followed by" in text:
            segments = self._split_followed_by_segments(clean)
            if len(segments) >= 2:
                segment_types = [self._infer_tokens_type(segment, env, line) for segment in segments]
                for segment_type in segment_types:
                    if segment_type and (
                        seq_like_elem_type(segment_type, self.registry) is not None
                        or list_elem_type(segment_type, self.registry) is not None
                    ):
                        return segment_type
                if any(segment_type == "UInt8" for segment_type in segment_types) or any(
                    token.kind == "byte" for token in clean
                ):
                    return "List UInt8"
                return "String"
        # `... converted to a[n] <type>`
        if "converted to" in full_text:
            after_conv = self._tokens_after_regex(clean, r"\bconverted\s+to\b")
            conv_type = self._resolve_converted_target_type(after_conv, line)
            if conv_type and not is_bare_type_ctor(conv_type, self.registry):
                return conv_type
        # `an empty <type-ref>` (e.g. nominal `SeqLike` accumulator; ignore element ref after `of` in `a list of <T>s, initially empty`)
        if ("empty" in text or "initially empty" in text) and not any(token.kind in ("var", "code", "cp", "byte") for token in clean):
            head_tokens = self._tokens_before_regex(clean, r"\bof\b") if re.search(r"\bof\b", text) else clean
            head_text = " ".join(token.val.lower() for token in head_tokens if token.kind == "text")
            if not re.search(r"\b(?:list|set|map|stack|queue)\b", head_text):
                for token in head_tokens:
                    if token.kind == "ref":
                        ref_symbol = self.registry.resolve_token(token, line, required=False)
                        if ref_symbol is not None and ref_symbol.kind == "type":
                            if ref_symbol.lean_name in ("List", "Array", "ByteArray") or ref_symbol.lean_name.startswith("List ") or ref_symbol.type.startswith("List "):
                                break
                            resolved_type = self.registry.ref_for_lean(ref_symbol)
                            if seq_like_elem_type(resolved_type, self.registry) is not None:
                                return resolved_type
                            if ref_symbol.lean_name == "String":
                                return "String"
        # Indexed access: `the <var>i</var>th <elem> of <var>seq</var>`
        if any(token.kind == "text" and token.val.lower().startswith("th") for token in clean) and "of" in text:
            var_idx = [token.val for token in clean if token.kind == "var"]
            if len(var_idx) >= 2:
                seq_type_item = self._var_type(var_idx[1], env)
                if seq_type_item == "String" and "code unit" in full_text:
                    return "UInt16"
                if seq_type_item == "String":
                    return "Char"
                sl_elem_i = seq_like_elem_type(seq_type_item, self.registry)
                if sl_elem_i is not None:
                    return sl_elem_i
                lst_elem_i = list_elem_type(seq_type_item, self.registry)
                if lst_elem_i is not None:
                    return lst_elem_i
        # Explicit sum constructor: `an <variant-ref> containing <expr>`
        if len(clean) >= 2 and clean[0].kind == "ref" and clean[1].kind == "text" and re.match(r"^containing\b", clean[1].val, flags=re.I):
            variant_symbol = self.registry.resolve_token(clean[0], line, required=False)
            if variant_symbol is not None and variant_symbol.kind == "sum" and variant_symbol.member_of:
                return variant_symbol.member_of
        # Wrapper / refined-type literal: `<ref> "<lit>"`
        if len(clean) == 2 and clean[0].kind == "ref" and clean[1].kind == "code":
            wrapper_symbol = self.registry.resolve_token(clean[0], line, required=False)
            if wrapper_symbol is not None:
                if wrapper_symbol.refined_type is not None:
                    return self.registry.ref_for_lean_refined(wrapper_symbol)
                if self.registry.find_wrapper_type(self.registry.ref_for_lean(wrapper_symbol)) is not None:
                    return self.registry.ref_for_lean(wrapper_symbol)
        # `<expr> as a(n) <wrapper-or-refined-or-variant-ref>`
        if len(clean) >= 3 and clean[-1].kind == "ref" and clean[-2].kind == "text" and re.search(r"\bas\s+an?\s*$", clean[-2].val, flags=re.I):
            target_symbol = self.registry.resolve_token(clean[-1], line, required=False)
            if target_symbol is not None:
                if target_symbol.kind == "sum" and target_symbol.member_of:
                    return target_symbol.member_of
                if target_symbol.refined_type is not None:
                    return self.registry.ref_for_lean_refined(target_symbol)
                if target_symbol.kind in ("type", "struct", "enum", "sum") and (clean[-1].lt or clean[-1].val).lower() != "string":
                    return self.registry.ref_for_lean(target_symbol)
        if (
            len(clean) == 2
            and clean[0].kind == "text"
            and re.fullmatch(r"(?:the\s+)?value\s+of", clean[0].val.strip(), flags=re.I)
            and clean[1].kind == "var"
        ):
            return "Nat"
        if full_text in ("given value", "the given value"):
            given_var = env.get("_given_value", "newValue")
            return self._var_type(given_var, env) or "String"
        if re.match(r"^that\s+(?:code\s+point|code\s+unit|byte|item)$", full_text) and "_ty__that_elem" in env:
            return env["_ty__that_elem"]
        if re.match(r"^(?:its\s+)?(?:first|second|third|fourth|fifth)\s+code\s+point$", full_text):
            return "Option Char"
        if "_ord_seq" in env and full_text in _ORDINAL_IDX:
            return "Option Char"
        if re.match(r"^(?:its\s+)?first\s+two\s+code\s+points$", full_text):
            return "String"
        if re.match(r"^code\s+point\s+whose\s+value\s+is\b", full_text):
            return "Char"
        if re.match(r"^byte\s+whose\s+value\s+is\b", full_text):
            return "UInt8"
        if re.match(r"^byte\s+sequence\s+whose\s+first\s+byte\s+is\b", full_text):
            return "List UInt8"
        if "shortest sequence" in full_text and "base ten" in full_text:
            before_rep = self._tokens_before_regex(clean, r"\brepresenting\b")
            return "List UInt8" if any(token.kind == "byte" for token in before_rep) else "String"
        if self._is_byte_literal_seq(clean):
            return "List UInt8"
        if any(
            token.kind == "text" and re.search(r"(?:<<|>>|(?<!\|)\|(?!\|)|(?<!&)&(?!&)|%|[×\*/\+\u2212])", token.val)
            for token in clean
        ) and not any(token.kind == "code" for token in clean):
            if not any(token.kind == "ref" and self._is_callable_ref(token, line) for token in clean):
                return "Int" if env.get("_int_arith") == "1" else "Nat"
        if (
            len(clean) >= 3
            and clean[-1].kind == "ref"
            and clean[-2].kind == "text"
            and clean[-2].val.strip().endswith(",")
        ):
            member_symbol = self.registry.resolve_token(clean[-1], line, required=False)
            if member_symbol is not None and member_symbol.kind == "algorithm":
                prefix_clause = clean[-2].val.strip()[:-1].strip()
                base_ctor = clean[:-2] + ([Tok("text", prefix_clause)] if prefix_clause else [])
                base_type = self._infer_tokens_type(base_ctor, env, line) if base_ctor else ""
                if member_symbol.elem_fn and base_type in ("Char", "Option Char", "UInt8"):
                    return "UInt8" if base_type == "UInt8" else "Char"
                base_expr = self._var_expr(base_ctor[0].val, env) if (len(base_ctor) == 1 and base_ctor[0].kind == "var") else ""
                promoted = self._promote_string_like_arg_types(member_symbol, [base_type], [base_expr], env)
                return instantiate_symbol_return_type(member_symbol, promoted, [base_expr]) or promoted[0]
        if clean[0].kind == "text" and re.match(r"^new\b", clean[0].val, flags=re.I) and len(clean) >= 2 and clean[1].kind == "ref":
            target_symbol = self.registry.resolve_token(clean[1], line, required=False)
            if target_symbol is not None and target_symbol.kind in ("type", "struct"):
                return self.registry.ref_for_lean(target_symbol)
        if len(clean) == 1:
            token = clean[0]
            if token.kind == "var":
                return self._var_type(token.val, env)
            if token.kind == "cp":
                return "Char"
            if token.kind == "code":
                return "String"
            if token.kind == "byte":
                return "UInt8"
            if token.kind == "text":
                if token.val.strip() in ("true", "false"):
                    return "Bool"
                if re.match(r"^\d+$", token.val.strip()):
                    return "Nat"
                if re.match(r"^0x[0-9a-fA-F]+$", token.val.strip()):
                    return "Nat"
                if token.val.strip() in env:
                    return self._var_type(token.val.strip(), env)
                return ""
            if token.kind == "ref":
                ref_symbol = self.registry.resolve_token(token, line, required=False)
                if ref_symbol is not None:
                    if ref_symbol.manual == "Bikeshed2Lean.remaining":
                        return "List Char"
                    if ref_symbol.manual == "c":
                        return env.get("_ty_c", "Option Char")
                    if ref_symbol.manual == "none":
                        return "Option _"
                    return ref_symbol.return_type or ref_symbol.type
        # Possessive chain `<obj>'s <prop1>'s <prop2>...` (skip if expression is a call starting with a callable ref or `result of`/`running`)
        starts_with_call = (
            (clean[0].kind == "ref" and self._is_callable_ref(clean[0], line))
            or (clean[0].kind == "text" and bool(re.match(r"^(?:result\s+of|running)\b", clean[0].val.strip(), flags=re.I)))
        )
        if not starts_with_call and (
            any(token.kind == "text" and "'s" in token.val for token in clean)
            or (clean[0].kind == "text" and re.match(r"^its\b", clean[0].val, flags=re.I))
        ):
            last_token = clean[-1]
            if last_token.kind == "ref":
                ref_symbol = self.registry.resolve_token(last_token, line, required=False)
                if ref_symbol is not None:
                    if ref_symbol.field_name and clean[0].kind == "var":
                        obj_e = self._var_expr(clean[0].val, env)
                        narrowed_ty = env.get(f"_opt_unwrapped_ty_{obj_e}.{ref_symbol.field_name}")
                        if narrowed_ty:
                            return narrowed_ty
                    return ref_symbol.return_type or ref_symbol.type
                poss_tail = self._tokens_after_regex(clean, r"'s\b")
                poss_text = " ".join(t.val.lower() for t in poss_tail if t.kind in ("text", "ref")).strip()
                if poss_text in ("last item", "first item"):
                    owner_tokens = self._tokens_before_regex(clean, r"'s\b")
                    owner_type = self._infer_tokens_type(owner_tokens, env, line) if owner_tokens else ""
                    if owner_type.startswith("Option "):
                        owner_type = owner_type[len("Option ") :].strip()
                    elem = self._container_elem_type(owner_type)
                    if elem:
                        return elem
            if last_token.kind == "text":
                lt = re.sub(r"^'s\s+", "", last_token.val.strip().lower())
                if lt in ("size", "length", "code point length", "value"):
                    return "Nat"
                if lt in ("last item", "first item") or re.match(r"^\[[^\]]+\]$", lt):
                    # Infer element type of `<owner>'s last item` / `<owner>'s [idx]` (supports `List E`, 1-arg containers, and 2-variant sum types)
                    owner_tokens = self._tokens_before_regex(clean, r"'s\b")
                    owner_type = self._infer_tokens_type(owner_tokens, env, line) if owner_tokens else ""
                    if owner_type.startswith("Option "):
                        owner_type = owner_type[len("Option ") :].strip()
                    # Check `<obj>'s <field>[idx]` (e.g. `base's path[0]`)
                    if len(clean) >= 2 and clean[-2].kind == "ref":
                        field_symbol = self.registry.resolve_token(clean[-2], line, required=False)
                        if field_symbol is not None and (field_symbol.return_type or field_symbol.type):
                            owner_type = field_symbol.return_type or field_symbol.type
                    elem = self._container_elem_type(owner_type)
                    if elem:
                        return elem
                    other_symbol = self.registry.find_sum_type(owner_type) if owner_type else None
                    if other_symbol is not None and other_symbol.ctors:
                        list_ctor = next((ctor for ctor in other_symbol.ctors if ctor.is_list and (ctor.payload_type or "").startswith("List ")), None)
                        if list_ctor is not None and list_ctor.payload_type:
                            return list_ctor.payload_type[5:].strip()
                    return ""
        # `(the) last/first <item> in/of <seq>` (e.g. `the last item in parts`)
        if (
            len(clean) >= 2
            and clean[0].kind == "text"
            and re.match(r"^(?:the\s+)?(?:last|first)\b", clean[0].val.strip(), flags=re.I)
            and any(token.kind == "text" and re.search(r"\b(?:in|of)\b", token.val, flags=re.I) for token in clean)
        ):
            seq_tokens = self._tokens_after_regex(clean, r"\b(?:in|of)\b")
            owner_type = self._infer_tokens_type(seq_tokens, env, line) if seq_tokens else ""
            if owner_type.startswith("Option "):
                owner_type = owner_type[len("Option ") :].strip()
            elem = self._container_elem_type(owner_type)
            if elem:
                return elem
            other_symbol = self.registry.find_sum_type(owner_type) if owner_type else None
            if other_symbol is not None and other_symbol.ctors:
                list_ctor = next((ctor for ctor in other_symbol.ctors if ctor.is_list and (ctor.payload_type or "").startswith("List ")), None)
                if list_ctor is not None and list_ctor.payload_type:
                    return list_ctor.payload_type[5:].strip()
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
            seq_type = self._var_type(clean[0].val, env)
            if "×" in seq_type:
                index_match = re.match(r"^\[(\d+)\]$", clean[1].val.strip())
                if index_match:
                    parts = [part.strip() for part in seq_type.split("×")]
                    inner_idx = int(index_match.group(1))
                    if 0 <= inner_idx < len(parts):
                        return parts[inner_idx]
            if seq_type.startswith("List "):
                return seq_type[5:].strip()
            if seq_type == "String":
                return "Char"
        if "interpreted as" in full_text and ("decimal" in full_text or "hexadecimal" in full_text):
            return "Nat"
        if any(token.kind == "text" and re.search(r"[+\u2212\u00d7*/^]", token.val) for token in clean):
            if not any(token.kind == "ref" and self._is_callable_ref(token, line) for token in clean):
                return "Int" if env.get("_int_arith") == "1" else "Nat"
        # Call expression (at index 0 or after `result of [running [the]]` / `running [the]`)
        # Also support `[result of] running <owner>'s <member-ref> on <args...>`
        pos_call = self._match_member_call_prefix(clean, line)
        if pos_call is not None:
            owner_token, owner_member_symbol, rest_args = pos_call
            if owner_member_symbol.kind in ("algorithm", "predicate", "lookup-table", "alias"):
                owner_type = self._infer_tokens_type([owner_token], env, line)
                arg_tys = [owner_type] + self._extract_call_arg_types(rest_args, env, line)
                return instantiate_symbol_return_type(owner_member_symbol, arg_tys)
            if owner_member_symbol.field_name:
                return owner_member_symbol.return_type or owner_member_symbol.type

        call_i = None
        for index_clause, typeclass_name in enumerate(clean):
            if typeclass_name.kind == "ref":
                prefix_clause = " ".join(x.val.lower() for x in clean[:index_clause] if x.kind == "text").strip()
                if any(x.kind != "text" for x in clean[:index_clause]):
                    break
                if prefix_clause and not re.match(r"^(?:result\s+of(?:\s+running(?:\s+the)?)?|running(?:\s+the)?|value\s+of)$", prefix_clause):
                    break
                call_i = index_clause
                break
        if call_i is not None:
            ref_symbol = self.registry.resolve_token(clean[call_i], line, required=False)
            if ref_symbol is not None and ref_symbol.kind in ("algorithm", "predicate", "lookup-table", "alias"):
                arg_tys, arg_exprs = self._extract_call_arg_types_and_exprs(clean[call_i + 1 :], env, line)
                arg_tys = self._promote_string_like_arg_types(ref_symbol, arg_tys, arg_exprs, env)
                ret = instantiate_symbol_return_type(ref_symbol, arg_tys, arg_exprs)
                if ref_symbol.effect == "option" and ret and not ret.startswith("Option "):
                    return f"Option {ret}"
                return ret
        return ""

    def _match_member_call_prefix(self, tokens: list[Tok], line: int) -> tuple[Tok, Symbol, list[Tok]] | None:
        """Match `[result of] running [the] <owner-var-or-ref>'s <member-ref> <on|with args...>`."""
        idx = 0
        has_running_kw = False
        if tokens and tokens[0].kind == "text":
            low = tokens[0].val.strip().lower()
            if re.match(r"^(?:result\s+of(?:\s+running(?:\s+the)?)?|running(?:\s+the)?)$", low):
                idx = 1
                has_running_kw = True
        if (
            idx + 2 < len(tokens)
            and tokens[idx].kind in ("var", "ref")
            and tokens[idx + 1].kind == "text"
            and tokens[idx + 1].val.lstrip().startswith("'s")
            and tokens[idx + 2].kind == "ref"
        ):
            owner_token = tokens[idx]
            if owner_token.kind == "ref":
                other_symbol = self.registry.resolve_token(owner_token, line, required=False)
                if other_symbol is not None and other_symbol.manual == "this":
                    return None
            member_symbol = self.registry.resolve_token(tokens[idx + 2], line, required=False)
            if member_symbol is not None and (member_symbol.kind in ("algorithm", "predicate", "lookup-table", "alias") or member_symbol.field_name):
                rest = tokens[idx + 3 :]
                if rest and (
                    has_running_kw
                    or (rest[0].kind == "text" and bool(re.match(r"^(?:on|with|given)\b", rest[0].val.strip(), flags=re.I)))
                ):
                    return owner_token, member_symbol, rest
        return None

    def _extract_call_arg_types(self, arg_tokens: list[Tok], env: dict[str, str], line: int) -> list[str]:
        lean_types, _ = self._extract_call_arg_types_and_exprs(arg_tokens, env, line)
        return lean_types

    def _extract_call_arg_types_and_exprs(self, arg_tokens: list[Tok], env: dict[str, str], line: int) -> tuple[list[str], list[str]]:
        arg_tys: list[str] = []
        arg_exprs: list[str] = []
        i = 0
        n = len(arg_tokens)
        while i < n:
            token = arg_tokens[i]
            if (
                token.kind in ("var", "ref")
                and i + 2 < n
                and arg_tokens[i + 1].kind == "text"
                and arg_tokens[i + 1].val.lstrip().startswith("'s")
                and arg_tokens[i + 2].kind == "ref"
            ):
                member_symbol = self.registry.resolve_token(arg_tokens[i + 2], line, required=False)
                arg_tys.append((member_symbol.return_type or member_symbol.type) if member_symbol is not None else "")
                arg_exprs.append("")
                i += 3
                continue
            if token.kind in ("var", "code", "cp", "byte"):
                arg_tys.append(self._infer_tokens_type([token], env, line))
                arg_exprs.append(self._var_expr(token.val, env) if token.kind == "var" else token.val)
            elif token.kind == "ref":
                arg_symbol = self.registry.resolve_token(token, line, required=False)
                if arg_symbol is not None and (arg_symbol.ctor is not None or arg_symbol.kind in ("const", "set")):
                    arg_tys.append(arg_symbol.member_of or arg_symbol.type or arg_symbol.return_type)
                    arg_exprs.append("")
            elif token.kind == "text":
                low = token.val.strip().lower()
                b_match = re.search(r"\b(true|false)\b", low)
                if b_match:
                    arg_tys.append("Bool")
                    arg_exprs.append(b_match.group(1))
                else:
                    num_match = re.match(
                        r"^(?:(?:and|by|with|to|from)\s+)?(one|two|three|four|five|\d+)(?:\s+(?:bytes?|code\s+points?|items?)(?:\s+(?:from|of|in))?)?\.?$",
                        low,
                    )
                    if num_match:
                        raw_n = num_match.group(1)
                        val_s = str(WORD_NUMS[raw_n]) if raw_n in WORD_NUMS else raw_n
                        arg_tys.append("Nat")
                        arg_exprs.append(val_s)
            i += 1
        return arg_tys, arg_exprs

    @staticmethod
    def _has_clause_verb(tokens: list[Tok], registry: SymbolRegistry | None = None) -> bool:
        remaining_text = " ".join(x.val.lower() for x in tokens if x.kind in ("text", "ref"))
        if re.search(
            r"\b(?:is|are|was|does|do|has|have|starts|ends|contains|equals|points|doesn't|isn't|meets|returns|includes|cannot)\b",
            remaining_text,
        ):
            return True
        if registry is not None:
            for index_expr, x in enumerate(tokens):
                if x.kind == "ref":
                    # A predicate ref only makes a standalone clause when preceded by a subject (`idx_x > 0`),
                    # not as a bare object after `is A or <pred>` or after an article (`a <pred>`).
                    if index_expr == 0:
                        continue
                    if tokens[index_expr - 1].kind == "text" and re.search(r"\b(?:a|an|the)\s*$", tokens[index_expr - 1].val, flags=re.I):
                        continue
                    resolved_symbol = registry.resolve_token(x, 0, required=False)
                    if resolved_symbol is not None and resolved_symbol.kind in ("predicate", "alias") and resolved_symbol.return_type == "Bool":
                        return True
        return False

    def _split_comma_and_clauses(self, tokens: list[Tok]) -> list[list[Tok]]:
        """Split comma-separated conjunctions (`A, B, and C` or `A, and B`) while protecting value/range lists."""
        full_text = " ".join(token.val.lower() for token in tokens if token.kind == "text")
        if ", and" not in full_text and ",and" not in full_text:
            return [tokens]
        if "in the ranges" in full_text or "in the range" in full_text:
            return [tokens]

        # First split at `, and ` (outermost) and check whether prefix itself has comma-separated clauses (`A, B, and C`)
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        pat = re.compile(r",\s*(?:and(?:\s+|$))?", re.I)
        for idx, token in enumerate(tokens):
            if token.kind != "text":
                cur.append(token)
                continue
            pos = 0
            chunk_start = 0
            text = token.val
            while pos < len(text):
                match = pat.search(text, pos)
                if not match:
                    break
                before = text[chunk_start : match.start()].strip()
                after = text[match.end() :].strip()
                candidate_lhs = cur + ([Tok("text", before)] if before else [])
                candidate_rhs = ([Tok("text", after)] if after else []) + tokens[idx + 1 :]
                # Do NOT split `, or ` or `, nor ` here (handled at lower precedence)
                if re.match(r"^(?:or|nor)\b", after, flags=re.I):
                    pos = match.end()
                    continue
                if candidate_lhs and candidate_rhs and self._has_clause_verb(candidate_lhs, self.registry) and self._has_clause_verb(candidate_rhs, self.registry):
                    if before:
                        cur.append(Tok("text", before))
                    if cur:
                        parts.append(cur)
                        cur = []
                    chunk_start = match.end()
                pos = match.end()
            remaining = text[chunk_start:].strip()
            if remaining:
                cur.append(Tok("text", remaining))
        if cur:
            parts.append(cur)
        # Only accept if every split part is a real clause (has a verb/predicate)
        if len(parts) > 1 and all(self._has_clause_verb(part, self.registry) for part in parts):
            return parts
        return [tokens]

    def _split_top_conj_disj(self, tokens: list[Tok], keyword: str, *, require_comma: bool = False) -> list[list[Tok]]:
        """Split a condition token list on top-level `and` or `or` without breaking `A is X or Y` / `X is not A and not B`."""
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        if require_comma:
            pat = re.compile(rf",\s*{keyword}(?:\s+|$)", re.I)
        else:
            pat = re.compile(rf"(?:,\s*(?:{keyword}(?:\s+|$))|(?:^|\s+)\b{keyword}\b(?:\s+|$))", re.I)
        for idx, token in enumerate(tokens):
            if token.kind != "text":
                cur.append(token)
                continue
            pos = 0
            chunk_start = 0
            text = token.val
            while pos < len(text):
                match = pat.search(text, pos)
                if not match:
                    break
                before = text[chunk_start : match.start()].strip()
                after = text[match.end() :].strip()
                cur_text = " ".join(x.val.lower() for x in cur if x.kind == "text") + " " + before.lower()
                remaining_tokens = ([Tok("text", after)] if after else []) + tokens[idx + 1 :]
                remaining_text = " ".join(x.val.lower() for x in remaining_tokens if x.kind in ("text", "ref"))
                should_split = True
                if keyword == "or":
                    if not self._has_clause_verb(remaining_tokens, self.registry):
                        should_split = False
                    # Protect `its <f1> or <f2> is ...` (factored possessive subject on LHS)
                    if not self._has_clause_verb(cur + ([Tok("text", before)] if before else []), self.registry):
                        should_split = False
                elif keyword == "and":
                    if "leading and trailing" in (cur_text + " and " + after.lower()):
                        should_split = False
                    elif re.search(r"\bbetween\b", cur_text):
                        should_split = False
                    elif "in the ranges" in cur_text:
                        should_split = False
                    elif "following it are" in remaining_text:
                        # Protect `contains a U+XXXX and the two code points following it are not ...`
                        should_split = False
                    elif re.match(r"^not\b", after.lower()) and not self._has_clause_verb(remaining_tokens, self.registry):
                        # Protect `X is not A and not B` / `contains a code point that is not A and not B`
                        should_split = False
                    elif not self._has_clause_verb(remaining_tokens, self.registry):
                        should_split = False
                    elif re.search(
                        r"\bare\s+(?:not\s+)?(?:equal|identical)(?:\s+to\s+each\s+other)?\s*\.?$",
                        re.split(r"\b(?:and|or)\b", remaining_text, maxsplit=1)[0].strip(),
                    ) and not self._has_clause_verb(cur + ([Tok("text", before)] if before else []), self.registry):
                        # Protect plural subjects such as `<A> and <B> are equal` / `<A> and <B> are identical`
                        should_split = False
                if should_split:
                    if before:
                        cur.append(Tok("text", before))
                    if cur:
                        parts.append(cur)
                        cur = []
                    chunk_start = match.end()
                pos = match.end()
            remaining = text[chunk_start:].strip()
            if remaining:
                cur.append(Tok("text", remaining))
        if cur:
            parts.append(cur)
        return parts

    def compile_cond(self, cond: Any, env: dict[str, str], line: int) -> str:
        if isinstance(cond, tuple) and cond[0] == "or":
            return " || ".join(self._paren(self.compile_cond(cond_item, env, line)) for cond_item in cond[1])
        if isinstance(cond, tuple) and cond[0] == "and":
            return " && ".join(self._paren(self.compile_cond(cond_item, env, line)) for cond_item in cond[1])
        if isinstance(cond, tuple) and cond[0] == "raw":
            return self.compile_condition_tokens(cond[1], env, line)
        raise CompileError(f"Unknown condition AST: {cond!r}", source=self.source, line=line)

    def compile_condition_tokens(self, tokens: list[Tok], env: dict[str, str], line: int) -> str:
        tokens = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
        while tokens and tokens[0].kind == "text":
            cleaned = re.sub(r"^(?:if|either)(?:\s+|$)", "", tokens[0].val, flags=re.I).strip()
            if cleaned != tokens[0].val:
                if cleaned:
                    tokens[0].val = cleaned
                else:
                    tokens.pop(0)
            else:
                break
        if not tokens:
            return "true"

        plain_only = " ".join(token.val.lower() for token in tokens if token.kind == "text").strip(" .")
        if len(tokens) == 1 and tokens[0].kind == "text" and plain_only in ("true", "false"):
            return plain_only

        # `A and if B`
        for idx, token in enumerate(tokens):
            if token.kind == "text":
                match = re.search(r"(?:^|\s+)\band\s+if(?:\s+|$)", token.val, flags=re.I)
                if match:
                    first_tail = token.val[: match.start()].strip()
                    second_head = token.val[match.end() :].strip()
                    a_tokens = tokens[:idx] + ([Tok("text", first_tail)] if first_tail else [])
                    b_tokens = ([Tok("text", second_head)] if second_head else []) + tokens[idx + 1 :]
                    conj_env = dict(env)
                    conj_env["_in_bool_conj"] = "1"
                    return f"{self._paren(self.compile_condition_tokens(a_tokens, conj_env, line))} && {self._paren(self.compile_condition_tokens(b_tokens, conj_env, line))}"

        # `neither A[, ] nor B`
        if tokens and tokens[0].kind == "text" and re.match(r"^neither(?:\s|$)", tokens[0].val, flags=re.I):
            rest = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
            rest[0].val = re.sub(r"^neither(?:\s+|$)", "", rest[0].val, flags=re.I).strip()
            if not rest[0].val:
                rest.pop(0)
            for sep_re in (r",\s*nor(?:\s+|$)", r"(?:^|\s+)\bnor(?:\s+|$)"):
                for idx, token in enumerate(rest):
                    if token.kind == "text":
                        match = re.search(sep_re, token.val, flags=re.I)
                        if match:
                            first_tail = token.val[: match.start()].strip()
                            second_head = token.val[match.end() :].strip()
                            a_tokens = rest[:idx] + ([Tok("text", first_tail)] if first_tail else [])
                            b_tokens = ([Tok("text", second_head)] if second_head else []) + rest[idx + 1 :]
                            return f"!({self.compile_condition_tokens(a_tokens, env, line)}) && !({self.compile_condition_tokens(b_tokens, env, line)})"

        # Boolean connective precedence (matching English punctuation & standard logic):
        # 1. Comma-separated conjunctions (`A, B, and C` / `A, and B`)
        conj_clauses = self._split_comma_and_clauses(tokens)
        if len(conj_clauses) > 1:
            conj_env = dict(env)
            conj_env["_in_bool_conj"] = "1"
            return " && ".join(self._paren(self.compile_condition_tokens(part, conj_env, line)) for part in conj_clauses)

        # 2. Comma-separated disjunctions (`A, or B and C`)
        disj_clauses = self._split_top_conj_disj(tokens, "or", require_comma=True)
        if len(disj_clauses) > 1:
            return " || ".join(self._paren(self.compile_condition_tokens(part, env, line)) for part in disj_clauses)

        # 3. Bare `or` (lower precedence than bare `and`)
        disjuncts = self._split_top_conj_disj(tokens, "or")
        if len(disjuncts) > 1:
            return " || ".join(self._paren(self.compile_condition_tokens(part, env, line)) for part in disjuncts)

        # 4. Bare `and`
        conjuncts = self._split_top_conj_disj(tokens, "and")
        if len(conjuncts) > 1:
            conj_env = dict(env)
            conj_env["_in_bool_conj"] = "1"
            return " && ".join(self._paren(self.compile_condition_tokens(part, conj_env, line)) for part in conjuncts)

        return self._compile_atomic_cond(tokens, env, line)

    def _compile_atomic_cond(self, tokens: list[Tok], env: dict[str, str], line: int) -> str:
        # Inside compound `&&` conditions, short-circuit hypotheses are not in scope for `False.elim`,
        # so wrap list-variant projections of a sum-typed field in a total `match ... | _ => false`.
        if env.get("_in_bool_conj") == "1":
            for idx in range(len(tokens) - 2):
                if (
                    tokens[idx].kind == "var"
                    and tokens[idx + 1].kind == "text"
                    and tokens[idx + 1].val.lstrip().startswith("'s")
                    and tokens[idx + 2].kind == "ref"
                ):
                    f_sym = self.registry.resolve_token(tokens[idx + 2], line, required=False)
                    if f_sym is not None and f_sym.field_name:
                        f_type = f_sym.type or f_sym.return_type
                        sum_sym = self.registry.find_sum_type(f_type)
                        if sum_sym is not None and sum_sym.ctors:
                            list_ctor = next((c for c in sum_sym.ctors if c.is_list), None)
                            if list_ctor is not None:
                                obj_e = self._var_expr(tokens[idx].val, env)
                                obj_ty = self._var_type(tokens[idx].val, env)
                                eff_obj = f"({obj_e}.getD default)" if obj_ty.startswith("Option ") else obj_e
                                field_expr = f"{eff_obj}.{f_sym.field_name}"
                                if f"_sum_list_{field_expr}" not in env and idx + 3 < len(tokens):
                                    nxt = tokens[idx + 3]
                                    if nxt.kind == "text" and (nxt.val.lstrip().startswith("[") or nxt.val.lstrip().startswith("'s")):
                                        narrowed_env = dict(env)
                                        narrowed_env.pop("_in_bool_conj", None)
                                        narrowed_env[f"_sum_list_{field_expr}"] = "items"
                                        inner_cond = self._compile_atomic_cond(tokens, narrowed_env, line)
                                        return f"(match {field_expr} with | .{list_ctor.ctor} items => {inner_cond} | _ => false)"
        text = " ".join(token.val.lower() for token in tokens if token.kind in ("text", "ref")).strip(" .")
        text_only = " ".join(token.val.lower() for token in tokens if token.kind == "text").strip(" .")

        # 1. `position` / `pointer` EOF checks
        if ("past the end of" in text or "points past the end" in text) and any(token.kind == "var" for token in tokens):
            var_names = [token.val for token in tokens if token.kind == "var"]
            pos_expr = self._var_expr(var_names[0], env)
            seq_expr = self._var_expr(var_names[1], env) if len(var_names) > 1 else self._cs(env)
            seq_type = self._var_type(var_names[1], env) if len(var_names) > 1 else ""
            if seq_type == "String" or is_string_like_type(seq_type, env):
                len_expr = f"{to_chars_expr(seq_expr, seq_type, env)}.length"
            elif seq_like_elem_type(seq_type, self.registry) is not None:
                len_expr = f"(Bikeshed2Lean.SeqLike.toList {seq_expr}).length"
            else:
                len_expr = f"{seq_expr}.length"
            negated = "not" in text or "doesn't" in text or "does not" in text
            return f"({pos_expr} < {len_expr})" if negated else f"({pos_expr} ≥ {len_expr})"

        # 2. `<var> meets the condition <condVar>`
        if "meets the condition" in text:
            var_names = [token.val for token in tokens if token.kind == "var"]
            if len(var_names) >= 3:
                pos_expr = self._var_expr(var_names[0], env)
                seq_expr = self._var_expr(var_names[1], env)
                seq_type = self._var_type(var_names[1], env)
                cond_expr = self._var_expr(var_names[2], env)
                list_expr = to_chars_expr(seq_expr, seq_type, env)
                return f"({cond_expr} ({list_expr}[{pos_expr}]!))"
            if len(var_names) == 2:
                return f"({self._var_expr(var_names[1], env)} {self._var_expr(var_names[0], env)})"

        # 3. `is given` / `is not given`
        if re.search(r"\bis\s+not\s+given\b", text):
            v = next((token.val for token in tokens if token.kind == "var"), None)
            if v:
                return f"{self._var_expr(v, env)}.isNone"
        if re.search(r"\bis\s+given\b", text):
            v = next((token.val for token in tokens if token.kind == "var"), None)
            if v:
                return f"{self._var_expr(v, env)}.isSome"

        # 4. `is empty` / `is not empty`
        if re.search(r"\bis\s+not\s+empty\b", text):
            lhs_tokens = self._tokens_before_regex(tokens, r"\bis\s+not\s+empty\b")
            lhs = self.compile_expr(lhs_tokens, env, line)
            return self._emit_is_empty(lhs, lhs_tokens, env, negate=True)
        if re.search(r"\bis\s+empty\b", text):
            lhs_tokens = self._tokens_before_regex(tokens, r"\bis\s+empty\b")
            lhs = self.compile_expr(lhs_tokens, env, line)
            return self._emit_is_empty(lhs, lhs_tokens, env, negate=False)

        # 5. `<A> [does not] contain[s] ...`
        if re.search(r"\bcontains?\b", text):
            return self._compile_contains(tokens, env, line)

        # 6. `<A> [does not] start[s] with ...` / `end[s] with ...`
        # Skip if the matching token is itself a 1-arg predicate `<ref>` (e.g. `<a>start with a ...</a>`), handled in Step 9.
        if re.search(r"\bstarts?\s+with\b", text):
            if not self._is_unary_pred_ref_matching(tokens, r"\bstarts?\s+with\b", line):
                return self._compile_starts_or_ends(tokens, env, line, is_start=True)
        if re.search(r"\bends?\s+with\b", text):
            if not self._is_unary_pred_ref_matching(tokens, r"\bends?\s+with\b", line):
                return self._compile_starts_or_ends(tokens, env, line, is_start=False)

        # 7. `<obj> [does not] have/has a[n] [non-null|null] <field-or-pred-ref>`
        if re.search(r"\b(?:has|have)\b", text_only):
            negated = bool(re.search(r"\b(?:does\s+not\s+have|do\s+not\s+have|not\s+have)\b", text))
            lhs_tokens = self._tokens_before_regex(tokens, r"\b(?:does\s+not\s+have|do\s+not\s+have|has|have)\b")
            rhs_after = self._tokens_after_regex(tokens, r"\b(?:does\s+not\s+have|do\s+not\s+have|has|have)\b")
            rhs_after_text = " ".join(x.val.lower() for x in rhs_after if x.kind == "text")
            for token in rhs_after:
                if token.kind == "ref":
                    ref_symbol = self.registry.resolve_token(token, line, required=False)
                    if ref_symbol is None:
                        continue
                    if ref_symbol.field_name and ("non-null" in rhs_after_text or re.search(r"\bnull\b", rhs_after_text)):
                        lhs = self._unwrap_option_if_struct(self.compile_expr(lhs_tokens, env, line), lhs_tokens, env, line)
                        is_nonnull = "non-null" in rhs_after_text
                        if negated:
                            is_nonnull = not is_nonnull
                        return f"({lhs}.{ref_symbol.field_name}.isSome)" if is_nonnull else f"({lhs}.{ref_symbol.field_name}.isNone)"
                    if ref_symbol.kind in ("predicate", "algorithm") and ref_symbol.return_type == "Bool":
                        lhs = self.compile_expr(lhs_tokens, env, line)
                        lhs = self._coerce_arg_for_param(lhs, lhs_tokens, ref_symbol, env, line)
                        call = f"{self._function_name_for(ref_symbol)} {lhs}"
                        return f"!({call})" if negated else call

        # 8. `running <algo-ref> on/with <args> returns true/false` or `parsing <arg> as <algo-ref> does not return failure`
        if re.search(r"\b(?:does\s+not\s+)?returns?\s+(?:true|false|failure)\b", text):
            return_match = re.search(r"\b(?:does\s+not\s+)?returns?\s+(true|false|failure)\b", text)
            if return_match:
                negated = "does not" in return_match.group(0)
                want = return_match.group(1)
                lhs_tokens = self._tokens_before_regex(tokens, r"\b(?:does\s+not\s+)?returns?\s+(?:true|false|failure)\b")
                call_expr = self.compile_expr(lhs_tokens, env, line)
                if want == "failure":
                    return f"({call_expr}.isSome)" if negated else f"({call_expr}.isNone)"
                if want == "false":
                    negated = not negated
                return f"!({call_expr})" if negated else call_expr

        # 9. `<lhs> <predicate-ref> [<rhs>]`
        for idx, token in enumerate(tokens):
            if token.kind == "ref":
                ref_symbol = self.registry.resolve_token(token, line, required=False)
                if ref_symbol is not None and ref_symbol.kind in ("predicate", "alias", "algorithm") and ref_symbol.return_type == "Bool":
                    context_names = {context_param.name for context_param in ref_symbol.context_params}
                    explicit_param_list = [param for param in ref_symbol.params if not param.implicit and not param.instance and not is_proof_param(param) and param.name not in context_names]
                    proof_params = [param for param in ref_symbol.params if not param.implicit and not param.instance and is_proof_param(param)]
                    context_args = [env[context_param.name] for context_param in ref_symbol.context_params if context_param.name in env]
                    context_prefix = (" ".join(context_args) + " ") if context_args else ""
                    if len(explicit_param_list) == 1 and idx == len(tokens) - 1:
                        lhs_tokens = list(tokens[:idx])
                        # Defer `X is A or <pred>` / `X is neither A nor <pred>` to `_compile_is_comparison`
                        if lhs_tokens and lhs_tokens[-1].kind == "text" and re.search(r"(?:\bor|\bnor|\band|,)\s*$", lhs_tokens[-1].val, flags=re.I):
                            continue
                        symbol_already_negated = bool(ref_symbol.link_texts and re.search(r"\b(?:not|cannot|never)\b", ref_symbol.link_texts[0], flags=re.I))
                        negated = (not symbol_already_negated) and bool(re.search(r"\b(?:does\s+not|do\s+not|is\s+not|are\s+not)\b", token.val, flags=re.I))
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
                            lhs = self.compile_expr(lhs_tokens, env, line)
                            lhs_type = self._infer_tokens_type(lhs_tokens, env, line)
                            param_type = explicit_param_list[0].type
                            if lhs_type == "Option Char" and param_type == "Char":
                                call = f"(match {lhs} with | some char => {self._function_name_for(ref_symbol)} {context_prefix}char | none => false)"
                                return f"!{call}" if negated else call
                            lhs = self._coerce_arg_for_param(lhs, lhs_tokens, ref_symbol, env, line)
                            lhs = self._maybe_refine_arg(lhs, lhs_type, ref_symbol, env)
                            proof_args = [
                                self.synthesize_call_proof_arg(param_part.type, {explicit_param_list[0].name: lhs}, {explicit_param_list[0].name: lhs_type}, env)
                                for param_part in proof_params
                            ]
                            tail_part = (" " + " ".join(proof_args)) if proof_args else ""
                            call = f"{self._function_name_for(ref_symbol)} {context_prefix}{lhs}{tail_part}"
                            return f"!({call})" if negated else call
                    required_explicit_params = [param for param in explicit_param_list if param.default is None and not param.optional]
                    if len(required_explicit_params) <= 2 <= len(explicit_param_list) and 0 < idx < len(tokens) - 1:
                        lhs_tokens = list(tokens[:idx])
                        rhs_tokens = list(tokens[idx + 1 :])
                        # Defer `is ... <pred> [match] for ...` to `_compile_is_comparison` (handles `or`-lists and multiple targets)
                        if rhs_tokens and rhs_tokens[0].kind == "text" and (
                            re.match(r"^match\s+for\b", rhs_tokens[0].val.strip(), flags=re.I)
                            or (re.search(r"\bmatch$", token.val.strip(), flags=re.I) and re.match(r"^for\b", rhs_tokens[0].val.strip(), flags=re.I))
                        ):
                            continue
                        negated = bool(re.search(r"\b(?:does\s+not|do\s+not|is\s+not)\b", token.val, flags=re.I))
                        if lhs_tokens and lhs_tokens[-1].kind == "text":
                            negated_match = re.search(r"\b(?:is\s+not(?:\s+(?:an?|the))?|does\s+not|not)\s*$", lhs_tokens[-1].val, flags=re.I)
                            if negated_match:
                                negated = True
                                remaining = lhs_tokens[-1].val[: negated_match.start()].strip()
                                lhs_tokens = lhs_tokens[:-1] + ([Tok("text", remaining)] if remaining else [])
                            else:
                                remaining = re.sub(r"\bis(?:\s+(?:an?|the))?\s*$", "", lhs_tokens[-1].val, flags=re.I).strip()
                                lhs_tokens = lhs_tokens[:-1] + ([Tok("text", remaining)] if remaining else [])
                        if rhs_tokens and rhs_tokens[0].kind == "text":
                            remaining = re.sub(r"^(?:of|for|to|than)(?:\s+|$)", "", rhs_tokens[0].val, flags=re.I).strip()
                            rhs_tokens = ([Tok("text", remaining)] if remaining else []) + rhs_tokens[1:]
                        if lhs_tokens and rhs_tokens:
                            lhs = self.compile_expr(lhs_tokens, env, line)
                            rhs = self.compile_expr(rhs_tokens, env, line)
                            lhs_type_retry = self._infer_tokens_type(lhs_tokens, env, line)
                            rhs_type_retry = self._infer_tokens_type(rhs_tokens, env, line)
                            lhs, lhs_type_retry = self._coerce_narrowed_string_like(lhs, lhs_type_retry, explicit_param_list[0].type, env)
                            rhs, rhs_type_retry = self._coerce_narrowed_string_like(rhs, rhs_type_retry, explicit_param_list[1].type, env)
                            lhs, lhs_type_retry = self._coerce_seq_like(lhs, lhs_type_retry, explicit_param_list[0].type)
                            rhs, rhs_type_retry = self._coerce_seq_like(rhs, rhs_type_retry, explicit_param_list[1].type)
                            proof_args = [
                                self.synthesize_call_proof_arg(
                                    param_part.type,
                                    {explicit_param_list[0].name: lhs, explicit_param_list[1].name: rhs},
                                    {explicit_param_list[0].name: lhs_type_retry, explicit_param_list[1].name: rhs_type_retry},
                                    env,
                                )
                                for param_part in proof_params
                            ]
                            extra_defs = self._trailing_local_default_args(ref_symbol, 2)
                            tail_parts = extra_defs + proof_args
                            tail_part = (" " + " ".join(tail_parts)) if tail_parts else ""
                            call = f"{self._function_name_for(ref_symbol)} {context_prefix}{lhs} {rhs}{tail_part}"
                            return f"!({call})" if negated else call

        # 10. General `is` / `identical to` / linked `equals` / `is equal to` / `are` comparisons
        has_linked_cmp_ref = any(self._is_generic_cmp_ref(token, line) for token in tokens)
        cmp_scan_text = " ".join(token.val.lower() for token in tokens if token.kind == "text")
        if has_linked_cmp_ref or re.search(r"\b(?:is|are)\b", cmp_scan_text):
            return self._compile_is_comparison(tokens, env, line)

        # 11. Bare boolean expression (e.g. `<var>flag</var>`)
        if len(tokens) == 1 and tokens[0].kind == "var":
            return self._var_expr(tokens[0].val, env)

        raise CompileError(f"Unrecognized boolean condition: {tokens_to_str(tokens)}", source=self.source, line=line)

    def _is_generic_cmp_ref(self, token: Tok, line: int) -> bool:
        """Return True if `tok` is a `<ref>` for a generic prose comparison verb (`is`, `identical to`, `equal`, `equals`)."""
        if token.kind != "ref":
            return False
        if not _GENERIC_CMP_RE.match(token.val.strip()):
            return False
        ref_symbol = self.registry.resolve_token(token, line, required=False)
        if ref_symbol is None:
            return True
        if ref_symbol.kind in ("predicate", "alias", "algorithm") and ref_symbol.return_type == "Bool":
            context_names = {context_param.name for context_param in ref_symbol.context_params}
            explicit_param_list = [
                param
                for param in ref_symbol.params
                if not param.implicit and not param.instance and not is_proof_param(param) and param.name not in context_names
            ]
            if explicit_param_list:
                return False
        return ref_symbol.manual is not None or not ref_symbol.params

    def _atom_arg(self, expr: str) -> str:
        s = expr.strip()
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*|(?:0x[0-9a-fA-F]+|\d+)", s):
            return s
        return self._paren(s)

    def _coerce_seq_like(self, expr: str, src_type: str, dst_type: str) -> tuple[str, str]:
        """Coerce between a `List`-backed expression and a nominal `SeqLike` type at explicit call boundaries."""
        if not src_type or not dst_type or src_type == dst_type:
            return expr, src_type
        if seq_like_elem_type(dst_type, self.registry) is not None and list_elem_type(src_type, self.registry) is not None:
            return f"(Bikeshed2Lean.SeqLike.ofList {self._atom_arg(expr)})", dst_type
        if list_elem_type(dst_type, self.registry) is not None and seq_like_elem_type(src_type, self.registry) is not None:
            return f"(Bikeshed2Lean.SeqLike.toList {self._atom_arg(expr)})", dst_type
        return expr, src_type

    def _resolve_converted_target_type(self, after_tokens: list[Tok], line: int) -> str | None:
        """Resolve the target Lean type in `<expr>, converted to a[n] <type-ref-or-phrase>`."""
        for token in after_tokens:
            if token.kind == "ref":
                ref_symbol = self.registry.resolve_token(token, line, required=False)
                if ref_symbol is not None and ref_symbol.kind in ("type", "struct", "enum", "sum"):
                    return self.registry.ref_for_lean(ref_symbol)
        phrase = " ".join(token.val.lower() for token in after_tokens if token.kind in ("text", "ref")).strip(" .,;")
        phrase = re.sub(r"^(?:a|an|the)\s+", "", phrase).strip()
        if not phrase:
            return None
        # Look up matching registered `kind == "type"` symbol by link text (local spec first, then imported specs).
        for spec_key in (self.registry.current_spec, *(spec_name for spec_name, lt in self.registry.by_text if lt == phrase and spec_name != self.registry.current_spec)):
            candidates = self.registry.by_text.get((spec_key, phrase))
            if not candidates:
                continue
            for symbol in candidates:
                if symbol.kind == "type":
                    return self.registry.ref_for_lean(symbol)
        return None

    def _is_unary_pred_ref_matching(self, tokens: list[Tok], pat: str, line: int) -> bool:
        for idx, token in enumerate(tokens):
            if token.kind == "ref" and idx == len(tokens) - 1 and re.search(pat, token.val, flags=re.I):
                ref_symbol = self.registry.resolve_token(token, line, required=False)
                if ref_symbol is not None and ref_symbol.kind in ("predicate", "alias", "algorithm") and ref_symbol.return_type == "Bool":
                    context_names = {context_param.name for context_param in ref_symbol.context_params}
                    explicit_param_list = [param for param in ref_symbol.params if not param.implicit and not param.instance and not is_proof_param(param) and param.name not in context_names]
                    if len(explicit_param_list) == 1:
                        return True
        return False

    def _unwrap_option_if_struct(self, expr: str, tokens: list[Tok], env: dict[str, str], line: int) -> str:
        lean_type = self._infer_tokens_type(tokens, env, line)
        if lean_type.startswith("Option "):
            return f"({expr}.getD default)"
        return expr

    def _coerce_narrowed_string_like(self, expr: str, src_type: str, dst_type: str, env: dict[str, str]) -> tuple[str, str]:
        """Coerce a non-`String` (`StringLike`) expression narrowed via a `value_type == "String"` guard."""
        if dst_type == "String" and src_type != "String" and env.get(f"_narrowed_vt_{expr}") == "String":
            arg = expr if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", expr) else self._paren(expr)
            return f"(Bikeshed2Lean.StringLike.toString {arg})", "String"
        return expr, src_type

    def _coerce_arg_for_param(self, expr: str, tokens: list[Tok], ref_symbol: Symbol, env: dict[str, str], line: int) -> str:
        context_names = {context_param.name for context_param in ref_symbol.context_params}
        explicit_param_list = [param for param in ref_symbol.params if not param.implicit and not param.instance and not is_proof_param(param) and param.name not in context_names]
        if not explicit_param_list:
            return expr
        want = explicit_param_list[0].type
        got = self._infer_tokens_type(tokens, env, line)
        if got.startswith("Option ") and want and not want.startswith("Option "):
            if want == "Char":
                return f"({expr}.getD '\\x00')"
            if want == "Nat":
                return f"({expr}.getD 0)"
            if want == "String":
                return f"({expr}.getD \"\")"
            return f"({expr}.getD default)"
        got_wrap = self.registry.find_wrapper_type(got)
        if got_wrap is not None and got_wrap.refined_base and want:
            if want.split(".")[-1] == got_wrap.refined_base.split(".")[-1]:
                return f"{expr}.val"
            if want == "String":
                return f"{expr}.val.val" if self.registry.find_refined_type(got_wrap.refined_base) is not None else f"{expr}.val"
        got_ref = self.registry.find_refined_type(got)
        if got_ref is not None and (got_ref.refined_base or "String") == "String" and want == "String":
            return f"({expr}).val"
        coerced, got = self._coerce_narrowed_string_like(expr, got, want, env)
        coerced, _ = self._coerce_seq_like(coerced, got, want)
        return coerced

    def _emit_is_empty(self, expr: str, lhs_tokens: list[Tok], env: dict[str, str], *, negate: bool) -> str:
        lean_type = self._infer_tokens_type(lhs_tokens, env, 0)
        if lean_type == "String":
            return f"({expr} != \"\")" if negate else f"({expr} == \"\")"
        ref_symbol = self.registry.find_refined_type(lean_type)
        if ref_symbol is not None and (ref_symbol.refined_base or "String") == "String":
            return f"({expr}.val != \"\")" if negate else f"({expr}.val == \"\")"
        wrap_symbol = self.registry.find_wrapper_type(lean_type)
        if wrap_symbol is not None and wrap_symbol.refined_base:
            if self.registry.find_refined_type(wrap_symbol.refined_base) is not None:
                return f"({expr}.val.val != \"\")" if negate else f"({expr}.val.val == \"\")"
            if wrap_symbol.refined_base == "String":
                return f"({expr}.val != \"\")" if negate else f"({expr}.val == \"\")"
        sum_symbol = self.registry.find_sum_type(lean_type)
        if sum_symbol is not None:
            projection = self.project_sum_list(sum_symbol, expr, env)
            return f"(!({projection}.isEmpty))" if negate else f"({projection}.isEmpty)"
        if seq_like_elem_type(lean_type, self.registry) is not None:
            lst = f"(Bikeshed2Lean.SeqLike.toList {self._atom_arg(expr)})"
            return f"(!({lst}.isEmpty))" if negate else f"({lst}.isEmpty)"
        return f"(!({expr}.isEmpty))" if negate else f"({expr}.isEmpty)"

    def impossible_sum_branch_proof(self, sum_symbol: Symbol, expr: str, env: dict[str, str]) -> str:
        """Synthesize a spec-agnostic proof term discharging an unreachable sum-type match arm."""
        # Collect struct predicates and transitive invariant deps separately so `first | ...` avoids unused simp args.
        pred_defs: list[str] = []
        invariant_roots: list[str] = []
        active_hints = " ".join(
            str(v)
            for k, v in env.items()
            if k.startswith("_sum_") or k.startswith("_proof_") or k == "_known_sum_preds"
        )
        for symbol in self.registry.local_symbols.values():
            if symbol.kind == "struct" and symbol.fields and any(field.type.split(".")[-1] == sum_symbol.local_name for field in symbol.fields):
                if symbol.invariant_fn and symbol.invariant_fn not in invariant_roots:
                    invariant_roots.append(symbol.invariant_fn)
                for pred_symbol in self.registry.local_symbols.values():
                    if pred_symbol.kind in ("predicate", "alias") and pred_symbol.local_name not in pred_defs:
                        if any(param.type.split(".")[-1] == symbol.local_name for param in pred_symbol.params):
                            if not active_hints or pred_symbol.local_name in active_hints:
                                pred_defs.append(pred_symbol.local_name)
        sum_only_invariant_defs = (
            self.registry.collect_focused_invariant_deps(invariant_roots, [sum_symbol.local_name])
            if invariant_roots
            else []
        )
        focused_invariant_defs = (
            self.registry.collect_focused_invariant_deps(invariant_roots, [sum_symbol.local_name] + pred_defs)
            if invariant_roots
            else []
        )
        invariant_defs = self.registry.collect_transitive_pred_deps(invariant_roots) if invariant_roots else []
        # Try bare `simp_all +zetaDelta` first, then struct predicates (with `dup_prop_hyps`), then narrowly focused
        # invariant deps, then broader tiers so `linter.unusedSimpArgs` never triggers.
        arms: list[str] = ["(simp_all +zetaDelta; done)"]
        if pred_defs or invariant_defs:
            arms.append("(dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done)")
        if pred_defs:
            arms.append(f"(simp_all +zetaDelta [{', '.join(pred_defs)}]; done)")
            arms.append(
                f"(dup_prop_hyps; (try simp +zetaDelta [{', '.join(pred_defs)}] at *); simp_all +zetaDelta; done)"
            )
        invariant_tiers: list[list[str]] = []
        for cand_tier in (sum_only_invariant_defs, focused_invariant_defs, invariant_defs):
            if cand_tier and cand_tier not in invariant_tiers:
                invariant_tiers.append(cand_tier)
        for tier in invariant_tiers:
            # Run `dup_prop_hyps` first so forward-depended hypotheses (e.g. `_h_ro_inv_<param>` locked by a later `if`)
            # are duplicated before `simp` runs, avoiding ghost `linter.unusedSimpArgs` from failed non-dup arms.
            arms.append(
                f"(dup_prop_hyps; (try simp +zetaDelta [{', '.join(tier)}] at *); simp_all +zetaDelta; done)"
            )
            combined = pred_defs + [defn for defn in tier if defn not in pred_defs]
            if pred_defs and len(combined) > max(len(pred_defs), len(tier)):
                arms.append(
                    f"(dup_prop_hyps; (try simp +zetaDelta [{', '.join(combined)}] at *); simp_all +zetaDelta; done)"
                )
        close_tac = f"first | {' | '.join(arms)}" if len(arms) > 1 else "simp_all +zetaDelta"
        opt_match = re.search(r"\(([A-Za-z_][A-Za-z0-9_']*)\.getD\s+default\)", expr)
        if opt_match:
            opt_v = opt_match.group(1)
            none_close = "(first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done))"
            return (
                f"False.elim (by cases {opt_v} with "
                f"| none => {none_close} "
                f"| some value => {close_tac})"
            )
        return f"False.elim (by {close_tac})"

    def project_sum_list(self, sum_symbol: Symbol, expr: str, env: dict[str, str]) -> str:
        """Project a sum-typed expression `expr : sum_sym` to its `is_list` payload with zero dummy fallback."""
        narrowed = env.get(f"_sum_list_{expr}")
        if narrowed:
            return narrowed
        ctors = sum_symbol.ctors or []
        list_ctor = next((ctor for ctor in ctors if ctor.is_list), None)
        if list_ctor is None:
            return expr
        arms = [f"| .{list_ctor.ctor} items => items"]
        proof = self.impossible_sum_branch_proof(sum_symbol, expr, env)
        for ctor in ctors:
            if ctor.ctor == list_ctor.ctor:
                continue
            pat = f".{ctor.ctor} _" if ctor.payload_type else f".{ctor.ctor}"
            arms.append(f"| {pat} => {proof}")
        return f"(match caseProof : {expr} with {' '.join(arms)})"

    def _compile_contains(self, tokens: list[Tok], env: dict[str, str], line: int) -> str:
        # Only inspect negation UP TO AND INCLUDING the `contains?` verb (NOT inside RHS predicates like `that is not`)!
        before_verb = self._tokens_before_regex(tokens, r"\bcontains?\b")
        lhs_tokens = self._tokens_before_regex(tokens, r"\b(?:does\s+not\s+|do\s+not\s+)?contains?\b")
        rhs_tokens = self._tokens_after_regex(tokens, r"\bcontains?\b")
        verb_token = next((token for token in tokens if token.kind == "ref" and re.search(r"\bcontains?\b", token.val, flags=re.I)), None)
        negated = any(
            token.kind in ("text", "ref") and re.search(r"\b(?:does\s+not|do\s+not|not)\b", token.val, flags=re.I)
            for token in (before_verb + ([verb_token] if verb_token is not None else []))
        )
        if lhs_tokens and lhs_tokens[-1].kind == "text":
            cleaned = re.sub(r"\b(?:does\s+not|do\s+not|not)\s*$", "", lhs_tokens[-1].val, flags=re.I).strip()
            if cleaned:
                lhs_tokens[-1] = Tok("text", cleaned)
            else:
                lhs_tokens.pop()
        lhs = self.compile_expr(lhs_tokens, env, line)
        lhs_type = self._infer_tokens_type(lhs_tokens, env, line)
        if lhs_type == "Option String":
            lhs = f"({lhs}.getD \"\")"
            lhs_type = "String"
        lhs_ref = self.registry.find_refined_type(lhs_type)
        lhs_wrap = self.registry.find_wrapper_type(lhs_type)
        if lhs_type == "String" or (lhs_ref is not None and (lhs_ref.refined_base or "String") == "String"):
            list_lhs = f"{lhs}.toList"
        elif lhs_wrap is not None:
            list_lhs = f"{lhs}.val.toList"
        else:
            list_lhs = lhs
        rhs_text = " ".join(token.val.lower() for token in rhs_tokens if token.kind == "text")
        rhs_full = " ".join(token.val.lower() for token in rhs_tokens if token.kind in ("text", "ref"))

        # `contains at least <N> code points/bytes/items`
        atleast_match = re.search(r"\bat\s+least\s+(one|two|three|four|five|\d+)\s+(?:code\s+points?|bytes?|items?)\b", rhs_full)
        if atleast_match:
            n_raw = atleast_match.group(1)
            n_val = WORD_NUMS[n_raw] if n_raw in WORD_NUMS else int(n_raw)
            inner = f"{list_lhs}.length ≥ {n_val}"
            return f"!({inner})" if negated else f"({inner})"

        # `contains a U+XXXX and the two code points following it are not <set>`
        if "following it are not" in rhs_text:
            code_points = [token for token in rhs_tokens if token.kind == "cp"]
            refs = [token for token in rhs_tokens if token.kind == "ref"]
            predicate_symbol = None
            for ref_token in refs:
                resolved_symbol = self.registry.resolve_token(ref_token, line, required=False)
                if resolved_symbol is not None and resolved_symbol.kind in ("set", "predicate"):
                    predicate_symbol = resolved_symbol
                    break
            if code_points and predicate_symbol is not None:
                marker = lean_char(int(code_points[0].meta["int"]))
                res = f"Bikeshed2Lean.hasFollowingPairViolation {marker} {self._function_name_for(predicate_symbol)} {list_lhs}"
                return f"!({res})" if negated else res

        # `contains a code point that is not a radix-<R> digit`
        if "radix-" in rhs_text and "not" in rhs_text:
            rhs_vars = [token.val for token in rhs_tokens if token.kind == "var"]
            rhs_expr = self._var_expr(rhs_vars[0], env) if rhs_vars else "10"
            inner = f"{list_lhs}.any (fun char => !(Bikeshed2Lean.isRadixDigit {rhs_expr} char))"
            return f"!({inner})" if negated else f"({inner})"

        # `contains a code point that is not a <set> [and not U+XXXX]` / `that is neither <A> nor <B>`
        if re.search(r"\bthat\s+is\s+(?:not|neither)\b", rhs_text):
            conds: list[str] = []
            for token in rhs_tokens:
                if token.kind == "ref":
                    resolved_symbol = self.registry.resolve_token(token, line, required=False)
                    if resolved_symbol is not None and resolved_symbol.kind in ("set", "predicate"):
                        conds.append(f"!({self._function_name_for(resolved_symbol)} char)")
                elif token.kind == "cp":
                    conds.append(f"char != {lean_char(int(token.meta['int']))}")
            if conds:
                inner = f"{list_lhs}.any (fun char => {' && '.join(conds)})"
                return f"!({inner})" if negated else f"({inner})"

        # `contains any leading or trailing <set-ref>`
        if "leading or trailing" in rhs_text:
            first_ref = next((token for token in rhs_tokens if token.kind == "ref"), None)
            if first_ref is not None:
                pred_symbol = self.registry.resolve_token(first_ref, line, required=True)
                assert pred_symbol is not None
                res = f"Bikeshed2Lean.hasLeadingOrTrailing {self._function_name_for(pred_symbol)} {list_lhs}"
                return f"!({res})" if negated else res

        # `contains only <set-ref>`
        if "only" in rhs_text:
            first_ref = next((token for token in rhs_tokens if token.kind == "ref"), None)
            if first_ref is not None:
                pred_symbol = self.registry.resolve_token(first_ref, line, required=True)
                assert pred_symbol is not None
                inner = f"{list_lhs}.all {self._function_name_for(pred_symbol)}"
                return f"!({inner})" if negated else f"({inner})"

        # `contains a <escaped-unit-ref>` or `contains any <set-ref>`
        refs = [token for token in rhs_tokens if token.kind == "ref"]
        if len(refs) == 1 and not any(token.kind in ("var", "code", "cp", "byte") for token in rhs_tokens):
            ref_symbol = self.registry.resolve_token(refs[0], line, required=True)
            assert ref_symbol is not None
            if ref_symbol.kind == "unit":
                fn = self._function_name_for(ref_symbol)
                res = f"{fn} {lhs}" if lhs_type == "String" else f"{ref_symbol.list_helper or fn} {list_lhs}"
                return f"!({res})" if negated else res
            if ref_symbol.kind == "set":
                inner = f"{list_lhs}.any {self._function_name_for(ref_symbol)}"
                return f"!({inner})" if negated else f"({inner})"

        # General membership: `list.contains item` (or `map.any (·.1 == key)` for pair lists)
        rhs = self.compile_expr(rhs_tokens, env, line)
        if re.search(r"List\s*\([^)]*×", lhs_type) or lhs_type.endswith("Map") or "Map " in lhs_type:
            inner = f"{lhs}.any (fun entry => entry.1 == {rhs})"
        else:
            inner = f"{list_lhs}.contains {rhs}"
        return f"!({inner})" if negated else f"({inner})"

    def _compile_starts_or_ends(self, tokens: list[Tok], env: dict[str, str], line: int, *, is_start: bool) -> str:
        keyword = "starts?" if is_start else "ends?"
        before_verb = self._tokens_before_regex(tokens, rf"\b{keyword}\s+with\b")
        lhs_tokens = self._tokens_before_regex(tokens, rf"\b(?:does\s+not\s+|do\s+not\s+)?{keyword}\s+with\b")
        rhs_tokens = self._tokens_after_regex(tokens, rf"\b{keyword}\s+with\b")
        verb_token = next((token for token in tokens if token.kind == "ref" and re.search(rf"\b{keyword}\s+with\b", token.val, flags=re.I)), None)
        negated = any(
            token.kind in ("text", "ref") and re.search(r"\b(?:does\s+not|do\s+not|not)\b", token.val, flags=re.I)
            for token in (before_verb + ([verb_token] if verb_token is not None else []))
        )
        if lhs_tokens and lhs_tokens[-1].kind == "text":
            cleaned = re.sub(r"\b(?:does\s+not|do\s+not|not)\s*$", "", lhs_tokens[-1].val, flags=re.I).strip()
            if cleaned:
                lhs_tokens[-1] = Tok("text", cleaned)
            else:
                lhs_tokens.pop()
        lhs = self.compile_expr(lhs_tokens, env, line)
        lhs_type = self._infer_tokens_type(lhs_tokens, env, line)
        rhs_text = " ".join(token.val.lower() for token in rhs_tokens if token.kind == "text").strip()

        # `remaining starts with two <set-ref>`
        if is_start and re.search(r"\btwo\b", rhs_text):
            first_ref = next((token for token in rhs_tokens if token.kind == "ref"), None)
            if first_ref is not None:
                pred_symbol = self.registry.resolve_token(first_ref, line, required=True)
                assert pred_symbol is not None
                list_lhs = f"{lhs}.toList" if lhs_type == "String" else lhs
                res = f"Bikeshed2Lean.startsWithTwo {self._function_name_for(pred_symbol)} {list_lhs}"
                return f"!({res})" if negated else res

        # Support `starts with A or B`
        alternatives = self._split_value_or_list(rhs_tokens)
        parts: list[str] = []
        for alt in alternatives:
            # Strip leading article (`an U+002F`)
            arg_clean = list(alt)
            while arg_clean and arg_clean[0].kind == "text":
                char = re.sub(r"^(?:an?|the)(?:\s+|$)", "", arg_clean[0].val, flags=re.I).strip()
                if char != arg_clean[0].val:
                    if char:
                        arg_clean[0] = Tok("text", char)
                    else:
                        arg_clean.pop(0)
                else:
                    break
            if lhs_type == "List Char" and is_start:
                if len(arg_clean) == 1 and arg_clean[0].kind == "cp":
                    parts.append(f"({lhs}.head? == some {lean_char(int(arg_clean[0].meta['int']))})")
                elif len(arg_clean) == 1 and arg_clean[0].kind == "code":
                    parts.append(f"((({lean_str(arg_clean[0].val)} : String).toList).isPrefixOf {lhs})")
                else:
                    arg_expr = self.compile_expr(arg_clean, env, line)
                    parts.append(f"(({arg_expr}.toList).isPrefixOf {lhs})")
            else:
                if len(arg_clean) == 1 and arg_clean[0].kind == "cp":
                    lit = lean_str(chr(int(arg_clean[0].meta["int"])))
                elif len(arg_clean) == 1 and arg_clean[0].kind == "code":
                    lit = lean_str(arg_clean[0].val)
                else:
                    lit = self.compile_expr(arg_clean, env, line)
                method = "startsWith" if is_start else "endsWith"
                parts.append(f"({lhs}.{method} {lit})")
        if len(parts) == 1:
            inner = parts[0]
            return f"!{inner}" if negated else inner
        if negated:
            return " && ".join(f"!{part}" for part in parts)
        return " || ".join(parts)

    def _coalesce_comparison_tokens(self, tokens: list[Tok], line: int) -> list[Tok]:
        """Turn linked generic comparison `<ref>` tokens into canonical text and merge adjacent text tokens."""
        out: list[Tok] = []
        for token in tokens:
            if self._is_generic_cmp_ref(token, line):
                val_low = token.val.strip().lower()
                if val_low == "equals":
                    new_token = Tok("text", "is equal to")
                elif val_low == "equal" and out and out[-1].kind == "text" and re.search(r"\b(?:does|do)\s+not\s*$", out[-1].val, flags=re.I):
                    out[-1] = Tok("text", re.sub(r"\b(?:does|do)\s+not\s*$", "is not equal to", out[-1].val, flags=re.I))
                    continue
                elif val_low in ("does not equal", "do not equal"):
                    new_token = Tok("text", "is not equal to")
                else:
                    new_token = Tok("text", token.val)
            else:
                new_token = token
            if new_token.kind == "text" and out and out[-1].kind == "text":
                separator = " " if (out[-1].val and new_token.val and not out[-1].val[-1].isspace() and not new_token.val[0].isspace()) else ""
                out[-1] = Tok("text", out[-1].val + separator + new_token.val)
            else:
                out.append(new_token)
        return out

    @staticmethod
    def _emit_cmp(lhs_cmp: str, rhs_cmp: str, *, negated: bool, is_equality: bool) -> str:
        if is_equality:
            op = "!=" if negated else "=="
            return f"({lhs_cmp} {op} {rhs_cmp})"
        ident_expr = f"(Bikeshed2Lean.isIdentical ({lhs_cmp}) ({rhs_cmp}))"
        return f"!{ident_expr}" if negated else ident_expr

    def _compile_is_comparison(self, tokens: list[Tok], env: dict[str, str], line: int) -> str:
        tokens = self._coalesce_comparison_tokens(tokens, line)

        # Find the first top-level comparison verb (`is`, `identical to`, `is equal to`, `are`, etc.)
        verb_idx: int | None = None
        verb_match: re.Match[str] | None = None
        verb_pat = re.compile(
            r"\b(?:is\s+greater\s+than\s+or\s+equal\s+to|"
            r"is\s+less\s+than\s+or\s+equal\s+to|is\s+greater\s+than|is\s+less\s+than|"
            r"is\s+not\s+equal\s+to|is\s+equal\s+to|are\s+not\s+equal\s+to|are\s+equal\s+to|"
            r"is\s+not\s+identical\s+to|is\s+identical\s+to|are\s+not\s+identical\s+to|are\s+identical\s+to|"
            r"are\s+not\s+in\s+the\s+ranges|are\s+in\s+the\s+ranges|"
            r"is\s+not\s+in\s+the\s+range|is\s+in\s+the\s+range|"
            r"is\s+not|is|are\s+not|are)\b",
            re.I,
        )
        for idx, token in enumerate(tokens):
            if token.kind == "text":
                match = verb_pat.search(token.val)
                if match:
                    verb_idx = idx
                    verb_match = match
                    break
        if verb_idx is None or verb_match is None:
            raise CompileError(f"Expected comparison verb in: {tokens_to_str(tokens)}", source=self.source, line=line)

        token_val = tokens[verb_idx]
        pre = token_val.val[: verb_match.start()].strip()
        post = token_val.val[verb_match.end() :].strip()
        lhs_tokens = tokens[:verb_idx] + ([Tok("text", pre)] if pre else [])
        rhs_tokens = ([Tok("text", post)] if post else []) + tokens[verb_idx + 1 :]
        verb = clean_whitespace_lower(verb_match.group(0))
        if verb == "is not" and rhs_tokens and rhs_tokens[0].kind == "text" and re.match(r"^greater\s+than\s+or\s+equal\s+to\b", rhs_tokens[0].val, flags=re.I):
            raise CompileError(
                f"Disallowed negated inequality `is not greater than or equal to`; use `is less than`: {tokens_to_str(tokens)}",
                source=self.source,
                line=line,
            )

        # Special LHS: `any [but the last] item in <list> is <ineq/eq> <rhs>`
        lhs_full = " ".join(token.val.lower() for token in lhs_tokens if token.kind in ("text", "ref")).strip()
        if re.match(r"^any\s+(?:but\s+the\s+last\s+)?item\s+in\b", lhs_full):
            var_names = [token.val for token in lhs_tokens if token.kind == "var"]
            if var_names:
                seq_expr = self._var_expr(var_names[-1], env)
                subject_type = self._var_type(var_names[-1], env)
                sl_el = seq_like_elem_type(subject_type, self.registry)
                if sl_el is not None:
                    seq_expr = f"(Bikeshed2Lean.SeqLike.toList {self._atom_arg(seq_expr)})"
                if "but the last" in lhs_full:
                    seq_expr = f"({seq_expr}.dropLast)"
                sub_env = dict(env)
                sub_env["item"] = "item"
                if sl_el is not None:
                    sub_env["_ty_item"] = sl_el
                elif subject_type.startswith("List "):
                    sub_env["_ty_item"] = subject_type[5:].strip()
                item_cond = self._compile_single_is("item", [Tok("var", "item")], verb, rhs_tokens, sub_env, line)
                return f"({seq_expr}.any (fun item => {item_cond}))"

        lhs_expr = self.compile_expr(lhs_tokens, env, line)

        # Factored `X is neither A nor B`
        if verb in ("is", "are") and rhs_tokens and rhs_tokens[0].kind == "text" and re.match(r"^neither(?:\s|$)", rhs_tokens[0].val, flags=re.I):
            rhs_rest = [Tok(token.kind, token.val, dict(token.meta)) for token in rhs_tokens]
            rhs_rest[0].val = re.sub(r"^neither(?:\s+|$)", "", rhs_rest[0].val, flags=re.I).strip()
            if not rhs_rest[0].val:
                rhs_rest.pop(0)
            a_tokens = self._tokens_before_regex(rhs_rest, r"\bnor\b")
            b_tokens = self._tokens_after_regex(rhs_rest, r"\bnor\b")
            if a_tokens and b_tokens:
                cond_a = self._compile_single_is(lhs_expr, lhs_tokens, "is not", a_tokens, env, line)
                cond_b = self._compile_single_is(lhs_expr, lhs_tokens, "is not", b_tokens, env, line)
                return f"{self._paren(cond_a)} && {self._paren(cond_b)}"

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
        ):
            alternatives = self._split_value_or_list(rhs_tokens)
            if len(alternatives) > 1:
                is_eq_v = "equal" in verb
                negated_val = "is not equal to" if is_eq_v else "is not"
                pos_v = "is equal to" if is_eq_v else "is"
                if "not" in verb:
                    return " && ".join(self._paren(self._compile_single_is(lhs_expr, lhs_tokens, negated_val, alt, env, line)) for alt in alternatives)
                return " || ".join(self._paren(self._compile_single_is(lhs_expr, lhs_tokens, pos_v, alt, env, line)) for alt in alternatives)

        return self._compile_single_is(lhs_expr, lhs_tokens, verb, rhs_tokens, env, line)

    @staticmethod
    def _split_value_or_list(tokens: list[Tok]) -> list[list[Tok]]:
        # Strip leading `either `
        tokens = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
        if tokens and tokens[0].kind == "text":
            cleaned = re.sub(r"^either(?:\s+|$)", "", tokens[0].val, flags=re.I).strip()
            if cleaned != tokens[0].val:
                if cleaned:
                    tokens[0].val = cleaned
                else:
                    tokens.pop(0)
        text = " ".join(token.val.lower() for token in tokens if token.kind == "text")
        if "in the range" in text:
            return [tokens]
        # If `"match for"` appears AFTER an earlier `or` (e.g. `"a" or a case-insensitive match for "b"`),
        # split ONLY before `"match for"` so `"match for a, b, or c"` stays intact as one alternative!
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        seen_match_for = False
        for token in tokens:
            if token.kind == "text" and not seen_match_for:
                member_fn_match = re.search(r"\bmatch\s+for\b", token.val, flags=re.I)
                if member_fn_match:
                    prefix = token.val[: member_fn_match.start()]
                    suffix = token.val[member_fn_match.start() :]
                    segments = re.split(r"(?:,\s*(?:or(?:\s+|$))?|(?:\s+|^)\bor\b(?:\s+|$))", prefix, flags=re.I)
                    for split_idx, segment in enumerate(segments):
                        if split_idx > 0 and cur:
                            parts.append(cur)
                            cur = []
                        if segment.strip():
                            cur.append(Tok("text", segment.strip()))
                    if suffix.strip():
                        cur.append(Tok("text", suffix.strip()))
                    seen_match_for = True
                    continue
                segments = re.split(r"(?:,\s*(?:or(?:\s+|$))?|(?:\s+|^)\bor\b(?:\s+|$))", token.val, flags=re.I)
                for split_idx, segment in enumerate(segments):
                    if split_idx > 0 and cur:
                        parts.append(cur)
                        cur = []
                    if segment.strip():
                        cur.append(Tok("text", segment.strip()))
            else:
                cur.append(token)
        if cur:
            parts.append(cur)
        return [part for part in parts if part]

    def _compile_single_is(
        self,
        lhs_expr: str,
        lhs_tokens: list[Tok],
        verb: str,
        rhs_tokens: list[Tok],
        env: dict[str, str],
        line: int,
    ) -> str:
        negated = "not" in verb
        is_equality = "equal" in verb
        rhs_text = " ".join(token.val.lower() for token in rhs_tokens if token.kind == "text").strip(" .")
        rhs_refs = [token for token in rhs_tokens if token.kind == "ref"]
        lhs_type = self._infer_tokens_type(lhs_tokens, env, line)

        # Numeric inequalities (auto-unwrap `Option Nat` / convert `UIntN` to `Nat` symmetrically)
        if any(k in verb for k in ("greater than", "less than")):
            rhs = self.compile_expr(rhs_tokens, env, line)
            rhs_type = self._infer_tokens_type(rhs_tokens, env, line)
            lhs_is_byte_lit = len(lhs_tokens) == 1 and lhs_tokens[0].kind == "byte"
            rhs_is_byte_lit = len(rhs_tokens) == 1 and rhs_tokens[0].kind == "byte"
            lhs_num = (
                f"({lhs_expr}.getD 0)"
                if lhs_type == "Option Nat"
                else (f"({lhs_expr}.toNat)" if (uint_bound(lhs_type) is not None and not lhs_is_byte_lit) else lhs_expr)
            )
            rhs_num = (
                f"({rhs}.getD 0)"
                if rhs_type == "Option Nat"
                else (f"({rhs}.toNat)" if (uint_bound(rhs_type) is not None and not rhs_is_byte_lit) else rhs)
            )
            if "greater than or equal to" in verb:
                return f"(!({lhs_num} ≥ {rhs_num}))" if negated else f"({lhs_num} ≥ {rhs_num})"
            if "less than or equal to" in verb:
                return f"({lhs_num} ≤ {rhs_num})"
            if "greater than" in verb:
                return f"({lhs_num} > {rhs_num})"
            if "less than" in verb:
                return f"({lhs_num} < {rhs_num})"

        # Range test: `is [not] in the range X to Y, inclusive` (static literals OR dynamic expressions)
        if "in the range" in verb:
            lits = [token for token in rhs_tokens if token.kind in ("cp", "byte")]
            if len(lits) == 2 and not any(token.kind in ("var", "ref") for token in rhs_tokens):
                low, high = int(lits[0].meta["int"]), int(lits[1].meta["int"])
                if lits[0].kind == "byte":
                    cond = f"(0x{low:02X} ≤ {lhs_expr} && {lhs_expr} ≤ 0x{high:02X})"
                else:
                    lhs_nat = char_to_nat_expr(lhs_expr, lhs_type, env)
                    cond = f"(0x{low:04X} ≤ {lhs_nat} && {lhs_nat} ≤ 0x{high:04X})"
                return f"!{cond}" if negated else cond
            lo_tokens = self._tokens_before_regex(rhs_tokens, r"\bto\b")
            hi_tokens = self._tokens_after_regex(rhs_tokens, r"\bto\b")
            if hi_tokens and hi_tokens[-1].kind == "text":
                cleaned = re.sub(r",?\s*\binclusive\b\.?$", "", hi_tokens[-1].val, flags=re.I).strip()
                hi_tokens = hi_tokens[:-1] + ([Tok("text", cleaned)] if cleaned else [])
            if lo_tokens and hi_tokens:
                low_expr = self.compile_expr(lo_tokens, env, line)
                high_expr = self.compile_expr(hi_tokens, env, line)
                lo_type = self._infer_tokens_type(lo_tokens, env, line)
                hi_type = self._infer_tokens_type(hi_tokens, env, line)
                if lhs_type and lhs_type == lo_type == hi_type and (lhs_type in ("Char", "Nat", "Int") or uint_bound(lhs_type) is not None):
                    cond = f"({low_expr} ≤ {lhs_expr} && {lhs_expr} ≤ {high_expr})"
                else:
                    lhs_n = self._coerce_nat_arith_operand(lhs_expr, lhs_tokens, env, line)
                    low_num = self._coerce_nat_arith_operand(low_expr, lo_tokens, env, line)
                    high_num = self._coerce_nat_arith_operand(high_expr, hi_tokens, env, line)
                    cond = f"({low_num} ≤ {lhs_n} && {lhs_n} ≤ {high_num})"
                return f"!{cond}" if negated else cond

        # `null` / `non-null` / `failure` / `failure value` / `the EOF code point`
        if rhs_text in ("null", "failure", "failure value", "a failure value", "nothing") and not rhs_refs:
            return f"({lhs_expr}.isSome)" if negated else f"({lhs_expr}.isNone)"
        if rhs_text == "non-null" and not rhs_refs:
            return f"({lhs_expr}.isNone)" if negated else f"({lhs_expr}.isSome)"
        if "eof code point" in rhs_text or any((ref_token.lt or ref_token.val).lower() == "eof code point" for ref_token in rhs_refs):
            return f"({lhs_expr}.isSome)" if negated else f"({lhs_expr}.isNone)"
        if len(rhs_refs) == 1 and (rhs_refs[0].lt or rhs_refs[0].val).lower() == "failure":
            return f"({lhs_expr}.isSome)" if negated else f"({lhs_expr}.isNone)"
        if len(rhs_refs) == 1 and not any(token.kind in ("var", "code", "cp", "byte") for token in rhs_tokens):
            resolved_symbol_opt = self.registry.resolve_token(rhs_refs[0], line, required=False)
            if resolved_symbol_opt is not None and resolved_symbol_opt.manual == "none" and (lhs_type.startswith("Option ") or not lhs_type):
                return f"({lhs_expr}.isSome)" if negated else f"({lhs_expr}.isNone)"

        # `<lhs> is [not] a[n] <case-insensitive-pred> [match] for <rhs>`
        if rhs_refs and (
            "match for" in rhs_text
            or (re.search(r"\bfor\b", rhs_text) and re.search(r"\bmatch$", rhs_refs[0].val.strip(), flags=re.I))
        ):
            member_symbol = self.registry.resolve_token(rhs_refs[0], line, required=False)
            if member_symbol is not None and member_symbol.kind in ("predicate", "algorithm"):
                after_for = self._tokens_after_regex(rhs_tokens, r"\b(?:match\s+)?for\b")
                targets = self._split_value_or_list(after_for)
                lhs_ref = self.registry.find_refined_type(lhs_type)
                lhs_for_match = lhs_expr
                if lhs_ref is not None and (lhs_ref.refined_base or "String") == "String":
                    member_explicit_params = [param for param in member_symbol.params if not param.implicit and not param.instance]
                    if not member_explicit_params or member_explicit_params[0].type.split(".")[-1] != lhs_ref.refined_type:
                        lhs_for_match = f"{lhs_expr}.val"
                calls = [f"({self._function_name_for(member_symbol)} {lhs_for_match} {self.compile_expr(target, env, line)})" for target in targets]
                if negated:
                    return " && ".join(f"!{call_str}" for call_str in calls)
                return " || ".join(calls)

        # `<lhs> is [not] a[n] <set/predicate/lookup-table/sum-variant/UIntN/enum-ctor>`
        if len(rhs_refs) == 1 and not any(token.kind in ("var", "code", "cp", "byte") for token in rhs_tokens):
            ref_symbol = self.registry.resolve_token(rhs_refs[0], line, required=False)
            if ref_symbol is not None:
                if ref_symbol.kind == "sum" and ref_symbol.member_of and ref_symbol.ctor:
                    parent_sum = self.registry.find_sum_type(ref_symbol.member_of)
                    if parent_sum is None or parent_sum.manual is None:
                        capture_val = ref_symbol.ctor[0].upper() + ref_symbol.ctor[1:]
                        if lhs_type.startswith("Option "):
                            call = f"(match {lhs_expr} with | some _v => {ref_symbol.member_of}.is{capture_val} _v | none => false)"
                        else:
                            call = f"({ref_symbol.member_of}.is{capture_val} {lhs_expr})"
                        return f"!{call}" if negated else call
                # Sum-type variant discriminant check (`its host is an <a>empty host</a>` / `is a <a>domain</a>`)
                sum_var = self.registry.sum_variant_by_ref_id.get(ref_symbol.id)
                lhs_base_type = lhs_type[len("Option ") :].strip() if lhs_type.startswith("Option ") else lhs_type
                if sum_var is not None and (
                    not lhs_base_type or lhs_base_type.split(".")[-1] == sum_var[0].local_name.split(".")[-1]
                ):
                    _, mcspec = sum_var
                    pat_ctor = f".{mcspec.ctor} _" if mcspec.payload_type else f".{mcspec.ctor}"
                    pat = f"some ({pat_ctor})" if (lhs_type.startswith("Option ") and mcspec.payload_type) else (f"some {pat_ctor}" if lhs_type.startswith("Option ") else pat_ctor)
                    yes_branch, no_branch = ("false", "true") if negated else ("true", "false")
                    return f"(match {lhs_expr} with | {pat} => {yes_branch} | _ => {no_branch})"
                if ref_symbol.kind == "const" and ref_symbol.ctor and ref_symbol.value_type:
                    yes_branch, no_branch = ("false", "true") if negated else ("true", "false")
                    return f"(match {lhs_expr} with | .{ref_symbol.ctor} _ => {yes_branch} | _ => {no_branch})"
                lhs_sum = self.registry.find_sum_type(lhs_type)
                if lhs_sum is not None and ((rhs_refs[0].lt or rhs_refs[0].val).lower().strip() == "list" or ref_symbol.lean_name == "List"):
                    list_ctor = next((ctor for ctor in (lhs_sum.ctors or []) if ctor.is_list), None)
                    if list_ctor is not None:
                        capture_val = list_ctor.ctor[0].upper() + list_ctor.ctor[1:]
                        call = f"({lhs_sum.local_name}.is{capture_val} {lhs_expr})"
                        return f"!{call}" if negated else call
                upper_bound = uint_bound(ref_symbol.lean_name) if ref_symbol.kind == "type" else None
                if upper_bound is not None:
                    return f"({lhs_expr} ≥ {upper_bound})" if negated else f"({lhs_expr} < {upper_bound})"
                # If `lhs` has a set-family/enum/sum type matching `rsym.member_of` and `rsym.ctor` is set, compare constructors!
                if ref_symbol.ctor is not None and ref_symbol.member_of and lhs_base_type.split(".")[-1] == ref_symbol.member_of.split(".")[-1]:
                    parent_sym = self.registry.find_by_type_name(ref_symbol.member_of)
                    if parent_sym is not None and parent_sym.kind == "sum" and any(c.payload_type for c in (parent_sym.ctors or [])):
                        pat = f"some .{ref_symbol.ctor}" if lhs_type.startswith("Option ") else f".{ref_symbol.ctor}"
                        yes_b, no_b = ("false", "true") if negated else ("true", "false")
                        return f"(match {lhs_expr} with | {pat} => {yes_b} | _ => {no_b})"
                    rhs_ctor = f"{ref_symbol.member_of}.{ref_symbol.ctor}"
                    if lhs_type.startswith("Option "):
                        rhs_ctor = f"(some {rhs_ctor})"
                    return self._emit_cmp(lhs_expr, rhs_ctor, negated=negated, is_equality=is_equality)
                if ref_symbol.kind in ("set", "predicate", "lookup-table"):
                    fn = self._function_name_for(ref_symbol)
                    context_names = {context_param.name for context_param in ref_symbol.context_params}
                    explicit_param_list = [param for param in ref_symbol.params if not param.implicit and not param.instance and not is_proof_param(param) and param.name not in context_names]
                    proof_params = [param for param in ref_symbol.params if not param.implicit and not param.instance and is_proof_param(param)]
                    context_args = [env[context_param.name] for context_param in ref_symbol.context_params if context_param.name in env]
                    context_prefix = (" ".join(context_args) + " ") if context_args else ""
                    if lhs_type == "Option Char":
                        call = f"(match {lhs_expr} with | some char => {fn} {context_prefix}char | none => false)"
                    else:
                        arg_expr = self._coerce_arg_for_param(lhs_expr, lhs_tokens, ref_symbol, env, line)
                        arg_expr = self._maybe_refine_arg(arg_expr, lhs_type, ref_symbol, env)
                        proof_args = (
                            [
                                self.synthesize_call_proof_arg(param_part.type, {explicit_param_list[0].name: arg_expr}, {explicit_param_list[0].name: lhs_type}, env)
                                for param_part in proof_params
                            ]
                            if proof_params and explicit_param_list
                            else []
                        )
                        tail_part = (" " + " ".join(proof_args)) if proof_args else ""
                        call = f"({fn} {context_prefix}{arg_expr}{tail_part})"
                    return f"!{call}" if negated else call
                if ref_symbol.ctor is not None:
                    rhs_ctor = f".{ref_symbol.ctor}"
                    if lhs_type.startswith("Option "):
                        rhs_ctor = f"(some {rhs_ctor})"
                    if ref_symbol.kind == "const" and ref_symbol.member_of and " " in lhs_type.strip():
                        yes_b, no_b = ("false", "true") if negated else ("true", "false")
                        return f"(match {lhs_expr} with | {rhs_ctor} => {yes_b} | _ => {no_b})"
                    return self._emit_cmp(lhs_expr, rhs_ctor, negated=negated, is_equality=is_equality)

        # `<lhs> is [not] in <set-var>`
        if rhs_text.startswith("in") and len([token for token in rhs_tokens if token.kind == "var"]) == 1:
            sanitized_var = next(token.val for token in rhs_tokens if token.kind == "var")
            subject_var_expr = self._var_expr(sanitized_var, env)
            call = f"({subject_var_expr}.contains {lhs_expr})"
            return f"!{call}" if negated else call

        # Identity (`ValueIdentity`) vs Equality (`BEq`) with CharLike / SeqLike literal / Refinement / Option / UIntN auto-coercion
        if is_char_like_type(lhs_type, env) and len(rhs_tokens) == 1 and rhs_tokens[0].kind == "cp":
            code_point_val = int(rhs_tokens[0].meta["int"])
            return self._emit_cmp(f"CharLike.toNat {lhs_expr}", f"0x{code_point_val:04X}", negated=negated, is_equality=is_equality)
        rhs_expr = self.compile_expr(rhs_tokens, env, line)
        rhs_type = self._infer_tokens_type(rhs_tokens, env, line)
        lhs_cmp = lhs_expr
        rhs_cmp = rhs_expr
        lhs_ref = self.registry.find_refined_type(lhs_type)
        rhs_ref = self.registry.find_refined_type(rhs_type)
        if lhs_ref is not None and (lhs_ref.refined_base or "String") == "String" and rhs_type == "String":
            lhs_cmp = f"{lhs_expr}.val"
        elif rhs_ref is not None and (rhs_ref.refined_base or "String") == "String" and lhs_type == "String":
            rhs_cmp = f"{rhs_expr}.val"
        elif seq_like_elem_type(lhs_type, self.registry) is not None and self._is_byte_literal_seq(rhs_tokens):
            rhs_cmp = f"(Bikeshed2Lean.SeqLike.ofList {rhs_expr})"
        elif seq_like_elem_type(rhs_type, self.registry) is not None and self._is_byte_literal_seq(lhs_tokens):
            lhs_cmp = f"(Bikeshed2Lean.SeqLike.ofList {lhs_expr})"
        elif lhs_type.startswith("Option ") and not rhs_type.startswith("Option ") and rhs_expr != "none":
            inner_type = lhs_type[len("Option ") :].strip()
            inner_ref = self.registry.find_refined_type(inner_type)
            inner_of_nat = uint_of_nat(inner_type)
            if inner_of_nat is not None and rhs_type in ("Nat", ""):
                rhs_cmp = f"(some ({inner_of_nat} {self._atom_arg(rhs_expr)}))"
            elif inner_ref is not None and (inner_ref.refined_base or "String") == "String" and rhs_type == "String":
                rhs_cmp = f"(some ⟨{rhs_expr}, rfl⟩)"
            else:
                rhs_cmp = f"(some ({rhs_expr}))"
        elif rhs_type.startswith("Option ") and not lhs_type.startswith("Option ") and lhs_expr != "none":
            inner_type = rhs_type[len("Option ") :].strip()
            inner_ref = self.registry.find_refined_type(inner_type)
            inner_of_nat = uint_of_nat(inner_type)
            if inner_of_nat is not None and lhs_type in ("Nat", ""):
                lhs_cmp = f"(some ({inner_of_nat} {self._atom_arg(lhs_expr)}))"
            elif inner_ref is not None and (inner_ref.refined_base or "String") == "String" and lhs_type == "String":
                lhs_cmp = f"(some ⟨{lhs_expr}, rfl⟩)"
            else:
                lhs_cmp = f"(some ({lhs_expr}))"
        elif uint_of_nat(lhs_type) is not None and rhs_type == "Nat":
            rhs_cmp = f"({uint_of_nat(lhs_type)} {self._atom_arg(rhs_expr)})"
        elif uint_of_nat(rhs_type) is not None and lhs_type == "Nat":
            lhs_cmp = f"({uint_of_nat(rhs_type)} {self._atom_arg(lhs_expr)})"
        return self._emit_cmp(lhs_cmp, rhs_cmp, negated=negated, is_equality=is_equality)

    def compile_expr(self, tokens: list[Tok], env: dict[str, str], line: int) -> str:
        tokens = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
        # Strip leading articles / `instance of` / trailing `, in order` / trailing punctuation
        while tokens and tokens[0].kind == "text":
            cleaned = re.sub(r"^(?:the|a|an)(?:\s+|$)", "", tokens[0].val, flags=re.I).strip()
            if cleaned != tokens[0].val:
                if cleaned:
                    tokens[0].val = cleaned
                    break
                tokens.pop(0)
            else:
                break
        if tokens and tokens[0].kind == "text":
            cleaned_inst = re.sub(r"^instance\s+of(?:\s+|$)", "", tokens[0].val, flags=re.I).strip()
            if cleaned_inst != tokens[0].val:
                if cleaned_inst:
                    tokens[0].val = cleaned_inst
                else:
                    tokens.pop(0)
        if tokens and tokens[-1].kind == "text":
            tokens[-1].val = re.sub(r",?\s*\bin\s+order\.?$", "", tokens[-1].val, flags=re.I).rstrip(".,").strip()
            if not tokens[-1].val:
                tokens.pop()
        if (
            len(tokens) == 2
            and tokens[0].kind == "text"
            and tokens[0].val.strip().lower() in ("bytes", "byte", "code points", "code point", "items", "item", "pointer")
            and tokens[1].kind == "var"
        ):
            tokens = [tokens[1]]
        if not tokens:
            raise CompileError("Empty expression.", source=self.source, line=line)

        text = " ".join(token.val.lower() for token in tokens if token.kind == "text").strip()
        full_text = " ".join(token.val.lower() for token in tokens if token.kind in ("text", "ref")).strip()

        # 0a. Inline conditional: `<A>[,] if <cond>; otherwise [to] <B>`
        if "; otherwise" in text and re.search(r"\bif\b", text):
            cond_split = self._try_compile_inline_if(tokens, env, line)
            if cond_split is not None:
                return cond_split

        # 0b. Tuple literal: `(<e1>, <e2>)`
        if (
            tokens[0].kind == "text"
            and tokens[0].val.startswith("(")
            and tokens[-1].kind == "text"
            and tokens[-1].val.endswith(")")
            and "," in text
            and "^(" not in text
        ):
            tuple_expr = self._try_compile_tuple(tokens, env, line)
            if tuple_expr is not None:
                return tuple_expr

        # 0c. Parenthesized grouping: `(<inner>)` (without top-level comma)
        if (
            tokens[0].kind == "text"
            and tokens[0].val.startswith("(")
            and tokens[-1].kind == "text"
            and tokens[-1].val.endswith(")")
            and self._is_single_paren_group(tokens)
        ):
            inner = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
            inner[0].val = inner[0].val[1:].strip()
            inner[-1].val = inner[-1].val[:-1].strip()
            inner = [token for token in inner if token.kind != "text" or token.val]
            if inner:
                return self._paren(self.compile_expr(inner, env, line))

        # 0c2. `floor(<inner>)` unwrap for Nat division
        if (
            tokens[0].kind == "text"
            and re.match(r"^floor\s*\(", tokens[0].val.strip(), flags=re.I)
            and tokens[-1].kind == "text"
            and tokens[-1].val.rstrip().endswith(")")
        ):
            shifted = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
            shifted[0].val = re.sub(r"^floor\s*", "", shifted[0].val.lstrip(), flags=re.I)
            if self._is_single_paren_group(shifted):
                shifted[0].val = shifted[0].val[1:].strip()
                shifted[-1].val = shifted[-1].val.rstrip()[:-1].strip()
                inner = [token for token in shifted if token.kind != "text" or token.val]
                if inner:
                    return self._paren(self.compile_expr(inner, env, line))

        # 0d. String concatenation: `<e1>, followed by <e2>[, followed by <e3>...]`
        if "followed by" in text:
            concat = self._try_compile_followed_by(tokens, env, line)
            if concat is not None:
                return concat

        # 0g. Postfix participial algorithm modifier: `<expr>, <algo-ref>` (e.g. `c, normalized` / `s, normalized`)
        if (
            len(tokens) >= 3
            and tokens[-1].kind == "ref"
            and tokens[-2].kind == "text"
            and tokens[-2].val.strip().endswith(",")
        ):
            member_symbol = self.registry.resolve_token(tokens[-1], line, required=False)
            if member_symbol is not None and member_symbol.kind == "algorithm":
                pre_comma = tokens[-2].val.strip()[:-1].strip()
                base_tokens = tokens[:-2] + ([Tok("text", pre_comma)] if pre_comma else [])
                if base_tokens:
                    base_expr = self.compile_expr(base_tokens, env, line)
                    base_type = self._infer_tokens_type(base_tokens, env, line)
                    if member_symbol.elem_fn and base_type in ("Char", "Option Char", "UInt8"):
                        fn = member_symbol.elem_fn.split(".")[-1] if member_symbol.spec == self.registry.current_spec else member_symbol.elem_fn
                        arg = f"({base_expr}.getD '\\x00')" if base_type == "Option Char" else base_expr
                        return f"({fn} {arg})"
                    sl_map, _ = extract_text_typeclasses(member_symbol.params)
                    context_names = {context_param.name for context_param in member_symbol.context_params}
                    explicit_param_list = [param for param in explicit_params(member_symbol.params) if not is_proof_param(param) and param.name not in context_names]
                    if explicit_param_list:
                        base_expr, base_type = self._coerce_call_arg_basic(base_expr, base_type, explicit_param_list[0].type)
                    if explicit_param_list and explicit_param_list[0].type.strip() in sl_map:
                        if self.registry.find_refined_type(base_type) is None:
                            ref_hyp = env.get(f"_refined_hyp_{base_expr}")
                            ref_type = env.get(f"_refined_ty_{base_expr}")
                            if ref_hyp and ref_type:
                                refined_symbol = self.registry.find_refined_type(ref_type)
                                if refined_symbol is not None and (refined_symbol.refined_base or "String") == "String":
                                    qualified_refined_type = self.registry.ref_for_lean_refined(refined_symbol)
                                    return f"({self._function_name_for(member_symbol)} (⟨{base_expr}, {ref_hyp}⟩ : {qualified_refined_type}))"
                            wrapped_symbol = self.registry.find_wrapper_type(base_type)
                            if wrapped_symbol is not None and wrapped_symbol.refined_base:
                                unwrapped = base_expr if base_expr.endswith(".val") else f"{base_expr}.val"
                                return f"({self._function_name_for(member_symbol)} {unwrapped})"
                    return f"({self._function_name_for(member_symbol)} {base_expr})"

        # 0h. Explicit sum-type constructor: `an <variant-ref> containing <expr>`
        if len(tokens) >= 2 and tokens[0].kind == "ref" and tokens[1].kind == "text" and re.match(r"^containing\b", tokens[1].val, flags=re.I):
            variant_symbol = self.registry.resolve_token(tokens[0], line, required=False)
            if variant_symbol is not None and variant_symbol.kind == "sum" and variant_symbol.member_of and variant_symbol.ctor:
                after_clause = re.sub(r"^containing(?:\s+|$)", "", tokens[1].val, flags=re.I).strip()
                inner_tokens = ([Tok("text", after_clause)] if after_clause else []) + tokens[2:]
                inner_expr = self.compile_expr(inner_tokens, env, line)
                pay_type = (variant_symbol.unit_meta or {}).get("payload_type") or ""
                if pay_type:
                    pay_ref = self.registry.find_refined_type(pay_type)
                    if pay_ref is not None and (pay_ref.refined_base or "String") == "String" and inner_expr.startswith('"'):
                        inner_expr = f"⟨{inner_expr}, rfl⟩"
                return f"({variant_symbol.member_of}.{variant_symbol.ctor} ({inner_expr}))"

        # 0i. Wrapper / refined-type literal: `<ref> "<lit>"`
        if len(tokens) == 2 and tokens[0].kind == "ref" and tokens[1].kind == "code":
            wrapper_symbol = self.registry.resolve_token(tokens[0], line, required=False)
            if wrapper_symbol is not None:
                wname: str | None = None
                if wrapper_symbol.refined_type is not None:
                    wname = self.registry.ref_for_lean_refined(wrapper_symbol)
                elif self.registry.find_wrapper_type(self.registry.ref_for_lean(wrapper_symbol)) is not None:
                    wname = self.registry.ref_for_lean(wrapper_symbol)
                if wname is not None:
                    lit = lean_str(tokens[1].val)
                    if wrapper_symbol.refined_base and self.registry.find_refined_type(wrapper_symbol.refined_base) is not None:
                        return f"({wname}.mk ⟨{lit}, rfl⟩ (by decide))"
                    return f"({wname}.mk {lit} (by decide))"

        # 0j. Explicit wrapper, refined-type, or sum-variant cast: `<expr> as a(n) <ref>`
        if (
            len(tokens) >= 3
            and tokens[-1].kind == "ref"
            and tokens[-2].kind == "text"
            and re.search(r"\bas\s+an?\s*$", tokens[-2].val, flags=re.I)
            and (tokens[-1].lt or tokens[-1].val).lower() != "string"
        ):
            target_symbol = self.registry.resolve_token(tokens[-1], line, required=False)
            if target_symbol is not None and (
                (target_symbol.kind == "sum" and target_symbol.member_of and target_symbol.ctor)
                or target_symbol.refined_type is not None
                or self.registry.find_wrapper_type(self.registry.ref_for_lean(target_symbol)) is not None
            ):
                pre_as = re.sub(r"\bas\s+an?\s*$", "", tokens[-2].val, flags=re.I).strip()
                base_tokens = tokens[:-2] + ([Tok("text", pre_as)] if pre_as else [])
                if base_tokens:
                    base_expr = self.compile_expr(base_tokens, env, line)
                    if target_symbol.kind == "sum" and target_symbol.member_of and target_symbol.ctor:
                        return f"({target_symbol.member_of}.{target_symbol.ctor} ({base_expr}))"
                    if target_symbol.refined_type is not None:
                        rname = self.registry.ref_for_lean_refined(target_symbol)
                        ref_hyp = env.get(f"_refined_hyp_{base_expr}")
                        if ref_hyp:
                            return f"({rname}.mk {base_expr} {ref_hyp})"
                        ne_raw = env.get(f"_nonempty_raw_hyp_{base_expr}")
                        if ne_raw:
                            pred_fn = self.registry.ref_for_lean(target_symbol)
                            return f"({rname}.mk {base_expr} (by simpa [{pred_fn}, Bikeshed2Lean.isIdentical, bne_iff_ne] using {ne_raw}))"
                        ne_hyp = env.get(f"_nonempty_hyp_{base_expr}")
                        if ne_hyp:
                            return f"({rname}.mk {base_expr} {ne_hyp})"
                        return f"({rname}.mk {base_expr} (by simp_all))"
                    wname = self.registry.ref_for_lean(target_symbol)
                    nonempty_hyp = env.get(f"_nonempty_hyp_{base_expr}")
                    if nonempty_hyp:
                        return f"({wname}.mk {base_expr} {nonempty_hyp})"
                    return f"({wname}.mk {base_expr} (by simp_all))"

        # 1. Simple literals & special keywords
        if full_text in ("given value", "the given value"):
            return env.get("_given_value", "newValue")

        if not any(token.kind != "text" for token in tokens):
            if text in ("true", "false"):
                return text
            if text in ("null", "nothing"):
                return "none"
            if text == "zero":
                return "0"
            if text == "one":
                return "1"
            if text == "two":
                return "2"
            if text == "three":
                return "3"
            if text == "four":
                return "4"
            if text == "empty string":
                return "StringLike.empty" if is_string_like_type(env.get("_ret_ty", ""), env) else '""'
            if text in ("« »", "«»", "empty list", "empty set", "empty ordered set", "empty map", "empty ordered map"):
                return "[]"
            if text in ("not passed", "not given", "omitted"):
                return "none"
            if re.match(r"^-?(?:0x[0-9a-fA-F]+|\d+)$", text):
                return text
            if text in env:
                return env[text]

        # Non-empty guillemet list literals (`« e1, e2, ... »` -> `[e1, e2, ...]`, P18)
        if (
            tokens[0].kind == "text"
            and tokens[0].val.lstrip().startswith("«")
            and tokens[-1].kind == "text"
            and tokens[-1].val.rstrip().endswith("»")
        ):
            inner = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
            inner[0].val = inner[0].val.lstrip()[1:].strip()
            inner[-1].val = inner[-1].val.rstrip()[:-1].strip()
            inner = [token for token in inner if token.kind != "text" or token.val]
            if not inner:
                return "[]"
            parts: list[list[Tok]] = []
            cur_part: list[Tok] = []
            depth = 0
            for token in inner:
                if token.kind != "text":
                    cur_part.append(token)
                    continue
                buf: list[str] = []
                for ch in token.val:
                    if ch in ("(", "«"):
                        depth += 1
                        buf.append(ch)
                    elif ch in (")", "»"):
                        depth = max(0, depth - 1)
                        buf.append(ch)
                    elif ch == "," and depth == 0:
                        s_part = "".join(buf).strip()
                        if s_part:
                            cur_part.append(Tok("text", s_part))
                        if cur_part:
                            parts.append(cur_part)
                            cur_part = []
                        buf = []
                    else:
                        buf.append(ch)
                s_part = "".join(buf).strip()
                if s_part:
                    cur_part.append(Tok("text", s_part))
            if cur_part:
                parts.append(cur_part)
            return "[" + ", ".join(self.compile_expr(part, env, line) for part in parts) + "]"

        # List cons (`<elem> prepended to <list>` -> `(<elem> :: <list>)`, P18)
        if re.search(r"\bprepended\s+to\b", text):
            lhs_cons = self._tokens_before_regex(tokens, r"\bprepended\s+to\b")
            rhs_cons = self._tokens_after_regex(tokens, r"\bprepended\s+to\b")
            if lhs_cons and rhs_cons:
                return f"({self.compile_expr(lhs_cons, env, line)} :: {self.compile_expr(rhs_cons, env, line)})"

        # Consecutive byte literals: e.g. `0xEF 0xBB 0xBF` or `0x26 (&), 0x23 (#)` -> `[(0xEF : UInt8), ...]`
        if self._is_byte_literal_seq(tokens):
            return "[" + ", ".join(f"({token.val} : UInt8)" for token in tokens if token.kind == "byte") + "]"

        # `the value of <var>` -> `(<var>.toNat)` for UIntN / Char, or `<var>` for Nat
        if (
            len(tokens) == 2
            and tokens[0].kind == "text"
            and re.fullmatch(r"(?:the\s+)?value\s+of", tokens[0].val.strip(), flags=re.I)
            and tokens[1].kind == "var"
        ):
            var_expr = self._var_expr(tokens[1].val, env)
            var_type = self._var_type(tokens[1].val, env)
            if var_type == "Nat":
                return var_expr
            return f"({char_to_nat_expr(var_expr, var_type, env)})"

        # Back-reference to current indexed element (`that code point` / `that byte` / `that code unit` / `that item`)
        if re.match(r"^that\s+(?:code\s+point|code\s+unit|byte|item)$", full_text) and "_that_elem" in env:
            return env["_that_elem"]

        # Radix integer parsing: `mathematical integer value that is represented by <var> in radix-<R/10> ...`
        if "mathematical integer value" in full_text and "radix-" in full_text:
            var_names = [token.val for token in tokens if token.kind == "var"]
            if var_names:
                in_expr = self._var_expr(var_names[0], env)
                radix_match = re.search(r"radix-(\d+)", full_text)
                if radix_match:
                    right_expr = radix_match.group(1)
                elif len(var_names) >= 2:
                    right_expr = self._var_expr(var_names[1], env)
                else:
                    right_expr = "10"
                return f"(Bikeshed2Lean.parseRadixNat {right_expr} {in_expr}.toList)"

        # Single-char digit parse: `<a>c</a> interpreted as [a] decimal/hexadecimal number`
        # Guard against outer arithmetic (`value * 0x10 + c interpreted as ...`): let `_try_compile_arith` split `+` first!
        if "interpreted as" in full_text and ("decimal" in full_text or "hexadecimal" in full_text):
            base_tokens = self._tokens_before_regex(tokens, r"\binterpreted\s+as\b")
            base_plain = " ".join(token.val for token in base_tokens if token.kind == "text")
            if base_tokens and not re.search(r"[+\u2212\u00d7*/]", base_plain):
                base_expr = self.compile_expr(base_tokens, env, line)
                base_type = self._infer_tokens_type(base_tokens, env, line)
                ch_expr = f"({base_expr}.getD '\\x00')" if base_type == "Option Char" else base_expr
                fn = "Bikeshed2Lean.hexDigitVal" if "hexadecimal" in full_text else "Bikeshed2Lean.decDigitVal"
                return f"({fn} {ch_expr})"

        # Queue / nominal SeqLike / string conversions
        if "converted to" in full_text:
            base_tokens = self._tokens_before_regex(tokens, r"\bconverted\s+to\b")
            after_tokens = self._tokens_after_regex(tokens, r"\bconverted\s+to\b")
            after_full = " ".join(token.val.lower() for token in after_tokens if token.kind in ("text", "ref"))
            if base_tokens:
                base_expr = self.compile_expr(base_tokens, env, line)
                base_type = self._infer_tokens_type(base_tokens, env, line)
                dst_conv_type = self._resolve_converted_target_type(after_tokens, line)
                if dst_conv_type and seq_like_elem_type(dst_conv_type, self.registry) is not None:
                    if base_type == dst_conv_type:
                        return base_expr
                    return f"((Bikeshed2Lean.SeqLike.ofList ({base_expr})) : {dst_conv_type})"
                if "queue" in after_full or "stream" in after_full:
                    if base_type == "String":
                        return f"({base_expr}.toList)"
                    if seq_like_elem_type(base_type, self.registry) is not None:
                        return f"(Bikeshed2Lean.SeqLike.toList {self._atom_arg(base_expr)})"
                    return base_expr
                if "byte sequence" in after_full:
                    return base_expr
        if re.search(r"\bas\s+a\s+string\b", full_text) and not any(token.kind == "ref" and self._is_callable_ref(token, line) for token in tokens):
            base_tokens = self._tokens_before_regex(tokens, r"\bas\s+a\b")
            if base_tokens:
                base_expr = self.compile_expr(base_tokens, env, line)
                return f"(String.singleton {base_expr})"

        # `a [code point] whose [value] is <expr>` / `a byte whose value is <expr>` / `a byte sequence whose first byte is <expr>`
        if re.match(r"^code\s+point\s+whose\s+value\s+is\b", full_text):
            rhs_tokens = self._tokens_after_regex(tokens, r"\bis\b")
            if rhs_tokens:
                rhs_expr = self.compile_expr(rhs_tokens, env, line)
                rhs_type = self._infer_tokens_type(rhs_tokens, env, line)
                if rhs_type == "Char":
                    return rhs_expr
                return f"(Char.ofNat {self._coerce_nat_arith_operand(rhs_expr, rhs_tokens, env, line)})"
        if re.match(r"^byte\s+whose\s+value\s+is\b", full_text):
            rhs_tokens = self._tokens_after_regex(tokens, r"\bis\b")
            if rhs_tokens:
                rhs_expr = self.compile_expr(rhs_tokens, env, line)
                rhs_type = self._infer_tokens_type(rhs_tokens, env, line)
                if rhs_type == "UInt8":
                    return rhs_expr
                return f"(UInt8.ofNat {self._atom_arg(self._coerce_nat_arith_operand(rhs_expr, rhs_tokens, env, line))})"
        if re.match(r"^byte\s+sequence\s+whose\s+first\s+byte\s+is\b", full_text):
            rhs_tokens = self._tokens_after_regex(tokens, r"\bis\b")
            if rhs_tokens:
                rhs_expr = self.compile_expr(rhs_tokens, env, line)
                rhs_type = self._infer_tokens_type(rhs_tokens, env, line)
                if rhs_type == "UInt8":
                    return f"[{rhs_expr}]"
                return f"[UInt8.ofNat {self._atom_arg(self._coerce_nat_arith_operand(rhs_expr, rhs_tokens, env, line))}]"

        # Separated string join (`whose contents are <list>'s items, in order, separated from each other by <sep>`)
        if "whose contents are" in text and "separated" in text and "by" in text:
            var_names = [token.val for token in tokens if token.kind == "var"]
            if len(var_names) >= 2:
                list_expr = self._var_expr(var_names[0], env)
                sep_expr = self._var_expr(var_names[-1], env)
                sep_type = self._var_type(var_names[-1], env)
                sep_inner = sep_type[len("Option ") :].strip() if sep_type.startswith("Option ") else sep_type
                if is_string_like_type(env.get("_ret_ty", ""), env) or is_string_like_type(sep_inner, env):
                    separator_val = f"({sep_expr}.getD StringLike.empty)" if sep_type.startswith("Option ") else sep_expr
                    return f"(StringLike.intercalate {separator_val} {list_expr})"
                separator_val = f"({sep_expr}.getD \"\")" if sep_type.startswith("Option ") else sep_expr
                return f"(String.intercalate {separator_val} {list_expr})"

        # Keyed pair-list lookup (`value of the entry in <map> whose key equals <key>`)
        if "whose" in full_text and ("entry" in full_text or "key" in full_text):
            var_names = [token.val for token in tokens if token.kind == "var"]
            if len(var_names) >= 2:
                map_expr = self._var_expr(var_names[0], env)
                key_expr = self._var_expr(var_names[-1], env)
                return f"(({map_expr}.find? (fun entry => entry.1 == {key_expr})).map Prod.snd)"

        # `a new <fixed-list-type> whose <prop> are all <val>` (e.g. `List.replicate 8 (0 : UInt16)`)
        if text.startswith("new") and "whose" in full_text and "are all" in full_text:
            for token in tokens:
                if token.kind == "ref":
                    ref_symbol = self.registry.resolve_token(token, line, required=False)
                    if ref_symbol is not None and ref_symbol.kind == "type" and ref_symbol.fixed_len is not None:
                        val_tokens = self._tokens_after_regex(tokens, r"\bare\s+all\b")
                        val_expr = self.compile_expr(val_tokens, env, line) if val_tokens else "0"
                        if ref_symbol.lean_name.startswith("List "):
                            elem_type = ref_symbol.lean_name[5:].strip()
                            return f"(List.replicate {ref_symbol.fixed_len} ({val_expr} : {elem_type}))"
                        return f"(List.replicate {ref_symbol.fixed_len} {val_expr})"

        # `an empty <list/set/map/string/queue/nominal-seq-ref>`
        if ("empty" in text or "initially empty" in text) and not any(token.kind in ("var", "code", "cp", "byte") for token in tokens):
            ret_is_string_like = is_string_like_type(env.get("_ret_ty", ""), env)
            head_tokens = self._tokens_before_regex(tokens, r"\bof\b") if re.search(r"\bof\b", text) else tokens
            head_text = " ".join(token.val.lower() for token in head_tokens if token.kind == "text")
            if re.search(r"\b(?:list|set|map|stack|queue)\b", head_text):
                return "[]"
            for token in head_tokens:
                if token.kind != "ref":
                    continue
                ref_symbol = self.registry.resolve_token(token, line, required=False)
                if ref_symbol is not None and ref_symbol.kind == "type":
                    if ref_symbol.lean_name == "String":
                        return "StringLike.empty" if ret_is_string_like else '""'
                    if ref_symbol.lean_name in ("List", "Array", "ByteArray") or ref_symbol.lean_name.startswith("List ") or ref_symbol.type.startswith("List "):
                        return "[]"
                    resolved_type = self.registry.ref_for_lean(ref_symbol)
                    if seq_like_elem_type(resolved_type, self.registry) is not None:
                        return f"(Bikeshed2Lean.SeqLike.empty : {resolved_type})"
                target_type_name = (token.lt or token.val).lower()
                if target_type_name in ("list", "ordered set", "set", "ordered map", "map", "stack", "queue", "i/o queue", "byte sequence"):
                    return "[]"
                if target_type_name == "string":
                    return "StringLike.empty" if ret_is_string_like else '""'
            if re.search(r"\b(?:list|set|map|stack|queue|byte\s+sequence)\b", text):
                return "[]"
            if re.search(r"\bstring\b", text):
                return "StringLike.empty" if ret_is_string_like else '""'
        if text.startswith("new") and any(token.kind == "ref" for token in tokens):
            for token in tokens:
                if token.kind == "ref":
                    ref_symbol = self.registry.resolve_token(token, line, required=False)
                    if ref_symbol is not None and ref_symbol.kind == "struct":
                        return f"({{}} : {self.registry.ref_for_lean(ref_symbol)})"
                    if ref_symbol is not None and ref_symbol.kind == "type" and (ref_symbol.lean_name in ("List", "Array") or ref_symbol.lean_name.startswith("List ") or ref_symbol.type.startswith("List ")):
                        return "[]"
                    target_type_name = (token.lt or token.val).lower()
                    if target_type_name in ("list", "ordered set", "set", "ordered map", "map", "stack", "queue"):
                        return "[]"

        # `a position variable for <seq>` / `a pointer for <seq>`
        if "position variable" in full_text or "pointer for" in full_text:
            return "0"

        # `its first [two] code points` / `first|second|third code point` (implicit or explicit `its`)
        first_two_match = re.match(r"^(?:its\s+)?first\s+two\s+code\s+points$", full_text)
        if first_two_match:
            seq = self._default_seq_var(env)
            if seq is not None:
                return f"(String.ofList ({seq}.toList.take 2))"
        ordinal_code_point_match = re.match(r"^(?:its\s+)?(first|second|third|fourth|fifth)\s+code\s+point$", full_text)
        if ordinal_code_point_match:
            seq = self._default_seq_var(env)
            if seq is not None:
                return f"({seq}.toList[{_ORDINAL_IDX[ordinal_code_point_match.group(1)]}]?)"
        if "_ord_seq" in env and full_text in _ORDINAL_IDX:
            seq = env["_ord_seq"]
            return f"({seq}.toList[{_ORDINAL_IDX[full_text]}]?)"

        # `smallest index such that the nth <elem> of <a> is different from the nth <elem> of <b>`
        if "smallest index" in text and "different from" in text:
            var_names = [token.val for token in tokens if token.kind == "var"]
            if len(var_names) >= 3:
                seq_vars = [v for v in var_names if v != var_names[0]]
                if len(seq_vars) >= 2:
                    a_expr = self._var_expr(seq_vars[0], env)
                    b_expr = self._var_expr(seq_vars[1], env)
                    a_type = self._var_type(seq_vars[0], env)
                    if a_type == "String" and "code unit" in full_text:
                        return f"(Bikeshed2Lean.firstDiffIndex (Bikeshed2Lean.utf16CodeUnits {a_expr}) (Bikeshed2Lean.utf16CodeUnits {b_expr}))"
                    if a_type == "String":
                        return f"(Bikeshed2Lean.firstDiffIndex {a_expr}.toList {b_expr}.toList)"
                    if is_string_like_type(a_type, env) and "code unit" not in full_text:
                        return f"(Bikeshed2Lean.firstDiffIndex (StringLike.toChars {a_expr}) (StringLike.toChars {b_expr}))"
                    if seq_like_elem_type(a_type, self.registry) is not None:
                        return f"(Bikeshed2Lean.firstDiffIndex (Bikeshed2Lean.SeqLike.toList {self._atom_arg(a_expr)}) (Bikeshed2Lean.SeqLike.toList {self._atom_arg(b_expr)}))"
                    return f"(Bikeshed2Lean.firstDiffIndex {a_expr} {b_expr})"

        # Single atomic token
        if len(tokens) == 1:
            token = tokens[0]
            if token.kind == "var":
                return self._var_expr(token.val, env)
            if token.kind == "code":
                return lean_str(token.val)
            if token.kind == "cp":
                return lean_char(int(token.meta["int"]))
            if token.kind == "byte":
                return f"0x{int(token.meta['int']):02X}"
            if token.kind == "ref":
                ref_symbol = self.registry.resolve_token(token, line, required=True)
                assert ref_symbol is not None
                if ref_symbol.manual == "Bikeshed2Lean.remaining":
                    return env.get("_rem", "_rem")
                if ref_symbol.manual == "c":
                    return env.get("_c", "c")
                if (
                    ref_symbol.field_name
                    and env.get("_state_struct_var")
                    and ref_symbol.member_of
                    and ref_symbol.member_of.split(".")[-1] == env.get("_state_struct_type", "").split(".")[-1]
                ):
                    state_expr = self._var_expr(env["_state_struct_var"], env)
                    return f"{state_expr}.{ref_symbol.field_name}"
                if ref_symbol.ctor is not None and ref_symbol.kind != "type":
                    return f"{ref_symbol.member_of}.{ref_symbol.ctor}" if ref_symbol.member_of else f".{ref_symbol.ctor}"
                return self._function_name_for(ref_symbol)

        # Conditional expression: `<v> if given, or <fallback> otherwise`
        if "if given" in text and "otherwise" in text:
            var_names = [token.val for token in tokens if token.kind == "var"]
            or_tokens = self._tokens_after_regex(tokens, r"\bor\b")
            if or_tokens and or_tokens[-1].kind == "text":
                or_tokens[-1] = Tok("text", re.sub(r"\botherwise\s*$", "", or_tokens[-1].val, flags=re.I).strip())
                if not or_tokens[-1].val:
                    or_tokens.pop()
            if var_names and or_tokens:
                return f"({self._var_expr(var_names[0], env)}.getD {self.compile_expr(or_tokens, env, line)})"

        # Indexed access: `the <var>i</var>th <elem> of <var>seq</var>`
        if any(token.kind == "text" and token.val.lower().startswith("th") for token in tokens) and "of" in text:
            var_names = [token.val for token in tokens if token.kind == "var"]
            if len(var_names) >= 2:
                idx_expr = self._var_expr(var_names[0], env)
                seq_expr = self._var_expr(var_names[1], env)
                idx_type = self._var_type(var_names[0], env)
                seq_type = self._var_type(var_names[1], env)
                nat_idx = f"{idx_expr}.toNat" if idx_type == "Int" else idx_expr
                if seq_type == "String" and "code unit" in full_text:
                    return f"((Bikeshed2Lean.utf16CodeUnits {seq_expr})[{nat_idx}]!)"
                if seq_type == "String":
                    return f"({seq_expr}.toList[{nat_idx}]!)"
                if is_string_like_type(seq_type, env) and "code unit" not in full_text:
                    return f"((StringLike.toChars {seq_expr})[{nat_idx}]!)"
                if seq_like_elem_type(seq_type, self.registry) is not None:
                    return f"((Bikeshed2Lean.SeqLike.toList {self._atom_arg(seq_expr)})[{nat_idx}]!)"
                return f"({seq_expr}[{nat_idx}]!)"

        # `<seq>[<expr>]` (only when the entire expression is `<var>[...]`, not `<var>[...] × 0x100 + ...`!)
        if len(tokens) >= 2 and tokens[0].kind == "var" and tokens[1].kind == "text" and tokens[1].val.startswith("["):
            bracket_expr = self._try_compile_bracket_index(tokens, env, line)
            if bracket_expr is not None:
                return bracket_expr

        # `the code point at <pos> within <input>`
        if "at" in text and "within" in text and len([token for token in tokens if token.kind == "var"]) == 2:
            var_names = [token.val for token in tokens if token.kind == "var"]
            pos_expr = self._var_expr(var_names[0], env)
            seq_expr = self._var_expr(var_names[1], env)
            seq_type = self._var_type(var_names[1], env)
            return f"({to_chars_expr(seq_expr, seq_type, env)}[{pos_expr}]!)"

        # `first/last item in/of <var>`
        if ("last item" in full_text or "first item" in full_text) and any(token.kind == "var" for token in tokens):
            v = [token.val for token in tokens if token.kind == "var"][-1]
            var_expr = self._var_expr(v, env)
            value_type = self._var_type(v, env)
            if seq_like_elem_type(value_type, self.registry) is not None:
                var_expr = f"(Bikeshed2Lean.SeqLike.toList {self._atom_arg(var_expr)})"
            return f"({var_expr}.getLast!)" if "last item" in full_text else f"({var_expr}.head!)"

        # Range expression: `the range [from] <lo> to <hi>, inclusive/exclusive`
        if "range" in full_text and "to" in text:
            after_rng = self._tokens_after_regex(tokens, r"\b(?:range\s+from|range)\b")
            if after_rng:
                if after_rng[0].kind == "text":
                    cleaned_from = re.sub(r"^from(?:\s+|$)", "", after_rng[0].val, flags=re.I).strip()
                    if cleaned_from:
                        after_rng = [Tok("text", cleaned_from)] + after_rng[1:]
                    else:
                        after_rng = after_rng[1:]
                lo_tokens = self._tokens_before_regex(after_rng, r"\bto\b")
                hi_tokens = self._tokens_after_regex(after_rng, r"\bto\b")
                if hi_tokens and hi_tokens[-1].kind == "text":
                    hi_tokens[-1] = Tok("text", re.sub(r",?\s*(?:inclusive|exclusive)\s*$", "", hi_tokens[-1].val, flags=re.I).strip())
                    if not hi_tokens[-1].val:
                        hi_tokens.pop()
                if lo_tokens and hi_tokens:
                    low_expr = self.compile_expr(lo_tokens, env, line)
                    high_expr = self.compile_expr(hi_tokens, env, line)
                    rng_symbol = next(
                        (
                            self.registry.resolve_token(token, line, required=False)
                            for token in tokens
                            if token.kind == "ref" and "range" in token.val.lower()
                        ),
                        None,
                    )
                    if rng_symbol is not None and rng_symbol.kind in ("algorithm", "predicate", "alias"):
                        return f"({self._function_name_for(rng_symbol)} {low_expr} {high_expr})"
                    if "inclusive" in text:
                        return f"(List.range' {low_expr} ({high_expr} + 1 - {low_expr}))"
                    return f"(List.range' {low_expr} ({high_expr} - {low_expr}))"

        # Function / algorithm call (checked BEFORE binary arithmetic so prepositional args stay scoped to the call)
        call_res = self._try_compile_call(tokens, env, line)
        if call_res is not None:
            return call_res

        # Binary arithmetic: `+`, `-`, `−`, `*`, `×`, `/`, `^(` (exponentiation)
        arith = self._try_compile_arith(tokens, env, line)
        if arith is not None:
            return arith

        # WebIDL `<a>this</a>'s <slot-ref>['s <field>...]` AND `<const/variant-ref>'s <member-ref>[...]`
        if (
            len(tokens) >= 3
            and tokens[0].kind == "ref"
            and tokens[1].kind == "text"
            and tokens[1].val.lstrip().startswith("'s")
            and tokens[2].kind == "ref"
        ):
            base_symbol = self.registry.resolve_token(tokens[0], line, required=False)
            slot_symbol = self.registry.resolve_token(tokens[2], line, required=False)
            if base_symbol is not None and base_symbol.manual == "this" and slot_symbol is not None and slot_symbol.manual:
                slot_var = slot_symbol.manual
                tail = tokens[3:]
                if not tail:
                    return self._var_expr(slot_var, env)
                return self._compile_possessive([Tok("var", slot_var)] + tail, env, line)
            if base_symbol is not None and base_symbol.manual != "this":
                owner_expr = self.compile_expr([tokens[0]], env, line)
                owner_type = self._infer_tokens_type([tokens[0]], env, line)
                return self._compile_possessive_from(owner_expr, owner_type, tokens[1:], env, line)

        # Possessive field/property access: `<var>'s <ref>...`, `its <ref>...`, or plain-text `<param>'s <ref>...`
        if len(tokens) >= 2 and tokens[0].kind == "var" and tokens[1].kind == "text" and tokens[1].val.lstrip().startswith("'s"):
            return self._compile_possessive(tokens, env, line)
        if tokens and tokens[0].kind == "text" and re.match(r"^its(?:\s|$)", tokens[0].val, flags=re.I) and "x" in env:
            rest_its = re.sub(r"^its(?:\s+|$)", "", tokens[0].val, flags=re.I).strip()
            synth = [Tok("var", "x"), Tok("text", ("'s " + rest_its).strip())] + tokens[1:]
            return self._compile_possessive(synth, env, line)
        if tokens and tokens[0].kind == "text":
            type_match = re.match(r"^(?:the\s+)?([A-Za-z_][A-Za-z0-9_]*)'s(?:\s+(.*))?$", tokens[0].val.strip())
            if type_match:
                candidate_var = type_match.group(1)
                if candidate_var in env or candidate_var.lower() in env:
                    v_key = candidate_var if candidate_var in env else candidate_var.lower()
                    tail_s = (type_match.group(2) or "").strip()
                    synth = [Tok("var", v_key), Tok("text", ("'s " + tail_s).strip())] + tokens[1:]
                    return self._compile_possessive(synth, env, line)

        # Trailing enum / constant / state-field reference (e.g. `the <a>alpha state</a>`)
        refs = [token for token in tokens if token.kind == "ref"]
        if len(refs) == 1 and not any(token.kind in ("var", "code", "cp", "byte") for token in tokens):
            ref_symbol = self.registry.resolve_token(refs[0], line, required=True)
            assert ref_symbol is not None
            if ref_symbol.manual == "Bikeshed2Lean.remaining":
                return env.get("_rem", "_rem")
            if ref_symbol.manual == "c":
                return env.get("_c", "c")
            if (
                ref_symbol.field_name
                and env.get("_state_struct_var")
                and ref_symbol.member_of
                and ref_symbol.member_of.split(".")[-1] == env.get("_state_struct_type", "").split(".")[-1]
            ):
                state_expr = self._var_expr(env["_state_struct_var"], env)
                return f"{state_expr}.{ref_symbol.field_name}"
            if ref_symbol.ctor is not None and ref_symbol.kind != "type":
                return f"{ref_symbol.member_of}.{ref_symbol.ctor}" if ref_symbol.member_of else f".{ref_symbol.ctor}"
            return self._function_name_for(ref_symbol)

        raise CompileError(f"Unrecognized expression: {tokens_to_str(tokens)}", source=self.source, line=line)

    def _is_callable_ref(self, token: Tok, line: int) -> bool:
        resolved_symbol = self.registry.resolve_token(token, line, required=False)
        return resolved_symbol is not None and resolved_symbol.kind in ("algorithm", "predicate", "lookup-table", "alias", "state-machine")

    def _try_compile_inline_if(self, tokens: list[Tok], env: dict[str, str], line: int) -> str | None:
        # Split on `; otherwise` first
        ow_idx = None
        otherwise_match = None
        for idx, token in enumerate(tokens):
            if token.kind == "text":
                match = re.search(r";\s*otherwise,?(?:\s+to\b)?(?:\s+|$)", token.val, flags=re.I)
                if match:
                    ow_idx, otherwise_match = idx, match
                    break
        if ow_idx is None or otherwise_match is None:
            return None
        pre_ow = tokens[:ow_idx] + ([Tok("text", tokens[ow_idx].val[: otherwise_match.start()].strip())] if tokens[ow_idx].val[: otherwise_match.start()].strip() else [])
        else_tail = tokens[ow_idx].val[otherwise_match.end() :].strip()
        else_tokens = ([Tok("text", else_tail)] if else_tail else []) + tokens[ow_idx + 1 :]
        if not pre_ow or not else_tokens:
            return None
        # Find `if` inside `pre_ow`
        for idx, token in enumerate(pre_ow):
            if token.kind == "text":
                if_match = re.search(r"(?:,\s*|\s+|^)\bif(?:\s+|$)", token.val, flags=re.I)
                if if_match:
                    then_tail = token.val[: if_match.start()].strip().rstrip(",").strip()
                    cond_head = token.val[if_match.end() :].strip()
                    then_tokens = pre_ow[:idx] + ([Tok("text", then_tail)] if then_tail else [])
                    cond_tokens = ([Tok("text", cond_head)] if cond_head else []) + pre_ow[idx + 1 :]
                    if then_tokens and cond_tokens:
                        # P03 #1: Option-narrowing (`<var>x</var> if <var>x</var> is given; otherwise <default>` -> `x.getD default`).
                        if (
                            len(then_tokens) == 1
                            and then_tokens[0].kind == "var"
                            and len(cond_tokens) == 2
                            and cond_tokens[0].kind == "var"
                            and cond_tokens[0].val == then_tokens[0].val
                            and cond_tokens[1].kind == "text"
                            and re.fullmatch(r"is\s+(?:given|non-?null|not\s+null)", cond_tokens[1].val.strip(), flags=re.I)
                            and self._var_type(then_tokens[0].val, env).startswith("Option ")
                        ):
                            return f"({self._var_expr(then_tokens[0].val, env)}.getD {self.compile_expr(else_tokens, env, line)})"
                        # P23: Sum-narrowing (`<v>'s <field> if <v> is a(n) <TypeA>; otherwise <v>` -> `match v with | .inl v => ... | .inr v => ...`).
                        if (
                            len(cond_tokens) == 3
                            and cond_tokens[0].kind == "var"
                            and cond_tokens[1].kind == "text"
                            and re.fullmatch(r"is(?:\s+not)?(?:\s+an?)?", cond_tokens[1].val.strip(), flags=re.I)
                            and cond_tokens[2].kind == "ref"
                        ):
                            sum_var = cond_tokens[0].val
                            sum_parts = self._split_sum_type(self._var_type(sum_var, env))
                            if sum_parts is not None:
                                ref_sym = self.registry.resolve_token(cond_tokens[2], line, required=False)
                                if ref_sym is not None:
                                    type_a, type_b = sum_parts
                                    ref_names = {
                                        self.registry.ref_for_lean(ref_sym),
                                        ref_sym.local_name,
                                        ref_sym.refined_type or "",
                                    }
                                    negated_sum = "not" in cond_tokens[1].val.lower()
                                    matches_a = any(n and (n == type_a or n.split(".")[-1] == type_a.split(".")[-1]) for n in ref_names)
                                    matches_b = any(n and (n == type_b or n.split(".")[-1] == type_b.split(".")[-1]) for n in ref_names)
                                    if matches_a or matches_b:
                                        v_expr = self._var_expr(sum_var, env)
                                        v_ident = sanitize_ident(sum_var)
                                        inl_env = dict(env)
                                        inl_env[sum_var] = v_ident
                                        inl_env[f"_ty_{sum_var}"] = type_a
                                        inl_env[f"_ty_{v_ident}"] = type_a
                                        inr_env = dict(env)
                                        inr_env[sum_var] = v_ident
                                        inr_env[f"_ty_{sum_var}"] = type_b
                                        inr_env[f"_ty_{v_ident}"] = type_b
                                        use_then_for_inl = (matches_a and not negated_sum) or (matches_b and negated_sum)
                                        inl_toks, inr_toks = (then_tokens, else_tokens) if use_then_for_inl else (else_tokens, then_tokens)
                                        inl_expr = self.compile_expr(inl_toks, inl_env, line)
                                        inr_expr = self.compile_expr(inr_toks, inr_env, line)
                                        return f"(match {v_expr} with | .inl {v_ident} => {inl_expr} | .inr {v_ident} => {inr_expr})"
                        cond_expr = self.compile_condition_tokens(cond_tokens, env, line)
                        then_expr = self.compile_expr(then_tokens, env, line)
                        else_expr = self.compile_expr(else_tokens, env, line)
                        return f"(if {cond_expr} then {then_expr} else {else_expr})"
        return None

    def _try_compile_tuple(self, tokens: list[Tok], env: dict[str, str], line: int) -> str | None:
        inner = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
        inner[0].val = inner[0].val[1:].strip()
        inner[-1].val = inner[-1].val[:-1].strip()
        inner = [token for token in inner if token.kind != "text" or token.val]
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        depth = 0
        for token in inner:
            if token.kind != "text":
                cur.append(token)
                continue
            buffer: list[str] = []
            for ch in token.val:
                if ch == "(":
                    depth += 1
                    buffer.append(ch)
                elif ch == ")":
                    depth = max(0, depth - 1)
                    buffer.append(ch)
                elif ch == "," and depth == 0:
                    s = "".join(buffer).strip()
                    if s:
                        cur.append(Tok("text", s))
                    if cur:
                        parts.append(cur)
                        cur = []
                    buffer = []
                else:
                    buffer.append(ch)
            s = "".join(buffer).strip()
            if s:
                cur.append(Tok("text", s))
        if cur:
            parts.append(cur)
        if len(parts) >= 2:
            return "(" + ", ".join(self.compile_expr(part, env, line) for part in parts) + ")"
        return None

    @staticmethod
    def _is_single_paren_group(tokens: list[Tok]) -> bool:
        depth = 0
        opened = False
        for idx, token in enumerate(tokens):
            if token.kind != "text":
                continue
            for clause_idx, ch in enumerate(token.val):
                if ch == "(":
                    depth += 1
                    opened = True
                elif ch == ")":
                    depth -= 1
                    if depth == 0 and (idx < len(tokens) - 1 or clause_idx < len(token.val) - 1):
                        return False
        return opened and depth == 0

    @staticmethod
    def _is_byte_literal_seq(tokens: list[Tok]) -> bool:
        """True if `toks` consists of 2+ `byte` tokens separated only by whitespace/commas."""
        n_bytes = 0
        for token in tokens:
            if token.kind == "byte":
                n_bytes += 1
            elif token.kind == "text" and re.match(r"^[\s,]*$", token.val):
                continue
            else:
                return False
        return n_bytes >= 2

    def _try_compile_followed_by(self, tokens: list[Tok], env: dict[str, str], line: int) -> str | None:
        segments = self._split_followed_by_segments(tokens)
        if len(segments) < 2:
            return None
        seg_infos = [(segment, self._infer_tokens_type(segment, env, line)) for segment in segments]
        is_byte_concat = any(
            lean_type in ("UInt8", "List UInt8") or (len(segment) == 1 and segment[0].kind == "byte")
            for segment, lean_type in seg_infos
        )
        parts: list[str] = []
        for segment, lean_type in seg_infos:
            if is_byte_concat:
                if len(segment) == 1 and segment[0].kind == "byte":
                    parts.append(f"[({segment[0].val} : UInt8)]")
                else:
                    expr = self.compile_expr(segment, env, line)
                    parts.append(f"[{expr}]" if lean_type == "UInt8" else expr)
            else:
                if len(segment) == 1 and segment[0].kind == "cp":
                    parts.append(lean_str(chr(int(segment[0].meta["int"]))))
                else:
                    expr = self.compile_expr(segment, env, line)
                    if lean_type == "Char":
                        parts.append(f"(String.singleton {expr})")
                    elif lean_type and self.registry.find_refined_type(lean_type) is not None:
                        parts.append(expr if expr.endswith(".val") else f"{self._atom_arg(expr)}.val")
                    elif lean_type and (wrapper_sym := self.registry.find_wrapper_type(lean_type)) is not None:
                        suffix = ".val.val" if (wrapper_sym.refined_base and self.registry.find_refined_type(wrapper_sym.refined_base) is not None) else ".val"
                        parts.append(expr if expr.endswith(suffix) else f"{self._atom_arg(expr)}{suffix}")
                    else:
                        parts.append(expr)
        return "(" + " ++ ".join(parts) + ")"

    def _try_compile_bracket_index(self, tokens: list[Tok], env: dict[str, str], line: int) -> str | None:
        """Compile `<var>[<idx_expr>]` ONLY if the closing `]` is at the very end of `toks`."""
        # Verify closing `]` is at the end of `toks` (no trailing `+`, `×`, etc.)
        if tokens[-1].kind != "text" or not tokens[-1].val.rstrip().endswith("]"):
            return None
        seq_expr = self._var_expr(tokens[0].val, env)
        seq_type = self._var_type(tokens[0].val, env)
        # Single token `[0]`
        if len(tokens) == 2:
            index_match = re.match(r"^\[(\d+)\]$", tokens[1].val.strip())
            if index_match:
                idx_s = index_match.group(1)
                if "×" in seq_type:
                    # Lean 1-based product projections (`.1`, `.2`, ...) for 0-based spec tuple indexing
                    return f"({seq_expr}.{int(idx_s) + 1})"
                if seq_like_elem_type(seq_type, self.registry) is not None:
                    return f"((Bikeshed2Lean.SeqLike.toList {self._atom_arg(seq_expr)})[{idx_s}]!)"
                return f"({seq_expr}.toList[{idx_s}]!)" if seq_type == "String" else f"({seq_expr}[{idx_s}]!)"
            return None
        # Check no `]` appears before the last token (otherwise it's `a[i] + b[j]`!)
        for mid in tokens[1:-1]:
            if mid.kind == "text" and "]" in mid.val:
                return None
        # Strip opening `[` from toks[1] and closing `]` from toks[-1]
        inner = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens[1:]]
        inner[0].val = inner[0].val.lstrip()[1:].strip()
        inner[-1].val = inner[-1].val.rstrip()[:-1].strip()
        inner = [token for token in inner if token.kind != "text" or token.val]
        if not inner:
            return None
        idx_expr = self.compile_expr(inner, env, line)
        idx_type = self._infer_tokens_type(inner, env, line)
        if idx_type == "Option Nat":
            idx_expr = f"({idx_expr}.getD 0)"
        elif idx_type == "Int":
            idx_expr = f"({idx_expr}.toNat)"
        if seq_type == "String":
            return f"({seq_expr}.toList[{idx_expr}]!)"
        if seq_like_elem_type(seq_type, self.registry) is not None:
            return f"((Bikeshed2Lean.SeqLike.toList {self._atom_arg(seq_expr)})[{idx_expr}]!)"
        return f"({seq_expr}[{idx_expr}]!)"

    def _coerce_nat_arith_operand(self, expr: str, tokens: list[Tok], env: dict[str, str], line: int) -> str:
        lean_type = self._infer_tokens_type(tokens, env, line)
        if lean_type == "Option Nat":
            return f"({expr}.getD 0)"
        if lean_type == "Option Char":
            return f"(({expr}.getD '\\x00').toNat)"
        if lean_type == "Option UInt8":
            return f"(({expr}.getD 0).toNat)"
        if lean_type == "Char" or is_char_like_type(lean_type, env):
            return char_to_nat_expr(expr, lean_type, env)
        if uint_bound(lean_type) is not None:
            if len(tokens) == 1 and tokens[0].kind == "byte":
                # Hex numeral like `0x10` in `value × 0x10` or `0x10^(length - 1)` is polymorphic `OfNat`!
                return f"({expr} : Nat)"
            return f"({expr}.toNat)"
        return expr

    def _try_compile_arith(self, tokens: list[Tok], env: dict[str, str], line: int) -> str | None:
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
            for idx, token in enumerate(tokens):
                if token.kind != "text":
                    continue
                text = token.val
                pos = 0
                cur_depth = depth
                while pos < len(text):
                    ch = text[pos]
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
                            match = re.match(op_pat, text[pos:])
                            if not match:
                                continue
                            start_match = pos
                            end_match = pos + match.end()
                            # Avoid splitting hyphenated words like `code-point` or negative literal `-1`
                            if lean_op == "-" and start_match > 0 and end_match < len(text) and text[start_match - 1].isalpha() and text[end_match].isalpha():
                                continue
                            pre = text[:start_match].strip()
                            post = text[end_match:].strip()
                            lhs_token = tokens[:idx] + ([Tok("text", pre)] if pre else [])
                            rhs_token = ([Tok("text", post)] if post else []) + tokens[idx + 1 :]
                            if lhs_token and rhs_token:
                                best_match = (idx, start_match, end_match, lean_op)
                                pos = end_match
                                matched_here = True
                                break
                        if matched_here:
                            continue
                    pos += 1
                depth = cur_depth
            if best_match is not None:
                idx, start_match, end_match, lean_op = best_match
                text = tokens[idx].val
                pre = text[:start_match].strip()
                post = text[end_match:].strip()
                lhs_token = tokens[:idx] + ([Tok("text", pre)] if pre else [])
                rhs_token = ([Tok("text", post)] if post else []) + tokens[idx + 1 :]
                lhs = self.compile_expr(lhs_token, env, line)
                rhs = self.compile_expr(rhs_token, env, line)
                if lean_op == "-" and env.get("_int_arith") == "1":
                    return f"(({lhs} : Int) - ({rhs} : Int))"
                lhs = self._coerce_nat_arith_operand(lhs, lhs_token, env, line)
                rhs = self._coerce_nat_arith_operand(rhs, rhs_token, env, line)
                return f"({lhs} {lean_op} {rhs})"
        return None

    def _compile_possessive(self, tokens: list[Tok], env: dict[str, str], line: int) -> str:
        """Compile single or chained possessives (`a's b`, `a's b's c`, `a's b[0]`)."""
        obj_expr = self._var_expr(tokens[0].val, env)
        obj_type = self._var_type(tokens[0].val, env)
        sm_field = env.get(f"_sm_env_field_{tokens[0].val}")
        if sm_field and len(tokens) >= 2:
            head_prop = re.sub(r"^'s\s*", "", tokens[1].val).strip().lower() if tokens[1].kind == "text" else ""
            if head_prop not in ("errors", "result", "env", "parse outcome"):
                obj_expr = f"{obj_expr}.env.{sm_field}"
                obj_type = env.get(f"_sm_env_type_{tokens[0].val}", obj_type)
        return self._compile_possessive_from(obj_expr, obj_type, tokens[1:], env, line)

    def _compile_possessive_from(
        self,
        obj_expr: str,
        obj_type: str,
        tail_tokens: list[Tok],
        env: dict[str, str],
        line: int,
    ) -> str:
        rest = [Tok("text", re.sub(r"^'s\s*", "", tail_tokens[0].val).strip())] + tail_tokens[1:]
        rest = [token for token in rest if token.kind != "text" or token.val]
        if not rest:
            raise CompileError(f"Empty possessive access on {obj_expr}", source=self.source, line=line)

        # Split chained `'s` segments: e.g. `[ref(tag), text("'s"), ref(default val)]` -> `[[ref(tag)], [ref(default val)]]`
        segments: list[list[Tok]] = []
        cur: list[Tok] = []
        for token in rest:
            if token.kind == "text" and "'s" in token.val:
                parts = re.split(r"'s(?:\s+|$)", token.val)
                for part_idx, part in enumerate(parts):
                    if part_idx > 0:
                        if cur:
                            segments.append(cur)
                            cur = []
                    if part.strip():
                        cur.append(Tok("text", part.strip()))
            else:
                cur.append(token)
        if cur:
            segments.append(cur)

        cur_expr = obj_expr
        cur_type = obj_type
        for segment in segments:
            # Handle trailing `[0]` / `[idx]` attached to the property (`rec's items[0]`)
            idx_suffix: list[Tok] | None = None
            if len(segment) >= 2 and segment[-1].kind == "text" and segment[-1].val.startswith("[") and segment[-1].val.endswith("]"):
                idx_suffix = [segment[-1]]
                segment = segment[:-1]
            elif len(segment) >= 3 and segment[-1].kind == "text" and segment[-1].val.endswith("]"):
                # Find opening `[`
                bracket_idx = next((k for k, x in enumerate(segment) if x.kind == "text" and x.val.startswith("[")), None)
                if bracket_idx is not None and bracket_idx > 0:
                    idx_suffix = segment[bracket_idx:]
                    segment = segment[:bracket_idx]

            cur_expr, cur_type = self._apply_possessive_step(cur_expr, cur_type, segment, env, line)
            if idx_suffix is not None:
                cur_sum = self.registry.find_sum_type(cur_type)
                if cur_sum is not None:
                    list_ctor = next((ctor for ctor in (cur_sum.ctors or []) if ctor.is_list), None)
                    if list_ctor is not None and list_ctor.payload_type:
                        cur_expr = self.project_sum_list(cur_sum, cur_expr, env)
                        cur_type = list_ctor.payload_type
                if len(idx_suffix) == 1:
                    index_match = re.match(r"^\[(\d+)\]$", idx_suffix[0].val.strip())
                    if index_match:
                        cur_expr = f"({cur_expr}[{index_match.group(1)}]!)"
                        if cur_type.startswith("List "):
                            cur_type = cur_type[5:].strip()
                        else:
                            cur_type = ""
                        continue
                inner = [Tok(x.kind, x.val, dict(x.meta)) for x in idx_suffix]
                inner[0].val = inner[0].val.lstrip()[1:].strip()
                inner[-1].val = inner[-1].val.rstrip()[:-1].strip()
                inner = [x for x in inner if x.kind != "text" or x.val]
                idx_expr = self.compile_expr(inner, env, line)
                cur_expr = f"({cur_expr}[{idx_expr}]!)"
                cur_type = cur_type[5:].strip() if cur_type.startswith("List ") else ""
        return cur_expr

    def _apply_possessive_step(
        self,
        obj_expr: str,
        obj_type: str,
        segment: list[Tok],
        env: dict[str, str],
        line: int,
    ) -> tuple[str, str]:
        # Unwrap `Option T` when accessing a field/property of `T` (e.g. `base's tag` where `base : Option Record`)
        eff_expr = obj_expr
        eff_type = obj_type
        if eff_type.startswith("Option "):
            eff_expr = f"({obj_expr}.getD default)"
            eff_type = eff_type[len("Option ") :].strip()

        if segment and segment[0].kind == "ref":
            ref_symbol = self.registry.resolve_token(segment[0], line, required=False)
            if ref_symbol is not None:
                if ref_symbol.manual in ("id", "Function.id"):
                    return eff_expr, eff_type
                if ref_symbol.kind == "type" and f"_payload_{obj_expr}" in env:
                    return env[f"_payload_{obj_expr}"], env.get(f"_payload_ty_{obj_expr}", "")
                if ref_symbol.field_name:
                    field_expr = f"{eff_expr}.{ref_symbol.field_name}"
                    narrowed = env.get(f"_opt_unwrapped_{field_expr}")
                    if narrowed:
                        return narrowed, env.get(f"_opt_unwrapped_ty_{field_expr}", ref_symbol.type or ref_symbol.return_type)
                    return field_expr, (ref_symbol.type or ref_symbol.return_type)
                if ref_symbol.kind in ("lookup-table", "algorithm", "predicate", "alias"):
                    fn = self._function_name_for(ref_symbol)
                    effective_sum = self.registry.find_sum_type(eff_type)
                    if (
                        effective_sum is not None
                        and any(ctor.is_list for ctor in (effective_sum.ctors or []))
                        and not fn.startswith(f"{effective_sum.local_name}.")
                        and (
                            "list" in [f.lower() for f in ref_symbol.dfn_for]
                            or (
                                (exp_ps := explicit_params(ref_symbol.params))
                                and list_elem_type(exp_ps[0].type, self.registry) is not None
                            )
                        )
                    ):
                        eff_expr = self.project_sum_list(effective_sum, eff_expr, env)
                    context_args = [env[context_param.name] for context_param in ref_symbol.context_params if context_param.name in env and not fn.startswith(f"{context_param.name}.")]
                    context_prefix = (" ".join(context_args) + " ") if context_args else ""
                    extra_defs = self._trailing_local_default_args(ref_symbol, 1)
                    extra_suffix = (" " + " ".join(extra_defs)) if extra_defs else ""
                    return f"({fn} {context_prefix}{eff_expr}{extra_suffix})", (ref_symbol.return_type or ref_symbol.type)
                if ref_symbol.kind == "type" and ref_symbol.manual is not None:
                    extra_defs = self._trailing_local_default_args(ref_symbol, 1)
                    extra_suffix = (" " + " ".join(extra_defs)) if extra_defs else ""
                    return f"({ref_symbol.manual} {eff_expr}{extra_suffix})", (ref_symbol.return_type or ref_symbol.type)
        prop_text = " ".join(token.val.lower() for token in segment if token.kind in ("text", "ref")).strip()
        if prop_text in ("size", "length"):
            if eff_type == "String":
                return f"({eff_expr}.toList.length)", "Nat"
            effective_sum = self.registry.find_sum_type(eff_type)
            if effective_sum is not None:
                return f"({self.project_sum_list(effective_sum, eff_expr, env)}.length)", "Nat"
            if seq_like_elem_type(eff_type, self.registry) is not None:
                return f"((Bikeshed2Lean.SeqLike.toList {self._atom_arg(eff_expr)}).length)", "Nat"
            return f"({eff_expr}.length)", "Nat"
        if prop_text == "code point length":
            return f"({to_chars_expr(eff_expr, eff_type, env, force_string_like=(eff_type != 'String'))}.length)", "Nat"
        if prop_text == "value":
            return f"({char_to_nat_expr(eff_expr, eff_type, env)})", "Nat"
        if prop_text == "indices":
            if seq_like_elem_type(eff_type, self.registry) is not None:
                return f"(List.range (Bikeshed2Lean.SeqLike.toList {self._atom_arg(eff_expr)}).length)", "List Nat"
            return f"(List.range {eff_expr}.length)", "List Nat"
        if prop_text == "last item":
            seq_like_elem_type_val = seq_like_elem_type(eff_type, self.registry)
            if seq_like_elem_type_val is not None:
                return f"((Bikeshed2Lean.SeqLike.toList {self._atom_arg(eff_expr)}).getLast!)", seq_like_elem_type_val
            return f"({eff_expr}.getLast!)", self._container_elem_type(eff_type)
        if prop_text == "first item":
            seq_like_elem_type_val = seq_like_elem_type(eff_type, self.registry)
            if seq_like_elem_type_val is not None:
                return f"((Bikeshed2Lean.SeqLike.toList {self._atom_arg(eff_expr)}).head!)", seq_like_elem_type_val
            return f"({eff_expr}.head!)", self._container_elem_type(eff_type)
        if prop_text == "first two code points":
            return f"(String.ofList ({eff_expr}.toList.take 2))", "String"
        ordinal_match = re.match(r"^(first|second|third|fourth|fifth)\s+code\s+point$", prop_text)
        if ordinal_match:
            return f"({eff_expr}.toList[{_ORDINAL_IDX[ordinal_match.group(1)]}]?)", "Option Char"
        struct_symbol = self.registry.find_by_type_name(eff_type) if eff_type else None
        if struct_symbol and struct_symbol.fields:
            for field_name in struct_symbol.fields:
                if field_name.name.lower() == sanitize_ident(prop_text).lower():
                    return f"{eff_expr}.{field_name.name}", field_name.type
        raise CompileError(f"Unrecognized possessive property '{prop_text}' on '{obj_expr}'", source=self.source, line=line)

    def _try_compile_call(self, tokens: list[Tok], env: dict[str, str], line: int) -> str | None:
        # Pattern A: `parsing <arg> as a[n] <algo-ref>` (e.g. `parsing tok as a [radix number]`)
        if tokens and tokens[0].kind == "text" and re.match(r"^parsing\b", tokens[0].val, flags=re.I):
            as_tokens = self._tokens_after_regex(tokens, r"\bas(?:\s+an?)?\b")
            arg_part = self._tokens_before_regex(tokens, r"\bas(?:\s+an?)?\b")
            if as_tokens and as_tokens[0].kind == "ref" and arg_part:
                ref_symbol = self.registry.resolve_token(as_tokens[0], line, required=False)
                if ref_symbol is not None and ref_symbol.kind in ("algorithm", "predicate"):
                    if arg_part[0].kind == "text":
                        cleaned = re.sub(r"^parsing(?:\s+|$)", "", arg_part[0].val, flags=re.I).strip()
                        arg_part = ([Tok("text", cleaned)] if cleaned else []) + arg_part[1:]
                    if arg_part:
                        context_args = [env[context_param.name] for context_param in ref_symbol.context_params if context_param.name in env]
                        compiled_arg_expr = self.compile_expr(arg_part, env, line)
                        return f"({self._function_name_for(ref_symbol)} {' '.join(context_args + [compiled_arg_expr])})"

        # Pattern B: `[result of] [running] <owner>'s <member-ref> on/with <args...>`
        pos_call = self._match_member_call_prefix(tokens, line)
        pre_owner_arg: tuple[str, str] | None = None
        if pos_call is not None:
            owner_token, member_symbol, rest_args = pos_call
            owner_expr = self.compile_expr([owner_token], env, line)
            owner_type = self._infer_tokens_type([owner_token], env, line)
            if member_symbol.field_name and member_symbol.kind not in ("algorithm", "predicate", "lookup-table", "alias"):
                rest_exprs = [
                    self.compile_expr([x], env, line)
                    for x in rest_args
                    if x.kind in ("var", "code", "cp", "byte")
                ]
                return f"({owner_expr}.{member_symbol.field_name}" + (f" {' '.join(rest_exprs)}" if rest_exprs else "") + ")"
            call_symbol = member_symbol
            arg_tokens = list(rest_args)
            pre_owner_arg = (owner_expr, owner_type)
        else:
            # Find primary callable `<ref>` at index 0 or after `result of [running [the]]` / `running [the]` / `value of`
            call_idx: int | None = None
            call_symbol = None
            for idx, inner_token in enumerate(tokens):
                if inner_token.kind == "ref":
                    prefix_text = " ".join(x.val.lower() for x in tokens[:idx] if x.kind == "text").strip()
                    prefix_non_text = [x for x in tokens[:idx] if x.kind != "text"]
                    if prefix_non_text:
                        break
                    if prefix_text and not re.match(r"^(?:result\s+of(?:\s+running(?:\s+the)?)?|running(?:\s+the)?|value\s+of)$", prefix_text):
                        break
                    ref_symbol = self.registry.resolve_token(inner_token, line, required=False)
                    if ref_symbol is not None and ref_symbol.kind in ("algorithm", "predicate", "lookup-table", "alias", "state-machine"):
                        call_idx = idx
                        call_symbol = ref_symbol
                        break
            if call_idx is None or call_symbol is None:
                return None
            arg_tokens = list(tokens[call_idx + 1 :])

        # Strip trailing `, exclusive` / `, inclusive`
        if arg_tokens and arg_tokens[-1].kind == "text":
            cleaned_tail = re.sub(r",?\s*(?:inclusive|exclusive)\s*$", "", arg_tokens[-1].val, flags=re.I).strip()
            if cleaned_tail:
                arg_tokens[-1] = Tok("text", cleaned_tail)
            else:
                arg_tokens.pop()

        fn_name = self._function_name_for(call_symbol)
        args: list[str] = []
        for context_param in call_symbol.context_params:
            if context_param.name in env and not fn_name.startswith(f"{context_param.name}."):
                args.append(env[context_param.name])

        arg_text = " ".join(inner_token.val.lower() for inner_token in arg_tokens if inner_token.kind == "text")
        context_names = {context_param.name for context_param in call_symbol.context_params}
        explicit_param_list = [param for param in call_symbol.params if not param.implicit and not param.instance and param.name not in context_names]
        required_explicit_params = [param for param in explicit_param_list if not is_proof_param(param) and param.default is None and not param.optional]
        sl_map_call, _ = extract_text_typeclasses(call_symbol.params)
        impl_names_call = {param.name for param in call_symbol.params if param.implicit and param.name}

        def _coerce_string_char_list(arg_expr_str: str, src_type: str, dst_type: str) -> tuple[str, str]:
            if list_elem_type(dst_type, self.registry) == "Char":
                if src_type == "String":
                    return f"({arg_expr_str}.toList)", "List Char"
                src_refined = self.registry.find_refined_type(src_type)
                if src_refined is not None and (src_refined.refined_base or "String") == "String":
                    return f"({arg_expr_str}.val.toList)", "List Char"
            elif dst_type == "String" and list_elem_type(src_type, self.registry) == "Char":
                return f"(String.ofList {arg_expr_str})", "String"
            return arg_expr_str, src_type

        # Special case: `a [clone] of <expr>` where `call_sym` expects `List α` and `<expr>` is a non-generic nominal type (e.g. sum type / struct)
        if call_symbol.local_name.lower().endswith("clone") and arg_tokens:
            sub_tokens = self._tokens_after_regex(arg_tokens, r"\bof\b") if "of" in arg_text else arg_tokens
            if sub_tokens:
                sub_expr = self.compile_expr(sub_tokens, env, line)
                sub_type = self._infer_tokens_type(sub_tokens, env, line)
                if sub_type and " " not in sub_type and sub_type != "String":
                    return sub_expr
                return f"({self._function_name_for(call_symbol)} {sub_expr})"

        # Single-argument nested expression:
        # `of the result of [running] <inner>`, `on the <algo2> of <arg>`, or `<arg> with its leading ... removed`
        if pre_owner_arg is None and len(required_explicit_params) <= 1 and arg_tokens:
            if re.search(r"\bresult\s+of\b", arg_text) or (
                any(inner_token.kind == "ref" and self._is_callable_ref(inner_token, line) for inner_token in arg_tokens)
                and re.search(r"\b(?:on|of)\b", arg_text)
            ) or ("with its leading" in arg_text and "removed" in arg_text):
                sub_tokens = arg_tokens
                if sub_tokens and sub_tokens[0].kind == "text":
                    cleaned = re.sub(r"^(?:on|of|with)(?:\s+the)?(?:\s+|$)", "", sub_tokens[0].val, flags=re.I).strip()
                    sub_tokens = ([Tok("text", cleaned)] if cleaned else []) + sub_tokens[1:]
                if sub_tokens:
                    sub_expr = self.compile_expr(sub_tokens, env, line)
                    sub_type = self._infer_tokens_type(sub_tokens, env, line)
                    if explicit_param_list:
                        sub_expr, sub_type = _coerce_string_char_list(sub_expr, sub_type, explicit_param_list[0].type)
                        sub_expr, sub_type = self._coerce_narrowed_string_like(sub_expr, sub_type, explicit_param_list[0].type, env)
                        sub_expr, sub_type = self._coerce_seq_like(sub_expr, sub_type, explicit_param_list[0].type)
                        sub_expr, _ = self._coerce_call_arg_basic(sub_expr, sub_type, explicit_param_list[0].type)
                    args.append(sub_expr)
                    args.extend(self._trailing_local_default_args(call_symbol, 1))
                    return f"({self._function_name_for(call_symbol)} {' '.join(args)})"

        # Structured prepositional clauses (`from <e1> with length <e2> within <e3>`, `from <ptr> to the end of <input>`)
        if pre_owner_arg is None and re.search(r"\b(?:from|with\s+length|within)\b", arg_text) and (
            re.search(r"\b(?:with\s+length|to\s+the\s+end\s+of|to|within)\b", arg_text)
        ):
            segments = self._split_prep_args(arg_tokens)
            if len(segments) >= 2:
                use_named = (
                    call_symbol.manual is None
                    and len(segments) <= len(explicit_param_list)
                    and len({param.name for param in explicit_param_list[: len(segments)]}) == len(segments)
                    and all(bool(param.name) and param.name != "_" for param in explicit_param_list[: len(segments)])
                )
                for split_idx, segment in enumerate(segments):
                    subject_expr = self.compile_expr(segment, env, line)
                    seq_type = self._infer_tokens_type(segment, env, line)
                    if split_idx < len(explicit_param_list):
                        if explicit_param_list[split_idx].type == "Nat" and seq_type == "Int":
                            subject_expr = f"({subject_expr}.toNat)"
                        else:
                            subject_expr, seq_type = self._coerce_narrowed_string_like(subject_expr, seq_type, explicit_param_list[split_idx].type, env)
                            subject_expr, _ = self._coerce_seq_like(subject_expr, seq_type, explicit_param_list[split_idx].type)
                    if use_named:
                        args.append(f"({explicit_param_list[split_idx].name} := {subject_expr})")
                    else:
                        args.append(subject_expr)
                args.extend(self._trailing_local_default_args(call_symbol, len(segments)))
                return f"({self._function_name_for(call_symbol)} {' '.join(args)})"

        # General positional argument extraction
        i = 0
        n_args = len(arg_tokens)
        pos_idx = 0
        pos_arg_types: list[str] = []
        pos_arg_exprs: list[str] = []
        pos_arg_code_point_int: list[int | None] = []

        def add_pos_arg(expr: str, lean_type: str, cp_int: int | None = None) -> None:
            nonlocal pos_idx
            args.append(expr)
            pos_arg_exprs.append(expr)
            pos_arg_types.append(lean_type)
            pos_arg_code_point_int.append(cp_int)
            pos_idx += 1

        if pre_owner_arg is not None:
            owner_expr, owner_type = pre_owner_arg
            if explicit_param_list:
                owner_expr, owner_type = self._coerce_narrowed_string_like(owner_expr, owner_type, explicit_param_list[0].type, env)
                owner_expr, owner_type = self._coerce_seq_like(owner_expr, owner_type, explicit_param_list[0].type)
            add_pos_arg(owner_expr, owner_type)

        while i < n_args:
            token = arg_tokens[i]
            # `<a>this</a>'s <slot-ref>` or `<const-ref>'s <member-ref>`
            if (
                token.kind == "ref"
                and i + 2 < n_args
                and arg_tokens[i + 1].kind == "text"
                and arg_tokens[i + 1].val.lstrip().startswith("'s")
                and arg_tokens[i + 2].kind == "ref"
            ):
                base_symbol = self.registry.resolve_token(token, line, required=False)
                slot_symbol = self.registry.resolve_token(arg_tokens[i + 2], line, required=False)
                if base_symbol is not None and base_symbol.manual == "this" and slot_symbol is not None and slot_symbol.manual:
                    add_pos_arg(self._var_expr(slot_symbol.manual, env), self._var_type(slot_symbol.manual, env))
                    i += 3
                    continue
                if base_symbol is not None and base_symbol.manual != "this":
                    owner_expr_part = self.compile_expr([token], env, line)
                    owner_type_part = self._infer_tokens_type([token], env, line)
                    arg_expr, arg_type = self._apply_possessive_step(owner_expr_part, owner_type_part, [arg_tokens[i + 2]], env, line)
                    add_pos_arg(arg_expr, arg_type)
                    i += 3
                    continue
            # `<var> as a [string]`
            if (
                token.kind == "var"
                and i + 2 < n_args
                and arg_tokens[i + 1].kind == "text"
                and re.match(r"^\s*as\s+a\s*$", arg_tokens[i + 1].val, flags=re.I)
                and arg_tokens[i + 2].kind == "ref"
                and (arg_tokens[i + 2].lt or arg_tokens[i + 2].val).lower() == "string"
            ):
                add_pos_arg(f"(String.singleton {self._var_expr(token.val, env)})", "String")
                i += 3
                continue
            # `<var> <unary-bool-pred-ref>` (e.g. `item is not active`)
            if token.kind == "var" and i + 1 < n_args and arg_tokens[i + 1].kind == "ref":
                pred_symbol = self.registry.resolve_token(arg_tokens[i + 1], line, required=False)
                if pred_symbol is not None and pred_symbol.kind in ("predicate", "alias") and pred_symbol.return_type == "Bool":
                    var_expr_arg = self._coerce_arg_for_param(self._var_expr(token.val, env), [token], pred_symbol, env, line)
                    add_pos_arg(f"({self._function_name_for(pred_symbol)} {var_expr_arg})", "Bool")
                    i += 2
                    continue
            # `<var>'s <ref>['s <ref>...]` possessive
            if (
                token.kind == "var"
                and i + 2 < n_args
                and arg_tokens[i + 1].kind == "text"
                and arg_tokens[i + 1].val.lstrip().startswith("'s")
                and arg_tokens[i + 2].kind == "ref"
            ):
                end_i = i + 3
                while (
                    end_i + 1 < n_args
                    and arg_tokens[end_i].kind == "text"
                    and arg_tokens[end_i].val.lstrip().startswith("'s")
                    and arg_tokens[end_i + 1].kind == "ref"
                ):
                    end_i += 2
                arg_expr = self._compile_possessive(arg_tokens[i:end_i], env, line)
                arg_type = self._infer_tokens_type(arg_tokens[i:end_i], env, line)
                if pos_idx < len(explicit_param_list):
                    arg_expr, arg_type = self._coerce_narrowed_string_like(arg_expr, arg_type, explicit_param_list[pos_idx].type, env)
                    arg_expr, arg_type = self._coerce_seq_like(arg_expr, arg_type, explicit_param_list[pos_idx].type)
                    arg_expr, arg_type = self._coerce_call_arg_basic(arg_expr, arg_type, explicit_param_list[pos_idx].type)
                add_pos_arg(arg_expr, arg_type)
                i = end_i
                continue
            # `<var>[<idx_expr>]` bracketed index argument (e.g. `running <algo> with <seq>[<i> + 1] and <seq>[<i> + 2]`)
            if (
                token.kind == "var"
                and i + 1 < n_args
                and arg_tokens[i + 1].kind == "text"
                and arg_tokens[i + 1].val.lstrip().startswith("[")
            ):
                close_idx: int | None = None
                close_pos = -1
                for scan_j in range(i + 1, n_args):
                    if arg_tokens[scan_j].kind == "text" and "]" in arg_tokens[scan_j].val:
                        close_idx = scan_j
                        close_pos = arg_tokens[scan_j].val.index("]")
                        break
                if close_idx is not None:
                    bracket_toks = list(arg_tokens[i:close_idx])
                    close_head = arg_tokens[close_idx].val[: close_pos + 1]
                    close_tail = arg_tokens[close_idx].val[close_pos + 1 :].strip()
                    bracket_toks.append(Tok("text", close_head))
                    idx_compiled = self._try_compile_bracket_index(bracket_toks, env, line)
                    if idx_compiled is not None:
                        seq_ty = self._var_type(token.val, env)
                        elem_ty = (
                            seq_like_elem_type(seq_ty, self.registry)
                            or list_elem_type(seq_ty, self.registry)
                            or ("Char" if seq_ty == "String" else "")
                        )
                        if pos_idx < len(explicit_param_list):
                            idx_compiled, elem_ty = self._coerce_call_arg_basic(idx_compiled, elem_ty, explicit_param_list[pos_idx].type)
                        add_pos_arg(idx_compiled, elem_ty)
                        if close_tail:
                            arg_tokens = list(arg_tokens[:close_idx]) + [Tok("text", close_tail)] + list(arg_tokens[close_idx + 1 :])
                            n_args = len(arg_tokens)
                            i = close_idx
                        else:
                            i = close_idx + 1
                        continue
            # `<var>'s <plain-prop>`
            if (
                token.kind == "var"
                and i + 1 < n_args
                and arg_tokens[i + 1].kind == "text"
                and re.match(r"^\s*'s\s+\S+", arg_tokens[i + 1].val)
            ):
                prop_match = re.match(r"^\s*'s\s+(size|length|value|indices|last\s+item|first\s+item|code\s+point\s+length)\b", arg_tokens[i + 1].val, flags=re.I)
                if prop_match:
                    arg_expr = self._compile_possessive([token, Tok("text", f"'s {prop_match.group(1)}")], env, line)
                    add_pos_arg(arg_expr, "Nat" if prop_match.group(1) in ("size", "length", "value", "code point length") else "")
                    i += 2
                    continue
            if token.kind == "var":
                if env.get(f"_type_var_{sanitize_ident(token.val)}") == "1":
                    i += 1
                    continue
                arg_expr = self._var_expr(token.val, env)
                arg_type = self._var_type(token.val, env)
                if pos_idx < len(explicit_param_list):
                    exp_type = explicit_param_list[pos_idx].type
                    if exp_type == "Char" and arg_type == "Option Char":
                        arg_expr = f"({arg_expr}.getD '\\x00')"
                    else:
                        arg_expr, arg_type = _coerce_string_char_list(arg_expr, arg_type, exp_type)
                        arg_expr, arg_type = self._coerce_narrowed_string_like(arg_expr, arg_type, exp_type, env)
                        arg_expr, arg_type = self._coerce_seq_like(arg_expr, arg_type, exp_type)
                        arg_expr, arg_type = self._coerce_call_arg_basic(arg_expr, arg_type, exp_type)
                        wrapper_symbol = self.registry.find_wrapper_type(arg_type)
                        if wrapper_symbol is not None and wrapper_symbol.refined_base and exp_type.split(".")[-1] == wrapper_symbol.refined_base.split(".")[-1]:
                            arg_expr = f"{arg_expr}.val"
                        else:
                            arg_expr = self._maybe_refine_expr(arg_expr, arg_type, exp_type, env)
                            arg_expr = self._maybe_widen_refinement(arg_expr, arg_type, exp_type)
                add_pos_arg(arg_expr, arg_type)
            elif token.kind == "code":
                add_pos_arg(lean_str(token.val), "String")
            elif token.kind == "cp":
                code_point_int = int(token.meta["int"])
                add_pos_arg(lean_char(code_point_int), "Char", cp_int=code_point_int)
            elif token.kind == "byte":
                add_pos_arg(f"0x{int(token.meta['int']):02X}", "UInt8")
            elif token.kind == "ref":
                arg_symbol = self.registry.resolve_token(token, line, required=False)
                if arg_symbol is not None:
                    if arg_symbol.manual == "c":
                        cond_expr = env.get("_c", "c")
                        cand_type = env.get("_ty_c", "Option Char")
                        if pos_idx < len(explicit_param_list) and explicit_param_list[pos_idx].type == "Char" and cand_type == "Option Char":
                            cond_expr = f"({cond_expr}.getD '\\x00')"
                            cand_type = "Char"
                        add_pos_arg(cond_expr, cand_type)
                    elif arg_symbol.ctor is not None and arg_symbol.kind != "type":
                        arg_expr = f"{arg_symbol.member_of}.{arg_symbol.ctor}" if arg_symbol.member_of else f".{arg_symbol.ctor}"
                        add_pos_arg(arg_expr, arg_symbol.member_of or arg_symbol.type)
                    elif arg_symbol.kind in ("const", "set"):
                        add_pos_arg(self._function_name_for(arg_symbol), arg_symbol.type or arg_symbol.return_type)
            elif token.kind == "text":
                low = token.val.strip().lower()
                if "the given value" in low or low == "given value":
                    given_var = env.get("_given_value", "newValue")
                    add_pos_arg(given_var, self._var_type(given_var, env) or "String")
                elif low in ("true", "false"):
                    add_pos_arg(low, "Bool")
                elif re.search(r"\b(?:and\s+)?(true|false)\b", low):
                    b_match = re.search(r"\b(true|false)\b", low)
                    assert b_match is not None
                    add_pos_arg(b_match.group(1), "Bool")
                elif re.match(
                    r"^(?:(?:and|by|with|to|from)\s+)?(one|two|three|four|five|\d+)(?:\s+(?:bytes?|code\s+points?|items?)(?:\s+(?:from|of|in))?)?\.?$",
                    low,
                ):
                    num_match = re.match(
                        r"^(?:(?:and|by|with|to|from)\s+)?(one|two|three|four|five|\d+)(?:\s+(?:bytes?|code\s+points?|items?)(?:\s+(?:from|of|in))?)?\.?$",
                        low,
                    )
                    assert num_match is not None
                    raw_n = num_match.group(1)
                    add_pos_arg(str(WORD_NUMS[raw_n]) if raw_n in WORD_NUMS else raw_n, "Nat")
                else:
                    bound_var_match = re.search(r"\b(?:on|of|with|to|from|in)\s+the\s+([A-Za-z_][A-Za-z0-9_]*)\b", token.val, flags=re.I)
                    if bound_var_match:
                        bound_var = bound_var_match.group(1)
                        if bound_var in env:
                            add_pos_arg(env[bound_var], self._var_type(bound_var, env))
                        elif bound_var.lower() in env:
                            add_pos_arg(env[bound_var.lower()], self._var_type(bound_var.lower(), env))
            i += 1

        # Polymorphic `[StringLike S C]` / `[CharLike C]` call-site dispatch:
        # promote narrowed/wrapped string arguments and adapt char arguments for non-`String` targets.
        context_arg_count = len(args) - len(pos_arg_exprs)
        sl_map, char_like_set = extract_text_typeclasses(call_symbol.params)
        if sl_map:
            val_exp_params = [param for param in explicit_param_list if not is_proof_param(param)]
            s_subst: dict[str, str] = {}
            for j, (arg_expr, arg_type) in enumerate(zip(pos_arg_exprs, pos_arg_types)):
                if j >= len(val_exp_params):
                    break
                param_type = val_exp_params[j].type.strip()
                if param_type in sl_map:
                    if self.registry.find_refined_type(arg_type) is None:
                        promoted = False
                        ref_hyp = env.get(f"_refined_hyp_{arg_expr}")
                        ref_type = env.get(f"_refined_ty_{arg_expr}")
                        if ref_hyp and ref_type:
                            refined_symbol = self.registry.find_refined_type(ref_type)
                            if refined_symbol is not None and (refined_symbol.refined_base or "String") == "String":
                                qualified_refined_type = self.registry.ref_for_lean_refined(refined_symbol)
                                wrapped = f"(⟨{arg_expr}, {ref_hyp}⟩ : {qualified_refined_type})"
                                args[context_arg_count + j] = wrapped
                                pos_arg_exprs[j] = wrapped
                                pos_arg_types[j] = qualified_refined_type
                                arg_type = qualified_refined_type
                                promoted = True
                        if not promoted:
                            wrapper_symbol = self.registry.find_wrapper_type(arg_type)
                            if wrapper_symbol is not None and wrapper_symbol.refined_base:
                                unwrapped = arg_expr if arg_expr.endswith(".val") else f"{arg_expr}.val"
                                args[context_arg_count + j] = unwrapped
                                pos_arg_exprs[j] = unwrapped
                                pos_arg_types[j] = wrapper_symbol.refined_base
                                arg_type = wrapper_symbol.refined_base
                    s_subst[param_type] = arg_type
            for k, (arg_expr, arg_type, code_point_val) in enumerate(zip(pos_arg_exprs, pos_arg_types, pos_arg_code_point_int)):
                if k >= len(val_exp_params):
                    break
                param_type = val_exp_params[k].type.strip()
                concrete_s = next(
                    (s_subst.get(s_var) for s_var, char_var in sl_map.items() if char_var == param_type and char_var in char_like_set),
                    None,
                )
                if concrete_s and concrete_s != "String":
                    if code_point_val is not None:
                        adapted = code_point_literal_expr(code_point_val, "Char", env, force_char_like=True)
                        args[context_arg_count + k] = adapted
                        pos_arg_exprs[k] = adapted
                    elif arg_type == "Char":
                        adapted = f"(CharLike.ofChar {arg_expr})"
                        args[context_arg_count + k] = adapted
                        pos_arg_exprs[k] = adapted

        # For `lean-manual` combinators whose omitted trailing defaulted params reference locally compiled
        # generated symbols, emit those defaults at the call site so `Prelude.lean` stays decoupled from `Generated.lean`.
        args.extend(self._trailing_local_default_args(call_symbol, len(pos_arg_exprs)))

        # Synthesize proof arguments for trailing `Assert:` proof parameters on `call_sym`
        value_params = [param for param in explicit_param_list if not is_proof_param(param)]
        proof_params = [param for param in explicit_param_list if is_proof_param(param)]
        if proof_params and len(required_explicit_params) <= len(pos_arg_exprs) <= len(value_params):
            param_map = {param.name: arg_expr for param, arg_expr in zip(value_params, pos_arg_exprs)}
            type_map = {param.name: arg_type for param, arg_type in zip(value_params, pos_arg_types)}
            for param_part in proof_params:
                args.append(self.synthesize_call_proof_arg(param_part.type, param_map, type_map, env))

        fn = self._function_name_for(call_symbol)
        if call_symbol.elem_fn and len(args) == 1:
            v_arg = next((inner_token.val for inner_token in arg_tokens if inner_token.kind == "var"), None)
            if v_arg and self._var_type(v_arg, env) in ("Char", "UInt8"):
                fn = call_symbol.elem_fn.split(".")[-1] if call_symbol.spec == self.registry.current_spec else call_symbol.elem_fn

        if args:
            return f"({fn} {' '.join(args)})"
        return fn

    def _trailing_local_default_args(self, call_symbol: Symbol, supplied_count: int) -> list[str]:
        """Emit omitted trailing defaults on `lean-manual` symbols when they reference locally generated symbols."""
        if call_symbol.manual is None:
            return []
        context_names = {context_param.name for context_param in call_symbol.context_params}
        value_params = [
            param
            for param in call_symbol.params
            if not param.implicit and not param.instance and not is_proof_param(param) and param.name not in context_names
        ]
        if supplied_count >= len(value_params):
            return []
        omitted = value_params[supplied_count:]
        if not all(param.default is not None for param in omitted):
            return []
        earlier_names = {param.name for param in value_params[:supplied_count] if param.name}
        # Never emit a default that references an earlier parameter name (not in scope at the call site).
        if any(
            re.search(rf"\b{re.escape(earlier_name)}\b", param.default or "")
            for param in omitted
            for earlier_name in earlier_names
        ):
            return []
        # Only emit when at least one omitted default references a locally compiled (non-manual) symbol,
        # so `Prelude.lean` does not have to depend on `Generated.lean`.
        local_gen_names = {
            name
            for local_symbol in self.registry.local_symbols.values()
            if local_symbol.manual is None
            for name in (local_symbol.local_name, local_symbol.lean_name)
            if name
        }
        if not any(
            re.search(rf"\b{re.escape(local_name)}\b", param.default or "")
            for param in omitted
            for local_name in local_gen_names
        ):
            return []
        out: list[str] = []
        for param in omitted:
            default_expr = (param.default or "").strip()
            out.append(default_expr if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", default_expr) else self._paren(default_expr))
        return out

    def _maybe_refine_expr(self, arg_expr: str, src_type: str, dst_type: str, env: dict[str, str]) -> str:
        """If `dst_ty` is a refinement type and `arg_expr` has an in-scope refinement proof, wrap `⟨arg_expr, h⟩`."""
        dst_ref = self.registry.find_refined_type(dst_type)
        if dst_ref is None:
            return arg_expr
        if self.registry.find_refined_type(src_type) is not None or self.registry.find_wrapper_type(src_type) is not None:
            return arg_expr
        h_ref = env.get(f"_refined_hyp_{arg_expr}")
        if h_ref:
            return f"⟨{arg_expr}, {h_ref}⟩"
        return arg_expr

    def _maybe_refine_arg(self, arg_expr: str, src_type: str, ref_symbol: Symbol, env: dict[str, str]) -> str:
        context_names = {context_param.name for context_param in ref_symbol.context_params}
        explicit_param_list = [param for param in ref_symbol.params if not param.implicit and not param.instance and not is_proof_param(param) and param.name not in context_names]
        if not explicit_param_list:
            return arg_expr
        return self._maybe_refine_expr(arg_expr, src_type, explicit_param_list[0].type, env)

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
        proof_type: str,
        param_map: dict[str, str],
        type_map: dict[str, str],
        env: dict[str, str],
    ) -> str:
        """Synthesize a Lean proof argument for a trailing `Assert:` proof parameter at a call site."""
        # Substitute formal param names with actual expressions
        goal = proof_type
        for param_name, aexpr in param_map.items():
            goal = re.sub(rf"\b{re.escape(param_name)}\b", aexpr, goal)
        # 0. Check in-scope proposition hypotheses (`_prop_<name>`) and theorem witnesses (`_witness_<idx>`) before tactic fallback.
        def _norm_prop(prop: str) -> str:
            s = re.sub(r"\s+", " ", self._strip_outer_parens(prop)).strip()
            s = re.sub(r"\(\s*([A-Za-z_][A-Za-z0-9_'.]*)\s*\)", r"\1", s)
            if self.registry.namespace:
                s = re.sub(rf"\b{re.escape(self.registry.namespace)}\.", "", s)
            return s

        norm_goal = _norm_prop(goal)
        for env_key, env_val in env.items():
            if env_key.startswith("_prop_") and _norm_prop(env_val) == norm_goal:
                return env_key[len("_prop_") :]
        if ".all " in goal:
            goal_all_tail = goal.split(".all ", 1)[-1].strip()
            for env_key, env_val in env.items():
                if not env_key.startswith("_witness_"):
                    continue
                w_parts = env_val.split("|", 2)
                if len(w_parts) != 3:
                    continue
                w_name, w_arg_ty, w_template = w_parts
                if ".all " in w_template and w_template.split(".all ", 1)[-1].strip() == goal_all_tail:
                    for v_k, v_e in env.items():
                        if v_k.startswith("_"):
                            continue
                        if env.get(f"_ty_{v_k}", "").split(".")[-1] == w_arg_ty.split(".")[-1]:
                            return f"({w_name} {v_e})"
        # 1. Non-empty check `Bikeshed2Lean.isIdentical (<x>) ("") = false` (or `(<x>).val ≠ ""`)
        #    when `x` comes from a wrapper type carrying `.nonEmpty` or a local non-empty hypothesis
        ident_goal = self._extract_is_identical_eq(goal)
        ne_expr: str | None = None
        is_ident_ne = False
        if ident_goal is not None and ident_goal[1] == '""' and ident_goal[2] == "false":
            ne_expr = self._strip_outer_parens(ident_goal[0])
            is_ident_ne = True
        else:
            nonempty_match = re.match(r"^\(?([A-Za-z_][A-Za-z0-9_'.]*)\)?\.val\s*(?:≠|!=)\s*\"\"$", goal.strip())
            if nonempty_match:
                ne_expr = f"{nonempty_match.group(1)}.val"
        if ne_expr is not None:
            x_expr = self._strip_outer_parens(ne_expr[:-4]) if ne_expr.endswith(".val") else ne_expr

            def _wrap_ne(proof_expr: str) -> str:
                if is_ident_ne:
                    if proof_expr.startswith("(by "):
                        return proof_expr
                    return f"(by simpa [Bikeshed2Lean.isIdentical] using {proof_expr})"
                return proof_expr if proof_expr.startswith("(") else f"({proof_expr})"

            def _refined_ne_proof(base_expr: str, ref_sym: Symbol) -> str:
                pred_fn = self.registry.ref_for_lean(ref_sym)
                if is_ident_ne:
                    return f"(by simpa [{pred_fn}, bne_iff_ne, Bikeshed2Lean.isIdentical] using {base_expr}.valid)"
                return f"(by simpa [{pred_fn}, bne_iff_ne] using {base_expr}.valid)"

            def _val_strip_chain(expr_s: str) -> list[str]:
                chain = [expr_s]
                cur = expr_s
                while cur.endswith(".val"):
                    cur = self._strip_outer_parens(cur[:-4])
                    chain.append(cur)
                return chain

            for param_name, aexpr in param_map.items():
                arg_clean = self._strip_outer_parens(aexpr)
                if arg_clean in (x_expr, ne_expr) or ne_expr in _val_strip_chain(arg_clean) or arg_clean in _val_strip_chain(ne_expr):
                    input_var_type = type_map.get(param_name, "")
                    if self.registry.find_wrapper_type(input_var_type) is not None:
                        base_wrapper = arg_clean[:-4] if arg_clean.endswith(".val") else arg_clean
                        return _wrap_ne(f"{base_wrapper}.nonEmpty")
                    if (ref_sym := self.registry.find_refined_type(input_var_type)) is not None:
                        base_ref = arg_clean[:-4] if arg_clean.endswith(".val") else arg_clean
                        return _refined_ne_proof(base_ref, ref_sym)
            nonempty_hyp = env.get(f"_nonempty_hyp_{x_expr}") or env.get(f"_nonempty_hyp_{ne_expr}")
            if nonempty_hyp:
                return _wrap_ne(nonempty_hyp)
            for candidate in _val_strip_chain(ne_expr):
                cand_ty = env.get(f"_ty_{candidate}", "")
                if self.registry.find_wrapper_type(cand_ty) is not None:
                    return _wrap_ne(f"{candidate}.nonEmpty")
                if (ref_sym := self.registry.find_refined_type(cand_ty)) is not None:
                    return _refined_ne_proof(candidate, ref_sym)
        # 2. Disjunction `A ∨ B ...` where a disjunct is syntactically reflexive
        #    (`X = X` or `Bikeshed2Lean.isIdentical (X) (X) = true`)
        disjs = [disjunct.strip() for disjunct in goal.split("∨")]
        if len(disjs) >= 2:
            for idx, disjunct in enumerate(disjs):
                cleaned_def = self._strip_outer_parens(disjunct)
                leaf_proof: str | None = None
                ident_def = self._extract_is_identical_eq(cleaned_def)
                if ident_def is not None and ident_def[2] == "true":
                    lhs_def = self._strip_outer_parens(ident_def[0])
                    rhs_def = self._strip_outer_parens(ident_def[1])
                    lhs_norm = re.sub(r"^some\s+\(([A-Za-z_][A-Za-z0-9_'.]*)\)$", r"some \1", lhs_def)
                    rhs_norm = re.sub(r"^some\s+\(([A-Za-z_][A-Za-z0-9_'.]*)\)$", r"some \1", rhs_def)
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
                    parts = [x.strip() for x in cleaned_def.split("=", 1)]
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
        # 2b. Implication `A → B` where `B` is syntactically reflexive (`X = X`)
        cleaned_goal = self._strip_outer_parens(goal)
        imp_parts = (
            self._split_top_level_op(cleaned_goal, "→")
            if self._split_top_level_op(cleaned_goal, "↔") is None
            else None
        )
        if imp_parts is not None and not self._has_top_level_binder_or_branch(imp_parts[0]):
            rhs_clean = self._strip_outer_parens(imp_parts[1])
            eq_parts = self._split_top_level_op(rhs_clean, "=")
            if (
                eq_parts is not None
                and eq_parts[0] == eq_parts[1]
                and eq_parts[0]
                and not self._has_top_level_binder_or_branch(eq_parts[0])
                and not self._has_top_level_lower_eq_op(eq_parts[0])
            ):
                return "(fun _ => rfl)"
        # 3. General tactic discharge using local context + struct predicates (`S.is<Ctor>` are `@[simp]`).
        # Try bare `simp_all +zetaDelta` first so unused simp defs never trigger `linter.unusedSimpArgs`.
        simp_defs: list[str] = []
        join_context = env.get("_active_join_props", "")
        for symbol in self.registry.local_symbols.values():
            if symbol.kind == "struct" and symbol.invariant_fn and symbol.invariant_fn not in simp_defs:
                if symbol.invariant_fn in goal:
                    simp_defs.append(symbol.invariant_fn)
            elif symbol.kind in ("predicate", "alias", "lookup-table") and symbol.local_name not in simp_defs:
                if any(token in goal for token in (symbol.local_name, symbol.local_name.split(".")[-1])) or (
                    join_context and symbol.local_name in join_context
                ):
                    simp_defs.append(symbol.local_name)
        opt_match = re.search(r"\(([A-Za-z_][A-Za-z0-9_']*)\.getD\s+default\)", goal)
        if opt_match:
            opt_v = opt_match.group(1)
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
        invariant_fn_name = env.get("_h_struct_inv", "")
        if opt_ro_vars and invariant_fn_name:
            # Prefer narrow sum-type clause deps first (e.g. `isTagged -> isList payload`), then goal-predicate clauses, then full deps
            sum_markers: list[str] = []
            for local_symbol in self.registry.local_symbols.values():
                if local_symbol.kind == "sum" and local_symbol.local_name not in sum_markers:
                    if any(
                        struct_symbol.kind == "struct"
                        and struct_symbol.invariant_fn == invariant_fn_name
                        and struct_symbol.fields
                        and any(field.type.split(".")[-1] == local_symbol.local_name for field in struct_symbol.fields)
                        for struct_symbol in self.registry.local_symbols.values()
                    ):
                        sum_markers.append(local_symbol.local_name)
            goal_deps = self.registry.collect_focused_invariant_deps([invariant_fn_name], list(simp_defs)) if simp_defs else []
            sum_deps = self.registry.collect_focused_invariant_deps([invariant_fn_name], sum_markers) if sum_markers else []
            focused_deps = self.registry.collect_focused_invariant_deps([invariant_fn_name], sum_markers + list(simp_defs))
            invariant_deps = self.registry.collect_transitive_pred_deps([invariant_fn_name])
            dep_tiers: list[list[str]] = []
            for cand_deps in (goal_deps, sum_deps, focused_deps, invariant_deps):
                if not cand_deps:
                    continue
                merged = list(simp_defs) + [dep for dep in cand_deps if dep not in simp_defs]
                if merged and merged not in dep_tiers:
                    dep_tiers.append(merged)
            dep_tiers.sort(key=len)
            for tier in dep_tiers:
                all_s = ", ".join(tier)
                for override_expr in opt_ro_vars:
                    arms.append(
                        f"(cases {override_expr} with "
                        f"| none => (first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); (try simp_all +zetaDelta); done)) "
                        f"| some value => (first | (simp_all +zetaDelta [{all_s}]; done) | (dup_prop_hyps; (try simp +zetaDelta [{all_s}] at *); (try simp_all +zetaDelta); done)))"
                    )
        # Fallback for disjunctions containing `<lhs> = <rhs>` or `Bikeshed2Lean.isIdentical (<lhs>) (<rhs>) = ...`
        # where `<lhs>` has custom non-`LawfulBEq` `BEq` (`cases _hc : <lhs>`)
        first_disj = self._strip_outer_parens(disjs[0]) if disjs else goal.strip()
        lhs_expr_fallback: str | None = None
        ident_fb = self._extract_is_identical_eq(first_disj)
        if ident_fb is not None:
            candidate_lhs = self._strip_outer_parens(ident_fb[0])
            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$", candidate_lhs):
                lhs_expr_fallback = candidate_lhs
        else:
            eq_lhs_match = re.match(r"^([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)\s*=", first_disj)
            if eq_lhs_match:
                lhs_expr_fallback = eq_lhs_match.group(1)
        if lhs_expr_fallback and len(disjs) >= 2:
            lhs_expr = lhs_expr_fallback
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
                f"((cases caseEq : {lhs_expr}) <;> (try simp_all +zetaDelta) <;> (try split) <;> (first | {' | '.join(case_close_arms)}))"
            )
        return f"(by first | {' | '.join(arms)})"

    def _maybe_widen_refinement(self, arg_expr: str, src_type: str, dst_type: str) -> str:
        """If `src_ty` and `dst_ty` are distinct refinement structures over `String`, synthesize a proof-carrying widening coercion."""
        src_ref = self.registry.find_refined_type(src_type)
        dst_ref = self.registry.find_refined_type(dst_type)
        if (
            src_ref is None
            or dst_ref is None
            or src_ref.refined_type == dst_ref.refined_type
            or (src_ref.refined_base or "String") != "String"
            or (dst_ref.refined_base or "String") != "String"
        ):
            return arg_expr
        preds = self.registry.collect_transitive_pred_deps([src_ref.local_name, dst_ref.local_name])
        uses_sl = False
        uses_char_like = False
        for pred_name in preds:
            pred_symbol = self.registry.by_local_name.get(pred_name)
            if pred_symbol is not None:
                string_like_map, text_tc_map = extract_text_typeclasses(pred_symbol.params)
                if string_like_map:
                    uses_sl = True
                if text_tc_map:
                    uses_char_like = True
        simp_items: list[str] = list(preds)
        if uses_sl:
            simp_items.append("Bikeshed2Lean.StringLike.toChars_string")
        if uses_char_like:
            simp_items.append("Bikeshed2Lean.CharLike.toNat_char")
        simp_items.extend(["List.all_eq_true", "Bool.and_eq_true", "decide_eq_true_eq"])
        return (
            f"(⟨({arg_expr}).val, by "
            f"have validProof := ({arg_expr}).valid; "
            f"simp only [{', '.join(simp_items)}] at validProof ⊢; "
            f"intro char charMem; have := validProof char charMem; omega⟩ : {dst_type})"
        )

    @staticmethod
    def _split_prep_args(tokens: list[Tok]) -> list[list[Tok]]:
        """Split prepositional argument clauses (`from`, `with length`, `to the end of`, `to`, `within`)."""
        prep_re = re.compile(r"\b(?:with\s+length|to\s+the\s+end\s+of|from|within|to)\b", flags=re.I)
        segments: list[list[Tok]] = []
        cur: list[Tok] = []
        for token in tokens:
            if token.kind != "text":
                cur.append(token)
                continue
            pos = 0
            for match in prep_re.finditer(token.val):
                pre = token.val[pos : match.start()].strip(" ,")
                if pre:
                    cur.append(Tok("text", pre))
                if cur:
                    segments.append(cur)
                    cur = []
                pos = match.end()
            remaining = token.val[pos:].strip(" ,")
            if remaining:
                cur.append(Tok("text", remaining))
        if cur:
            segments.append(cur)
        return segments

    @staticmethod
    def _tokens_before_regex(tokens: list[Tok], pat: str) -> list[Tok]:
        out: list[Tok] = []
        for token in tokens:
            if token.kind in ("text", "ref"):
                match = re.search(pat, token.val, flags=re.I)
                if match:
                    pre = token.val[: match.start()].strip()
                    if pre and token.kind == "text":
                        out.append(Tok("text", pre))
                    return out
            out.append(token)
        return out

    @staticmethod
    def _tokens_after_regex(tokens: list[Tok], pat: str) -> list[Tok]:
        for idx, token in enumerate(tokens):
            if token.kind in ("text", "ref"):
                match = re.search(pat, token.val, flags=re.I)
                if match:
                    post = token.val[match.end() :].strip()
                    return ([Tok("text", post)] if (post and token.kind == "text") else []) + tokens[idx + 1 :]
        return []


def clean_whitespace_lower(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip().lower()
