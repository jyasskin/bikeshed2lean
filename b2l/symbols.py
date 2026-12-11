"""Canonical cross-spec symbol registry and JSON manifest I/O."""

from __future__ import annotations

from dataclasses import dataclass, field
import json
from pathlib import Path
import re
from typing import Any

from bikeshed import lean as bs_lean
from bikeshed.h.tree import Element

from .dom import CompileError, LEAN_KEYWORDS, LoadedSpec, Tok, el_attr, extract_data_lean_attrs, lean_char, sanitize_ident


@dataclass
class ParamSpec:
    name: str
    type: str
    default: str | None = None
    optional: bool = False
    implicit: bool = False
    instance: bool = False
    raw_binder: str | None = None

    def to_lean_binder(self) -> str:
        if self.raw_binder:
            return self.raw_binder
        if self.instance:
            return f"[{self.type}]"
        if self.implicit:
            return f"{{{self.name} : {self.type}}}"
        if self.default is not None:
            return f"({self.name} : {self.type} := {self.default})"
        return f"({self.name} : {self.type})"

    def to_dict(self) -> dict[str, Any]:
        data: dict[str, Any] = {"name": self.name, "type": self.type}
        if self.default is not None:
            data["default"] = self.default
        if self.optional:
            data["optional"] = True
        if self.implicit:
            data["implicit"] = True
        if self.instance:
            data["instance"] = True
        if self.raw_binder:
            data["raw_binder"] = self.raw_binder
        return data

    @staticmethod
    def from_dict(data: dict[str, Any]) -> ParamSpec:
        return ParamSpec(
            name=str(data.get("name", "")),
            type=str(data.get("type", "")),
            default=data.get("default"),
            optional=bool(data.get("optional", False)),
            implicit=bool(data.get("implicit", False)),
            instance=bool(data.get("instance", False)),
            raw_binder=data.get("raw_binder"),
        )


def _split_top_level_commas(s: str) -> list[str]:
    parts: list[str] = []
    depth = 0
    start = 0
    for idx, ch in enumerate(s):
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            parts.append(s[start:idx].strip())
            start = idx + 1
    tail = s[start:].strip()
    if tail:
        parts.append(tail)
    return parts


def _propagate_keyword_renames(params: list[ParamSpec]) -> list[ParamSpec]:
    """Propagate keyword-escaping renames (e.g. `rec` → `rec_`) into subsequent dependent parameter types/defaults."""
    renamed: dict[str, str] = {}
    for param in params:
        if renamed:
            new_type = param.type
            new_default = param.default
            for old_name, new_name in renamed.items():
                pat = rf"(?<!\.)\b{re.escape(old_name)}\b"
                new_type = re.sub(pat, new_name, new_type)
                if new_default is not None:
                    new_default = re.sub(pat, new_name, new_default)
            if new_type != param.type or new_default != param.default:
                param.type = new_type
                param.default = new_default
                param.raw_binder = None
        if not param.implicit and not param.instance and param.name.endswith("_") and param.name[:-1] in LEAN_KEYWORDS:
            renamed[param.name[:-1]] = param.name
    return params


def parse_lean_params(signature: str) -> list[ParamSpec]:
    """Parse a Lean binder list like `{α : Type} [BEq α] (x : Nat) (y : Bool := false)` or comma-separated `x : Nat, y : Bool`."""
    params: list[ParamSpec] = []
    s = signature.strip()
    if not s:
        return params
    if s[0] not in "({[":
        for part in _split_top_level_commas(s):
            default_val: str | None = None
            if ":=" in part:
                lhs, default_val = part.rsplit(":=", 1)
                lhs = lhs.strip()
                default_val = default_val.strip()
            else:
                lhs = part
            if ":" in lhs:
                names_part, type_part = lhs.split(":", 1)
                type_str = type_part.strip()
                for name in names_part.split():
                    clean_name = sanitize_ident(name)
                    params.append(
                        ParamSpec(
                            name=clean_name,
                            type=type_str,
                            default=default_val,
                            optional=(default_val is not None or type_str.startswith("Option ")),
                        )
                    )
            elif lhs:
                params.append(ParamSpec(name=sanitize_ident(lhs), type=""))
        return _propagate_keyword_renames(params)
    i = 0
    n = len(s)
    while i < n:
        while i < n and s[i].isspace():
            i += 1
        if i >= n:
            break
        open_ch = s[i]
        if open_ch not in "({[":
            # Fallback: single `name:Type` shorthand
            end = s.find(" ", i)
            token = s[i:] if end == -1 else s[i:end]
            if ":" in token:
                name, lean_type = token.split(":", 1)
                params.append(ParamSpec(name=sanitize_ident(name), type=lean_type.strip()))
            else:
                params.append(ParamSpec(name=sanitize_ident(token), type=""))
            i = n if end == -1 else end + 1
            continue
        close_ch = {"(": ")", "{": "}", "[": "]"}[open_ch]
        depth = 0
        j = i
        while j < n:
            if s[j] == open_ch:
                depth += 1
            elif s[j] == close_ch:
                depth -= 1
                if depth == 0:
                    break
            j += 1
        raw = s[i : j + 1]
        inner = s[i + 1 : j].strip()
        i = j + 1

        if open_ch == "[":
            params.append(ParamSpec(name="", type=inner, instance=True, raw_binder=raw))
            continue

        implicit = open_ch == "{"
        default_val = None
        # Split on top-level `:=` (depth 0) so nested record literals or `let` in defaults parse cleanly.
        eq_idx = -1
        sub_depth = 0
        for k in range(len(inner) - 1):
            ch = inner[k]
            if ch in "({[":
                sub_depth += 1
            elif ch in ")}]":
                sub_depth = max(0, sub_depth - 1)
            elif sub_depth == 0 and inner[k : k + 2] == ":=":
                eq_idx = k
                break
        if eq_idx != -1:
            lhs = inner[:eq_idx].strip()
            default_val = inner[eq_idx + 2 :].strip()
        else:
            lhs = inner
        if ":" in lhs:
            names_part, type_part = lhs.split(":", 1)
            type_str = type_part.strip()
            names = [name.strip() for name in names_part.split() if name.strip()]
            for idx, name in enumerate(names):
                clean_name = name if implicit else sanitize_ident(name)
                params.append(
                    ParamSpec(
                        name=clean_name,
                        type=type_str,
                        default=default_val,
                        optional=(default_val is not None or type_str.startswith("Option ")),
                        implicit=implicit,
                        raw_binder=raw if (len(names) == 1 and clean_name == name) else None,
                    )
                )
        else:
            clean_name = lhs if implicit else sanitize_ident(lhs)
            params.append(
                ParamSpec(
                    name=clean_name,
                    type="",
                    default=default_val,
                    optional=(default_val is not None),
                    implicit=implicit,
                    raw_binder=raw if clean_name == lhs else None,
                )
            )
    return _propagate_keyword_renames(params)


_STRING_LIKE_RE = re.compile(r"^(?:Bikeshed2Lean\.)?StringLike\s+([A-Za-z_][A-Za-z0-9_']*)\s+([A-Za-z_][A-Za-z0-9_']*)$")
_CHAR_LIKE_RE = re.compile(r"^(?:Bikeshed2Lean\.)?CharLike\s+([A-Za-z_][A-Za-z0-9_']*)$")


def explicit_params(params: list[ParamSpec]) -> list[ParamSpec]:
    """Return only explicit (non-implicit, non-instance) parameters."""
    return [param for param in params if not param.implicit and not param.instance]


def extract_text_typeclasses(params: list[ParamSpec]) -> tuple[dict[str, str], set[str]]:
    """Extract `{S: C}` from `[StringLike S C]` and `{C}` from `[CharLike C]` binders."""
    sl_map: dict[str, str] = {}
    char_like_set: set[str] = set()
    for param in params:
        if not param.instance:
            continue
        lean_type = param.type.strip()
        string_like_match = _STRING_LIKE_RE.match(lean_type)
        if string_like_match:
            sl_map[string_like_match.group(1)] = string_like_match.group(2)
            continue
        char_like_match = _CHAR_LIKE_RE.match(lean_type)
        if char_like_match:
            char_like_set.add(char_like_match.group(1))
    return sl_map, char_like_set


def format_params_signature(params: list[ParamSpec]) -> str:
    """Render a Lean binder list string for a definition header."""
    return " ".join(param.to_lean_binder() for param in params)


def is_proof_param(param: ParamSpec) -> bool:
    """Return True iff `param` is an explicit `Prop`/equality proof parameter (e.g. `(h : xs.all p = true)`)."""
    if param.implicit or param.instance or not param.type:
        return False
    if any(token in param.type for token in ("=", "≠", "≤", "≥", "∀", "∃", "∨", "∧", "¬", ".Invariant", "Option.elim")):
        return True
    # Match named invariant predicates (`StrictRecordInvariant record`, `WidgetInvariants widget`) without matching `_Invariants` bundles.
    return bool(re.search(r"(?<!_)Invariants?\b", param.type))


def format_function_type(params: list[ParamSpec], return_type: str) -> str:
    """Render a Lean arrow type string from `params` and `ret_ty`, preserving dependent binder names."""
    parts: list[str] = []
    for idx, param in enumerate(params):
        if param.instance:
            parts.append(f"[{param.type}]")
        elif param.implicit:
            parts.append(f"{{{param.name} : {param.type}}}" if param.type else f"{{{param.name}}}")
        elif param.type:
            later_types = [qual_param.type for qual_param in params[idx + 1 :] if qual_param.type] + ([return_type] if return_type else [])
            is_dep = bool(param.name) and any(re.search(rf"\b{re.escape(param.name)}\b", lt) for lt in later_types)
            if is_dep:
                parts.append(f"({param.name} : {param.type})")
            elif any(ch in param.type for ch in ("=", "≠", "≤", "≥", "→", "∀", "∃", "∨", "∧", "¬")):
                parts.append(f"({param.type})")
            else:
                parts.append(param.type)
    parts.append(return_type)
    return " → ".join(parts)


def init_text_typeclass_env(env: dict[str, str], params: list[ParamSpec], return_type: str = "") -> None:
    """Populate `env` with active `[StringLike S C]` / `[CharLike C]` typeclass variables and return type."""
    sl_map, char_like_set = extract_text_typeclasses(params)
    if sl_map:
        env["_sl_vars"] = ",".join(f"{s}:{char_type}" for s, char_type in sl_map.items())
    if char_like_set:
        env["_cl_vars"] = ",".join(sorted(char_like_set))
    if return_type:
        env["_ret_ty"] = return_type


def env_string_like_map(env: dict[str, str]) -> dict[str, str]:
    raw = env.get("_sl_vars", "")
    if not raw:
        return {}
    out: dict[str, str] = {}
    for pair in raw.split(","):
        if ":" in pair:
            s, char_type = pair.split(":", 1)
            if s and char_type:
                out[s] = char_type
    return out


def env_char_like_set(env: dict[str, str]) -> set[str]:
    raw = env.get("_cl_vars", "")
    return {part for part in raw.split(",") if part} if raw else set()


def is_string_like_type(lean_type: str, env: dict[str, str]) -> bool:
    return bool(lean_type) and lean_type in env_string_like_map(env)


def is_char_like_type(lean_type: str, env: dict[str, str]) -> bool:
    return bool(lean_type) and lean_type in env_char_like_set(env)


def to_chars_expr(expr: str, lean_type: str, env: dict[str, str], *, force_string_like: bool = False) -> str:
    """Convert a string-like expression to its list of elements (`.toList` for `String`, `StringLike.toChars` for polymorphic/custom `StringLike`)."""
    if lean_type == "String" and not force_string_like:
        return f"{expr}.toList"
    if force_string_like or is_string_like_type(lean_type, env):
        return f"(StringLike.toChars {expr})"
    return expr


def of_chars_expr(expr: str, lean_type: str, env: dict[str, str], *, force_string_like: bool = False) -> str:
    """Reconstruct a string-like value from a list of elements."""
    if lean_type == "String" and not force_string_like:
        return f"String.ofList ({expr})"
    if force_string_like or is_string_like_type(lean_type, env):
        return f"StringLike.ofChars ({expr})"
    return expr


def char_to_nat_expr(expr: str, lean_type: str, env: dict[str, str], *, force_char_like: bool = False) -> str:
    if force_char_like or is_char_like_type(lean_type, env):
        return f"CharLike.toNat {expr}"
    return f"{expr}.toNat"


def code_point_literal_expr(code_point: int, lean_type: str, env: dict[str, str], *, force_char_like: bool = False) -> str:
    """Render a code-point literal for concrete `Char` or polymorphic `CharLike`."""
    lit = lean_char(code_point)
    if force_char_like or is_char_like_type(lean_type, env):
        if lit.startswith("Char.ofNat "):
            return f"(CharLike.ofNat 0x{code_point:04X})"
        return f"(CharLike.ofChar {lit})"
    return lit


def split_product_type(lean_type: str) -> list[str]:
    """Split a top-level Lean product type `A × B × C` into `['A', 'B', 'C']` (respecting brackets)."""
    parts: list[str] = []
    cur: list[str] = []
    depth = 0
    for ch in lean_type:
        if ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == "×" and depth == 0:
            s = "".join(cur).strip()
            if s:
                parts.append(s)
            cur = []
        else:
            cur.append(ch)
    s = "".join(cur).strip()
    if s:
        parts.append(s)
    return parts


_FIXED_UINT_BITS: dict[str, int] = {
    "UInt8": 8,
    "UInt16": 16,
    "UInt32": 32,
    "UInt64": 64,
    "UInt128": 128,
}


def uint_bound(lean_type: str) -> int | None:
    """Return `2^N` if `ty` names an unsigned fixed-width integer (`UInt8`..`UInt64`, `UInt128`, `BitVec N`)."""
    s = lean_type.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if not s:
        return None
    if s in _FIXED_UINT_BITS:
        return 1 << _FIXED_UINT_BITS[s]
    tail = s.split(".")[-1]
    if tail == "UInt128":
        return 1 << 128
    bound_var_match = re.fullmatch(r"BitVec\s+(\d+)", s)
    if bound_var_match:
        return 1 << int(bound_var_match.group(1))
    return None


def uint_of_nat(lean_type: str) -> str | None:
    """Return the Lean `Nat → ty` constructor prefix for a fixed-width unsigned integer type."""
    s = lean_type.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if not s:
        return None
    if s in ("UInt8", "UInt16", "UInt32", "UInt64"):
        return f"{s}.ofNat"
    if s == "UInt128" or s.split(".")[-1] == "UInt128":
        return "BitVec.ofNat 128"
    bound_var_match = re.fullmatch(r"BitVec\s+(\d+)", s)
    if bound_var_match:
        return f"BitVec.ofNat {bound_var_match.group(1)}"
    return None


def list_elem_type(lean_type: str, registry: SymbolRegistry) -> str | None:
    """Return the element type `T` if `ty` is `List T` or a list-backed type alias `<Alias> T`."""
    s = lean_type.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if not s:
        return None
    if s.startswith("List "):
        return s[5:].strip()
    if " " in s:
        head, elem = s.split(" ", 1)
        symbol = registry.find_by_type_name(head) or registry.by_local_name.get(head.split(".")[-1])
        if symbol is not None and (
            symbol.type == "List"
            or symbol.value_type == "List"
            or symbol.refined_base == "List"
            or symbol.manual == "List"
        ):
            return elem.strip()
    return None


_BUILTIN_TYPE_CTORS: frozenset[str] = frozenset({"List", "Option", "Array", "Prod", "Except", "StateM"})


def is_bare_type_ctor(lean_type: str, registry: SymbolRegistry) -> bool:
    """Return True if `ty` is an unapplied polymorphic type constructor (e.g. `List` or a `Type → Type` alias)."""
    s = lean_type.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if not s or " " in s:
        return False
    if s in _BUILTIN_TYPE_CTORS:
        return True
    symbol = registry.find_by_type_name(s) or registry.by_local_name.get(s.split(".")[-1])
    if symbol is not None and symbol.kind == "type":
        stripped_type = symbol.type.strip()
        if stripped_type in _BUILTIN_TYPE_CTORS or stripped_type.endswith(("→ Type", "-> Type")):
            return True
        if symbol.manual in _BUILTIN_TYPE_CTORS or symbol.value_type in _BUILTIN_TYPE_CTORS:
            return True
        if symbol.params:
            return True
    return False


def seq_like_elem_type(lean_type: str, registry: SymbolRegistry) -> str | None:
    """Return the element type `T` if `ty` is a nominal `SeqLike` wrapper type (not `List` or `List`-backed alias)."""
    s = lean_type.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if not s or " " in s or s in ("String", "List", "Array", "ByteArray"):
        return None
    symbol = registry.find_by_type_name(s) or registry.by_local_name.get(s.split(".")[-1])
    if symbol is None or symbol.unit_meta is None:
        return None
    elem = symbol.unit_meta.get("seq_elem_type")
    if isinstance(elem, str) and elem.strip():
        return elem.strip()
    return None


def is_value_identity_base_type(lean_type: str, registry: SymbolRegistry | None = None) -> bool:
    """Return True if `ty` is a primitive/value type guaranteed to have `Bikeshed2Lean.ValueIdentity`."""
    s = lean_type.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if not s:
        return False
    if s in ("Bool", "Nat", "Int", "Char", "String"):
        return True
    if uint_bound(s) is not None:
        return True
    if s.startswith("Option "):
        return is_value_identity_base_type(s[len("Option ") :], registry)
    if registry is not None:
        symbol = registry.find_by_type_name(s) or registry.by_local_name.get(s.split(".")[-1])
        if symbol is not None and symbol.kind in ("enum", "set-family"):
            return True
        if registry.find_refined_type(s) is not None:
            return True
    return False


def instantiate_symbol_return_type(
    symbol: Symbol,
    arg_types: list[str],
    arg_exprs: list[str] | None = None,
) -> str:
    """Instantiate implicit type parameters and dependent `if b then A else B` return types from call-site args."""
    ret = symbol.return_type
    if not ret:
        return ""
    explicit_param_list = explicit_params(symbol.params)
    # Evaluate dependent `if <boolParam> then <A> else <B>` return types when literal `true`/`false` is passed.
    dep_if_match = re.match(r"^(Option\s+)?\(?if\s+([A-Za-z_][A-Za-z0-9_']*)\s+then\s+(.+?)\s+else\s+(.+?)\)?$", ret.strip())
    if dep_if_match and arg_exprs:
        opt_prefix = dep_if_match.group(1) or ""
        binder_param = dep_if_match.group(2)
        then_branch = dep_if_match.group(3).strip()
        else_branch = dep_if_match.group(4).strip()
        for param, aexpr in zip(explicit_param_list, arg_exprs):
            if param.name == binder_param:
                val = aexpr.strip().strip("()")
                if val == "true":
                    ret = f"{opt_prefix}{then_branch}"
                elif val == "false":
                    ret = f"{opt_prefix}{else_branch}"
                break
        else:
            # Fallback: if `sym.params` lacks explicit names, check the last boolean literal arg
            if not explicit_param_list:
                for aexpr in reversed(arg_exprs):
                    val = aexpr.strip().strip("()")
                    if val == "true":
                        ret = f"{opt_prefix}{then_branch}"
                        break
                    if val == "false":
                        ret = f"{opt_prefix}{else_branch}"
                        break
    impl_names = {param.name for param in symbol.params if param.implicit and param.name}
    if not impl_names:
        return ret
    sl_map, _ = extract_text_typeclasses(symbol.params)
    subst: dict[str, str] = {}
    for param, arg_type in zip(explicit_param_list, arg_types):
        if not arg_type:
            continue
        param_type = param.type.strip()
        arg_type_str = arg_type.strip()
        if param_type in impl_names:
            subst[param_type] = arg_type_str
            continue
        param_parts = param_type.split()
        arg_parts = arg_type_str.split()
        if len(param_parts) >= 2 and len(param_parts) == len(arg_parts) and param_parts[0].split(".")[-1] == arg_parts[0].split(".")[-1]:
            for param_part, arg_part in zip(param_parts[1:], arg_parts[1:]):
                if param_part in impl_names:
                    subst[param_part] = arg_part
    for s_var, char_var in sl_map.items():
        if s_var in subst and char_var not in subst:
            if subst[s_var] == "String":
                subst[char_var] = "Char"
    if not subst:
        return ret
    out = ret
    for k, v in subst.items():
        out = re.sub(rf"\b{re.escape(k)}\b", v, out)
    return out


@dataclass
class FieldSpec:
    spec_id: str
    name: str
    lean_name: str
    type: str
    default: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "spec_id": self.spec_id,
            "name": self.name,
            "lean_name": self.lean_name,
            "type": self.type,
            "default": self.default,
        }

    @staticmethod
    def from_dict(data: dict[str, Any]) -> FieldSpec:
        name = str(data["name"])
        return FieldSpec(
            spec_id=str(data.get("spec_id") or data.get("id") or ""),
            name=name,
            lean_name=str(data.get("lean_name") or name),
            type=str(data["type"]),
            default=data.get("default"),
        )


@dataclass
class CtorSpec:
    spec_id: str
    text: str
    ctor: str
    pred: str | None = None
    rank: int | None = None
    payload_type: str | None = None
    is_list: bool = False

    def to_dict(self) -> dict[str, Any]:
        data: dict[str, Any] = {"spec_id": self.spec_id, "text": self.text, "ctor": self.ctor}
        if self.pred is not None:
            data["pred"] = self.pred
        if self.rank is not None:
            data["rank"] = self.rank
        if self.payload_type is not None:
            data["payload_type"] = self.payload_type
        if self.is_list:
            data["is_list"] = True
        return data

    @staticmethod
    def from_dict(data: dict[str, Any]) -> CtorSpec:
        ctor = str(data["ctor"])
        return CtorSpec(
            spec_id=str(data.get("spec_id") or data.get("id") or ""),
            text=str(data.get("text") or ctor),
            ctor=ctor,
            pred=data.get("pred"),
            rank=int(data["rank"]) if data.get("rank") is not None else None,
            payload_type=data.get("payload_type"),
            is_list=bool(data.get("is_list", False)),
        )


@dataclass
class Symbol:
    spec: str
    id: str
    lean_name: str
    local_name: str
    kind: str
    module: str | None = None
    old_ids: list[str] = field(default_factory=list)
    link_texts: list[str] = field(default_factory=list)
    dfn_type: str = "dfn"
    dfn_for: list[str] = field(default_factory=list)
    type: str = ""
    params: list[ParamSpec] = field(default_factory=list)
    return_type: str = ""
    effect: str = "pure"
    aliasing: str | None = None
    error_type: str | None = None
    manual: str | None = None
    member_of: str | None = None
    ctor: str | None = None
    rank: int | None = None
    field_name: str | None = None
    elem_fn: str | None = None
    list_helper: str | None = None
    value_type: str | None = None
    refined_type: str | None = None
    refined_base: str | None = None
    invariant_fn: str | None = None
    fixed_len: int | None = None
    fields: list[FieldSpec] | None = None
    ctors: list[CtorSpec] | None = None
    context_params: list[ParamSpec] = field(default_factory=list)
    unit_meta: dict[str, Any] | None = None
    data_lean_attrs: dict[str, str] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        data: dict[str, Any] = {
            "spec": self.spec,
            "id": self.id,
            "old_ids": self.old_ids,
            "link_texts": self.link_texts,
            "dfn_type": self.dfn_type,
            "dfn_for": self.dfn_for,
            "lean_name": self.lean_name,
            "local_name": self.local_name,
            "module": self.module,
            "kind": self.kind,
            "type": self.type,
            "params": [param.to_dict() for param in self.params],
            "return_type": self.return_type,
            "effect": self.effect,
            "error_type": self.error_type,
            "manual": self.manual,
            "member_of": self.member_of,
            "ctor": self.ctor,
            "field_name": self.field_name,
            "elem_fn": self.elem_fn,
            "list_helper": self.list_helper,
            "fields": [field.to_dict() for field in self.fields] if self.fields is not None else None,
            "ctors": [ctor.to_dict() for ctor in self.ctors] if self.ctors is not None else None,
            "context_params": [param.to_dict() for param in self.context_params],
            "data_lean_attrs": self.data_lean_attrs,
        }
        if self.aliasing is not None:
            data["aliasing"] = self.aliasing
        if self.value_type is not None:
            data["value_type"] = self.value_type
        if self.refined_type is not None:
            data["refined_type"] = self.refined_type
        if self.refined_base is not None:
            data["refined_base"] = self.refined_base
        if self.invariant_fn is not None:
            data["invariant_fn"] = self.invariant_fn
        if self.fixed_len is not None:
            data["fixed_len"] = self.fixed_len
        if self.unit_meta is not None:
            def _json_safe(v: Any) -> Any:
                if hasattr(v, "to_dict") and callable(v.to_dict):
                    return v.to_dict()
                if isinstance(v, dict):
                    return {str(k): _json_safe(val) for k, val in v.items()}
                if isinstance(v, (list, tuple)):
                    return [_json_safe(item) for item in v]
                return v

            data["unit_meta"] = _json_safe(self.unit_meta)
        if self.rank is not None:
            data["rank"] = self.rank
        return data

    @staticmethod
    def from_dict(data: dict[str, Any]) -> Symbol:
        raw_params = data.get("params")
        if isinstance(raw_params, str):
            params = parse_lean_params(raw_params)
        else:
            params = [ParamSpec.from_dict(param) for param in (raw_params or [])]
        raw_context_params = data.get("context_params")
        if isinstance(raw_context_params, str):
            context_params = parse_lean_params(raw_context_params)
        else:
            context_params = [ParamSpec.from_dict(raw_param) for raw_param in (raw_context_params or [])]
        return Symbol(
            spec=str(data["spec"]).lower(),
            id=str(data["id"]),
            lean_name=str(data["lean_name"]),
            local_name=str(data.get("local_name") or data["lean_name"].split(".")[-1]),
            kind=str(data.get("kind") or "algorithm"),
            module=data.get("module"),
            old_ids=list(data.get("old_ids") or []),
            link_texts=list(data.get("link_texts") or []),
            dfn_type=str(data.get("dfn_type") or "dfn"),
            dfn_for=list(data.get("dfn_for") or []),
            type=str(data.get("type") or ""),
            params=params,
            return_type=str(data.get("return_type") or data.get("ret") or ""),
            effect=str(data.get("effect") or "pure"),
            aliasing=data.get("aliasing"),
            error_type=data.get("error_type") if data.get("error_type") is not None else data.get("error-type"),
            manual=data.get("manual"),
            member_of=data.get("member_of"),
            ctor=data.get("ctor"),
            rank=int(data["rank"]) if data.get("rank") is not None else None,
            field_name=data.get("field_name") if data.get("field_name") is not None else data.get("field"),
            elem_fn=data.get("elem_fn"),
            list_helper=data.get("list_helper"),
            value_type=data.get("value_type") if data.get("value_type") is not None else data.get("value-type"),
            refined_type=data.get("refined_type"),
            refined_base=data.get("refined_base"),
            invariant_fn=data.get("invariant_fn"),
            fixed_len=int(data["fixed_len"]) if data.get("fixed_len") is not None else None,
            fields=[FieldSpec.from_dict(field) for field in data["fields"]] if data.get("fields") is not None else None,
            ctors=[CtorSpec.from_dict(ctor) for ctor in data["ctors"]] if data.get("ctors") is not None else None,
            context_params=context_params,
            unit_meta=data.get("unit_meta"),
            data_lean_attrs=dict(data.get("data_lean_attrs") or {}),
        )


def _normalize_base_url(url: str) -> str:
    return url.strip().split("#", 1)[0].rstrip("/")


class SymbolRegistry:
    """Canonical `(spec, fragment-id)` symbol table supporting local and imported manifest symbols."""

    def __init__(self, current_spec: str, namespace: str | None, source_name: str) -> None:
        self.current_spec = current_spec.lower()
        self.namespace = namespace
        self.source_name = source_name
        self.by_key: dict[tuple[str, str], Symbol] = {}
        self.local_symbols: dict[str, Symbol] = {}
        self.by_lean_name: dict[str, Symbol] = {}
        self.by_local_name: dict[str, Symbol] = {}
        self.base_url_to_spec: dict[str, str] = {}
        self.href_to_spec: dict[str, str] = {}
        # Secondary lookup by `(spec, lower_link_text)` for fallback only when href is absent
        self.by_text: dict[tuple[str, str], list[Symbol]] = {}
        # Generated refinement structures (`refined_type` local/qualified name -> defining predicate `Symbol`)
        self.refined_types: dict[str, Symbol] = {}
        # Manual wrapper types wrapping a refined type (inferred from prose or imported from manifest)
        self.wrapper_types: dict[str, Symbol] = {}
        # Manual sum-type variant symbols (`variant_sym.id` -> `(parent_sum_sym, CtorSpec)`)
        self.manual_sum_variants: dict[str, tuple[Symbol, CtorSpec]] = {}
        # Direct local set/predicate dependencies (`local_name` -> referenced local set/predicate names)
        self.pred_deps: dict[str, list[str]] = {}
        # Per-clause dependencies for compiled `.Invariant` defs (`inv_name` -> `[(clause_lean, [dep_names])]`)
        self.inv_clause_deps: dict[str, list[tuple[str, list[str]]]] = {}

    def set_loaded_spec(self, loaded: LoadedSpec) -> None:
        self.href_to_spec.update(loaded.href_to_spec)
        for base_url in loaded.base_urls:
            self.base_url_to_spec[_normalize_base_url(base_url)] = loaded.shortname

    def register(self, symbol: Symbol, *, is_local: bool = False) -> None:
        self.by_key[(symbol.spec, symbol.id)] = symbol
        for old_id in symbol.old_ids:
            self.by_key.setdefault((symbol.spec, old_id), symbol)
        # Never let a thin `kind="type"` alias (e.g. a secondary `<dfn lean-manual="...">`) clobber a rich local type definition.
        rich_kinds = ("struct", "enum", "sum", "set-family")
        existing_lean_name = self.by_lean_name.get(symbol.lean_name)
        if existing_lean_name is None or not (symbol.kind == "type" and existing_lean_name.kind in rich_kinds):
            self.by_lean_name[symbol.lean_name] = symbol
        existing_local_name = self.by_local_name.get(symbol.local_name)
        if existing_local_name is None or not (symbol.kind == "type" and existing_local_name.kind in rich_kinds):
            self.by_local_name[symbol.local_name] = symbol
        for lt in symbol.link_texts:
            self.by_text.setdefault((symbol.spec, lt.lower()), []).append(symbol)
        if symbol.refined_type:
            self.refined_types[symbol.refined_type] = symbol
            namespace = symbol.lean_name.rsplit(".", 1)[0] if "." in symbol.lean_name else self.namespace
            qualified_refined_type = bs_lean.qualifyLeanName(symbol.refined_type, namespace)
            self.refined_types[qualified_refined_type] = symbol
        self.register_wrapper_type(symbol)
        if is_local:
            self.local_symbols[symbol.id] = symbol

    def register_wrapper_type(self, symbol: Symbol) -> None:
        """Index a manual wrapper type once its underlying refined base type is known."""
        if (
            symbol.manual
            and symbol.refined_base
            and not symbol.refined_type
            and symbol.manual != symbol.refined_base
            and symbol.manual.split(".")[-1] != symbol.refined_base.split(".")[-1]
        ):
            for k in (symbol.manual, symbol.lean_name, symbol.local_name, symbol.manual.split(".")[-1]):
                if k:
                    self.wrapper_types[k] = symbol

    def find_refined_type(self, type_name: str) -> Symbol | None:
        key = type_name.strip()
        if not key:
            return None
        found = self.refined_types.get(key)
        if found is not None:
            return found
        if self.namespace and key.startswith(self.namespace + "."):
            return self.refined_types.get(key[len(self.namespace) + 1 :])
        return None

    def find_wrapper_type(self, type_name: str) -> Symbol | None:
        key = type_name.strip()
        if not key:
            return None
        found = self.wrapper_types.get(key)
        if found is not None:
            return found
        if self.namespace and key.startswith(self.namespace + "."):
            return self.wrapper_types.get(key[len(self.namespace) + 1 :])
        return None

    def find_sum_type(self, type_name: str) -> Symbol | None:
        key = type_name.strip()
        if not key:
            return None
        symbol = self.find_by_type_name(key)
        if symbol is None and self.namespace and key.startswith(self.namespace + "."):
            symbol = self.find_by_type_name(key[len(self.namespace) + 1 :])
        if symbol is not None and symbol.kind in ("sum", "type") and symbol.ctors:
            return symbol
        return None

    def find_sum_parent_for_variant(self, symbol: Symbol) -> tuple[Symbol, CtorSpec] | None:
        """If `sym` is a variant of a compiled or manual sum type, return `(parent_sum_sym, CtorSpec)`."""
        manual_hit = self.manual_sum_variants.get(symbol.id)
        if manual_hit is not None:
            return manual_hit
        if symbol.kind == "sum" and symbol.member_of and symbol.ctor:
            parent = self.find_sum_type(symbol.member_of)
            if parent is not None and parent.ctors:
                cspec = next((ctor for ctor in parent.ctors if ctor.ctor == symbol.ctor), None)
                if cspec is not None:
                    return (parent, cspec)
        return None

    def collect_focused_invariant_deps(self, invariant_roots: list[str], markers: list[str]) -> list[str]:
        """Collect transitive deps only from `.Invariant` clauses matching `markers`, falling back to full deps if none match."""
        focused_seeds: list[str] = []
        matched_any = False
        for root in invariant_roots:
            clauses = self.inv_clause_deps.get(root)
            if not clauses:
                continue
            for ctor_str, candidate_deps in clauses:
                if any(marker and marker in ctor_str for marker in markers):
                    matched_any = True
                    for dep in candidate_deps:
                        if dep not in focused_seeds:
                            focused_seeds.append(dep)
        if not matched_any:
            return self.collect_transitive_pred_deps(invariant_roots)
        out: list[str] = list(invariant_roots)
        for dep in self.collect_transitive_pred_deps(focused_seeds):
            if dep not in out:
                out.append(dep)
        return out

    def record_pred_deps(self, pred_name: str, deps: list[str]) -> None:
        cur = self.pred_deps.setdefault(pred_name, [])
        for dep in deps:
            if dep and dep != pred_name and dep not in cur:
                cur.append(dep)

    def collect_transitive_pred_deps(self, roots: list[str]) -> list[str]:
        out: list[str] = []
        seen: set[str] = set()
        queue = list(roots)
        while queue:
            name = queue.pop(0)
            if not name or name in seen:
                continue
            seen.add(name)
            out.append(name)
            deps = list(self.pred_deps.get(name, []))
            symbol = self.by_lean_name.get(name) or self.by_local_name.get(name)
            if symbol is not None:
                for alt in (symbol.local_name, symbol.lean_name):
                    if alt != name:
                        deps.extend(self.pred_deps.get(alt, []))
            for dep in deps:
                dep_symbol = self.by_lean_name.get(dep) or self.by_local_name.get(dep)
                rendered = self.ref_for_lean(dep_symbol) if dep_symbol is not None else dep
                if rendered not in seen:
                    queue.append(rendered)
        return out

    def extract_local_pred_names(self, text: str) -> list[str]:
        out: list[str] = []
        for token in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", text):
            symbol = self.by_local_name.get(token)
            if symbol is not None and symbol.spec == self.current_spec and symbol.kind in ("set", "predicate") and token not in out:
                out.append(token)
        return out

    def load_manifest(self, path: Path) -> dict[str, Any]:
        try:
            raw = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as e:
            raise CompileError(f"Failed to load manifest '{path}': {e}", source=self.source_name) from e
        if not isinstance(raw, dict):
            raise CompileError(f"Failed to load manifest '{path}': top-level JSON value must be an object.", source=self.source_name)
        data: dict[str, Any] = raw
        spec_name = str(data.get("spec") or "").strip().lower()
        for base_url in data.get("base_urls") or []:
            self.base_url_to_spec[_normalize_base_url(str(base_url))] = spec_name
        for symbol_key, symbol_dict in (data.get("symbols") or {}).items():
            merged = dict(symbol_dict)
            merged.setdefault("spec", spec_name)
            merged.setdefault("id", str(symbol_key))
            symbol = Symbol.from_dict(merged)
            self.register(symbol, is_local=False)
        for pred_name, pdeps in (data.get("pred_deps") or {}).items():
            if isinstance(pdeps, list):
                self.record_pred_deps(str(pred_name), [str(dep) for dep in pdeps])
        return data

    def ref_for_lean(self, symbol: Symbol) -> str:
        """Render a symbol name for generated Lean code in `self.namespace`."""
        if symbol.manual is not None:
            return symbol.manual
        if symbol.spec == self.current_spec:
            return symbol.local_name
        return symbol.lean_name

    def ref_for_lean_refined(self, symbol: Symbol) -> str:
        """Render the refinement struct name for a predicate symbol (`refined_type`)."""
        refined_type = symbol.refined_type or ""
        if not refined_type or symbol.spec == self.current_spec:
            return refined_type
        namespace = symbol.lean_name.rsplit(".", 1)[0] if "." in symbol.lean_name else None
        return bs_lean.qualifyLeanName(refined_type, namespace)

    def resolve_href(self, href: str) -> Symbol | None:
        href = href.strip()
        if not href:
            return None
        if href.startswith("#"):
            fragment = href[1:]
            return self.by_key.get((self.current_spec, fragment))
        if "#" in href:
            base, fragment = href.split("#", 1)
            # 1. Exact Ref.spec recorded by Bikeshed's processAutolinks
            spec_key = self.href_to_spec.get(href)
            if spec_key and (spec_key, fragment) in self.by_key:
                return self.by_key[(spec_key, fragment)]
            # 2. Match base URL against manifest base_urls
            fallback_spec = self.base_url_to_spec.get(_normalize_base_url(base))
            if fallback_spec and (fallback_spec, fragment) in self.by_key:
                return self.by_key[(fallback_spec, fragment)]
            # 3. Match by spec shortname prefix if URL hostname/path matches an imported manifest spec
            for (k_spec, key_fragment), symbol in self.by_key.items():
                if key_fragment == fragment and (
                    f"://{k_spec}." in base.lower()
                    or f"/{k_spec}/" in (base.lower() + "/")
                    or base.lower().endswith(f"/{k_spec}")
                ):
                    return symbol
        return None

    def resolve_token(self, token: Tok, line: int, *, required: bool = True) -> Symbol | None:
        if token.kind != "ref":
            return None
        symbol = self.resolve_href(token.href)
        if symbol is not None:
            return symbol
        # Fallback: match explicit `bs-link-spec` + link text when href was synthetic
        spec_key = (token.meta.get("bs-link-spec") or self.current_spec).lower()
        for key_text in filter(None, (token.lt.lower(), token.val.lower())):
            candidates = self.by_text.get((spec_key, key_text), [])
            if len(candidates) == 1:
                return candidates[0]
            if not spec_key or spec_key != self.current_spec:
                local_candidates = self.by_text.get((self.current_spec, key_text), [])
                if len(local_candidates) == 1:
                    return local_candidates[0]
        if required:
            raise CompileError(
                f"Unresolved specification link [{token.val}] (href={token.href!r}); "
                "import its manifest (generated or hand-authored `*.lean-manifest.json`) via `--import-manifest`.",
                source=self.source_name,
                line=line,
            )
        return None

    def find_by_type_name(self, name: str) -> Symbol | None:
        return self.by_lean_name.get(name) or self.by_local_name.get(name)

    def find_enum_ctor_for_type(self, enum_type: str | None, token: Tok) -> CtorSpec | None:
        symbol = self.resolve_token(token, 0, required=False)
        if symbol is not None and symbol.ctor:
            if enum_type is None or symbol.member_of in (enum_type, enum_type.split(".")[-1]):
                return CtorSpec(spec_id=symbol.id, text=symbol.link_texts[0] if symbol.link_texts else token.val, ctor=symbol.ctor)
        if enum_type:
            enum_symbol = self.find_by_type_name(enum_type)
            if enum_symbol and enum_symbol.ctors:
                key = (token.lt or token.val).lower().strip()
                for ctor in enum_symbol.ctors:
                    if ctor.text.lower() == key or ctor.ctor.lower() == key:
                        return ctor
        return None

    def build_manifest(
        self,
        *,
        base_urls: list[str],
        module: str | None,
        imports: list[str],
        aliasing: str | None = None,
    ) -> dict[str, Any]:
        manifest: dict[str, Any] = {
            "schema_version": 1,
            "spec": self.current_spec,
            "base_urls": base_urls,
            "module": module,
            "namespace": self.namespace,
            "aliasing": aliasing,
            "imports": imports,
            "symbols": {k: v.to_dict() for k, v in self.local_symbols.items()},
        }
        local_pdeps: dict[str, list[str]] = {}
        for local_symbol in self.local_symbols.values():
            raw_deps = self.pred_deps.get(local_symbol.local_name) or self.pred_deps.get(local_symbol.lean_name)
            if raw_deps:
                qualified_deps: list[str] = []
                for dep in raw_deps:
                    dep_symbol = self.by_local_name.get(dep) or self.by_lean_name.get(dep)
                    qual_param = dep_symbol.lean_name if dep_symbol is not None else dep
                    if qual_param not in qualified_deps:
                        qualified_deps.append(qual_param)
                if qualified_deps:
                    local_pdeps[local_symbol.lean_name] = qualified_deps
        if local_pdeps:
            manifest["pred_deps"] = local_pdeps
        return manifest


def make_symbol_from_dfn(
    dfn: Element,
    *,
    spec: str,
    namespace: str | None,
    module: str | None,
    kind: str,
    local_name: str | None = None,
    link_texts: list[str] | None = None,
    old_ids: list[str] | None = None,
    **kwargs: Any,
) -> Symbol:
    data_attrs = extract_data_lean_attrs(dfn)
    fragment_id = (dfn.get("id") or "").strip()
    manual = el_attr(dfn, "data-lean-manual")
    if manual is not None:
        qual = el_attr(dfn, "data-lean-name") or manual
        local_name_val = local_name or qual.split(".")[-1]
        module_name = el_attr(dfn, "data-lean-module")
    else:
        qual = el_attr(dfn, "data-lean-name") or (
            bs_lean.qualifyLeanName(local_name, namespace) if local_name else ""
        )
        if not local_name:
            if namespace and qual.startswith(namespace + "."):
                local_name_val = qual[len(namespace) + 1 :]
            else:
                local_name_val = qual
        else:
            local_name_val = local_name
            if not qual:
                qual = bs_lean.qualifyLeanName(local_name_val, namespace)
        module_name = el_attr(dfn, "data-lean-module") or module

    dfn_for_raw = dfn.get("data-dfn-for") or ""
    dfn_for = [part.strip() for part in dfn_for_raw.split(",") if part.strip()]
    keyword = dict(kwargs)
    if not keyword.get("type"):
        attr_type = el_attr(dfn, "data-lean-type")
        if attr_type:
            keyword["type"] = attr_type
    if "aliasing" not in keyword:
        keyword["aliasing"] = el_attr(dfn, "data-lean-aliasing")
    return Symbol(
        spec=spec.lower(),
        id=fragment_id,
        lean_name=qual,
        local_name=local_name_val,
        kind=kind,
        module=module_name,
        old_ids=old_ids or [],
        link_texts=link_texts or [],
        dfn_type=(dfn.get("data-dfn-type") or "dfn").lower(),
        dfn_for=dfn_for,
        manual=manual,
        member_of=el_attr(dfn, "data-lean-member-of"),
        ctor=el_attr(dfn, "data-lean-ctor"),
        field_name=el_attr(dfn, "data-lean-field"),
        value_type=el_attr(dfn, "data-lean-value-type"),
        refined_type=el_attr(dfn, "data-lean-refined-type"),
        data_lean_attrs=data_attrs,
        **keyword,
    )
