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
        d: dict[str, Any] = {"name": self.name, "type": self.type}
        if self.default is not None:
            d["default"] = self.default
        if self.optional:
            d["optional"] = True
        if self.implicit:
            d["implicit"] = True
        if self.instance:
            d["instance"] = True
        if self.raw_binder:
            d["raw_binder"] = self.raw_binder
        return d

    @staticmethod
    def from_dict(d: dict[str, Any]) -> ParamSpec:
        return ParamSpec(
            name=str(d.get("name", "")),
            type=str(d.get("type", "")),
            default=d.get("default"),
            optional=bool(d.get("optional", False)),
            implicit=bool(d.get("implicit", False)),
            instance=bool(d.get("instance", False)),
            raw_binder=d.get("raw_binder"),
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
    for p in params:
        if renamed:
            new_type = p.type
            new_default = p.default
            for old_nm, new_nm in renamed.items():
                pat = rf"(?<!\.)\b{re.escape(old_nm)}\b"
                new_type = re.sub(pat, new_nm, new_type)
                if new_default is not None:
                    new_default = re.sub(pat, new_nm, new_default)
            if new_type != p.type or new_default != p.default:
                p.type = new_type
                p.default = new_default
                p.raw_binder = None
        if not p.implicit and not p.instance and p.name.endswith("_") and p.name[:-1] in LEAN_KEYWORDS:
            renamed[p.name[:-1]] = p.name
    return params


def parse_lean_params(sig: str) -> list[ParamSpec]:
    """Parse a Lean binder list like `{α : Type} [BEq α] (x : Nat) (y : Bool := false)` or comma-separated `x : Nat, y : Bool`."""
    params: list[ParamSpec] = []
    s = sig.strip()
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
                for nm in names_part.split():
                    nm_clean = sanitize_ident(nm)
                    params.append(
                        ParamSpec(
                            name=nm_clean,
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
            tok = s[i:] if end == -1 else s[i:end]
            if ":" in tok:
                nm, ty = tok.split(":", 1)
                params.append(ParamSpec(name=sanitize_ident(nm), type=ty.strip()))
            else:
                params.append(ParamSpec(name=sanitize_ident(tok), type=""))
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
            names = [nm.strip() for nm in names_part.split() if nm.strip()]
            for idx, nm in enumerate(names):
                nm_clean = nm if implicit else sanitize_ident(nm)
                params.append(
                    ParamSpec(
                        name=nm_clean,
                        type=type_str,
                        default=default_val,
                        optional=(default_val is not None or type_str.startswith("Option ")),
                        implicit=implicit,
                        raw_binder=raw if (len(names) == 1 and nm_clean == nm) else None,
                    )
                )
        else:
            nm_clean = lhs if implicit else sanitize_ident(lhs)
            params.append(
                ParamSpec(
                    name=nm_clean,
                    type="",
                    default=default_val,
                    optional=(default_val is not None),
                    implicit=implicit,
                    raw_binder=raw if nm_clean == lhs else None,
                )
            )
    return _propagate_keyword_renames(params)


_STRING_LIKE_RE = re.compile(r"^(?:Bikeshed2Lean\.)?StringLike\s+([A-Za-z_][A-Za-z0-9_']*)\s+([A-Za-z_][A-Za-z0-9_']*)$")
_CHAR_LIKE_RE = re.compile(r"^(?:Bikeshed2Lean\.)?CharLike\s+([A-Za-z_][A-Za-z0-9_']*)$")


def explicit_params(params: list[ParamSpec]) -> list[ParamSpec]:
    """Return only explicit (non-implicit, non-instance) parameters."""
    return [p for p in params if not p.implicit and not p.instance]


def extract_text_typeclasses(params: list[ParamSpec]) -> tuple[dict[str, str], set[str]]:
    """Extract `{S: C}` from `[StringLike S C]` and `{C}` from `[CharLike C]` binders."""
    sl_map: dict[str, str] = {}
    cl_set: set[str] = set()
    for p in params:
        if not p.instance:
            continue
        ty = p.type.strip()
        m_sl = _STRING_LIKE_RE.match(ty)
        if m_sl:
            sl_map[m_sl.group(1)] = m_sl.group(2)
            continue
        m_cl = _CHAR_LIKE_RE.match(ty)
        if m_cl:
            cl_set.add(m_cl.group(1))
    return sl_map, cl_set


def format_params_sig(params: list[ParamSpec]) -> str:
    """Render a Lean binder list string for a definition header."""
    return " ".join(p.to_lean_binder() for p in params)


def is_proof_param(p: ParamSpec) -> bool:
    """Return True iff `p` is an explicit `Prop`/equality proof parameter (e.g. `(h : xs.all p = true)`)."""
    if p.implicit or p.instance or not p.type:
        return False
    return any(tok in p.type for tok in ("=", "≠", "≤", "≥", "∀", "∃", "∨", "∧", "¬", ".Invariant", "Option.elim"))


def format_fn_type(params: list[ParamSpec], ret_ty: str) -> str:
    """Render a Lean arrow type string from `params` and `ret_ty`, preserving dependent binder names."""
    parts: list[str] = []
    for idx, p in enumerate(params):
        if p.instance:
            parts.append(f"[{p.type}]")
        elif p.implicit:
            parts.append(f"{{{p.name} : {p.type}}}" if p.type else f"{{{p.name}}}")
        elif p.type:
            later_types = [q.type for q in params[idx + 1 :] if q.type] + ([ret_ty] if ret_ty else [])
            is_dep = bool(p.name) and any(re.search(rf"\b{re.escape(p.name)}\b", lt) for lt in later_types)
            if is_dep:
                parts.append(f"({p.name} : {p.type})")
            elif any(ch in p.type for ch in ("=", "≠", "≤", "≥", "→", "∀", "∃", "∨", "∧", "¬")):
                parts.append(f"({p.type})")
            else:
                parts.append(p.type)
    parts.append(ret_ty)
    return " → ".join(parts)


def init_text_tc_env(env: dict[str, str], params: list[ParamSpec], ret_ty: str = "") -> None:
    """Populate `env` with active `[StringLike S C]` / `[CharLike C]` typeclass variables and return type."""
    sl_map, cl_set = extract_text_typeclasses(params)
    if sl_map:
        env["_sl_vars"] = ",".join(f"{s}:{c}" for s, c in sl_map.items())
    if cl_set:
        env["_cl_vars"] = ",".join(sorted(cl_set))
    if ret_ty:
        env["_ret_ty"] = ret_ty


def env_string_like_map(env: dict[str, str]) -> dict[str, str]:
    raw = env.get("_sl_vars", "")
    if not raw:
        return {}
    out: dict[str, str] = {}
    for pair in raw.split(","):
        if ":" in pair:
            s, c = pair.split(":", 1)
            if s and c:
                out[s] = c
    return out


def env_char_like_set(env: dict[str, str]) -> set[str]:
    raw = env.get("_cl_vars", "")
    return {x for x in raw.split(",") if x} if raw else set()


def is_string_like_type(ty: str, env: dict[str, str]) -> bool:
    return bool(ty) and ty in env_string_like_map(env)


def is_char_like_type(ty: str, env: dict[str, str]) -> bool:
    return bool(ty) and ty in env_char_like_set(env)


def to_chars_expr(expr: str, ty: str, env: dict[str, str], *, force_string_like: bool = False) -> str:
    """Convert a string-like expression to its list of elements (`.toList` for `String`, `StringLike.toChars` for polymorphic/custom `StringLike`)."""
    if ty == "String" and not force_string_like:
        return f"{expr}.toList"
    if force_string_like or is_string_like_type(ty, env):
        return f"(StringLike.toChars {expr})"
    return expr


def of_chars_expr(expr: str, ty: str, env: dict[str, str], *, force_string_like: bool = False) -> str:
    """Reconstruct a string-like value from a list of elements."""
    if ty == "String" and not force_string_like:
        return f"String.ofList ({expr})"
    if force_string_like or is_string_like_type(ty, env):
        return f"StringLike.ofChars ({expr})"
    return expr


def char_to_nat_expr(expr: str, ty: str, env: dict[str, str], *, force_char_like: bool = False) -> str:
    if force_char_like or is_char_like_type(ty, env):
        return f"CharLike.toNat {expr}"
    return f"{expr}.toNat"


def cp_lit_expr(cp: int, ty: str, env: dict[str, str], *, force_char_like: bool = False) -> str:
    """Render a code-point literal for concrete `Char` or polymorphic `CharLike`."""
    lit = lean_char(cp)
    if force_char_like or is_char_like_type(ty, env):
        if lit.startswith("Char.ofNat "):
            return f"(CharLike.ofNat 0x{cp:04X})"
        return f"(CharLike.ofChar {lit})"
    return lit


def split_product_type(ty: str) -> list[str]:
    """Split a top-level Lean product type `A × B × C` into `['A', 'B', 'C']` (respecting brackets)."""
    parts: list[str] = []
    cur: list[str] = []
    depth = 0
    for ch in ty:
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


def uint_bound(ty: str) -> int | None:
    """Return `2^N` if `ty` names an unsigned fixed-width integer (`UInt8`..`UInt64`, `UInt128`, `BitVec N`)."""
    s = ty.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if not s:
        return None
    if s in _FIXED_UINT_BITS:
        return 1 << _FIXED_UINT_BITS[s]
    tail = s.split(".")[-1]
    if tail == "UInt128":
        return 1 << 128
    m_bv = re.fullmatch(r"BitVec\s+(\d+)", s)
    if m_bv:
        return 1 << int(m_bv.group(1))
    return None


def uint_of_nat(ty: str) -> str | None:
    """Return the Lean `Nat → ty` constructor prefix for a fixed-width unsigned integer type."""
    s = ty.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if not s:
        return None
    if s in ("UInt8", "UInt16", "UInt32", "UInt64"):
        return f"{s}.ofNat"
    if s == "UInt128" or s.split(".")[-1] == "UInt128":
        return "BitVec.ofNat 128"
    m_bv = re.fullmatch(r"BitVec\s+(\d+)", s)
    if m_bv:
        return f"BitVec.ofNat {m_bv.group(1)}"
    return None


def list_elem_type(ty: str, reg: SymbolRegistry) -> str | None:
    """Return the element type `T` if `ty` is `List T` or a list-backed type alias `<Alias> T`."""
    s = ty.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if not s:
        return None
    if s.startswith("List "):
        return s[5:].strip()
    if " " in s:
        head, elem = s.split(" ", 1)
        sym = reg.find_by_type_name(head) or reg.by_local_name.get(head.split(".")[-1])
        if sym is not None and (
            sym.type == "List"
            or sym.value_type == "List"
            or sym.refined_base == "List"
            or sym.manual == "List"
        ):
            return elem.strip()
    return None


_BUILTIN_TYPE_CTORS: frozenset[str] = frozenset({"List", "Option", "Array", "Prod", "Except", "StateM"})


def is_bare_type_ctor(ty: str, reg: SymbolRegistry) -> bool:
    """Return True if `ty` is an unapplied polymorphic type constructor (e.g. `List` or a `Type → Type` alias)."""
    s = ty.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if not s or " " in s:
        return False
    if s in _BUILTIN_TYPE_CTORS:
        return True
    sym = reg.find_by_type_name(s) or reg.by_local_name.get(s.split(".")[-1])
    if sym is not None and sym.kind == "type":
        st = sym.type.strip()
        if st in _BUILTIN_TYPE_CTORS or st.endswith(("→ Type", "-> Type")):
            return True
        if sym.manual in _BUILTIN_TYPE_CTORS or sym.value_type in _BUILTIN_TYPE_CTORS:
            return True
        if sym.params:
            return True
    return False


def seq_like_elem_type(ty: str, reg: SymbolRegistry) -> str | None:
    """Return the element type `T` if `ty` is a nominal `SeqLike` wrapper type (not `List` or `List`-backed alias)."""
    s = ty.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if not s or " " in s or s in ("String", "List", "Array", "ByteArray"):
        return None
    sym = reg.find_by_type_name(s) or reg.by_local_name.get(s.split(".")[-1])
    if sym is None or sym.unit_meta is None:
        return None
    elem = sym.unit_meta.get("seq_elem_type")
    if isinstance(elem, str) and elem.strip():
        return elem.strip()
    return None


def is_value_identity_base_type(ty: str, reg: SymbolRegistry | None = None) -> bool:
    """Return True if `ty` is a primitive/value type guaranteed to have `Bikeshed2Lean.ValueIdentity`."""
    s = ty.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if not s:
        return False
    if s in ("Bool", "Nat", "Int", "Char", "String"):
        return True
    if uint_bound(s) is not None:
        return True
    if s.startswith("Option "):
        return is_value_identity_base_type(s[len("Option ") :], reg)
    if reg is not None:
        sym = reg.find_by_type_name(s) or reg.by_local_name.get(s.split(".")[-1])
        if sym is not None and sym.kind in ("enum", "set-family"):
            return True
        if reg.find_refined_type(s) is not None:
            return True
    return False


def instantiate_sym_return_type(
    sym: Symbol,
    arg_types: list[str],
    arg_exprs: list[str] | None = None,
) -> str:
    """Instantiate implicit type parameters and dependent `if b then A else B` return types from call-site args."""
    ret = sym.return_type
    if not ret:
        return ""
    exp_ps = explicit_params(sym.params)
    # Evaluate dependent `if <boolParam> then <A> else <B>` return types when literal `true`/`false` is passed.
    m_dep_if = re.match(r"^(Option\s+)?\(?if\s+([A-Za-z_][A-Za-z0-9_']*)\s+then\s+(.+?)\s+else\s+(.+?)\)?$", ret.strip())
    if m_dep_if and arg_exprs:
        opt_prefix = m_dep_if.group(1) or ""
        b_param = m_dep_if.group(2)
        t_branch = m_dep_if.group(3).strip()
        e_branch = m_dep_if.group(4).strip()
        for p, aexpr in zip(exp_ps, arg_exprs):
            if p.name == b_param:
                val = aexpr.strip().strip("()")
                if val == "true":
                    ret = f"{opt_prefix}{t_branch}"
                elif val == "false":
                    ret = f"{opt_prefix}{e_branch}"
                break
        else:
            # Fallback: if `sym.params` lacks explicit names, check the last boolean literal arg
            if not exp_ps:
                for aexpr in reversed(arg_exprs):
                    val = aexpr.strip().strip("()")
                    if val == "true":
                        ret = f"{opt_prefix}{t_branch}"
                        break
                    if val == "false":
                        ret = f"{opt_prefix}{e_branch}"
                        break
    impl_names = {p.name for p in sym.params if p.implicit and p.name}
    if not impl_names:
        return ret
    sl_map, _ = extract_text_typeclasses(sym.params)
    subst: dict[str, str] = {}
    for p, aty in zip(exp_ps, arg_types):
        if not aty:
            continue
        pty = p.type.strip()
        aty_s = aty.strip()
        if pty in impl_names:
            subst[pty] = aty_s
            continue
        p_parts = pty.split()
        a_parts = aty_s.split()
        if len(p_parts) >= 2 and len(p_parts) == len(a_parts) and p_parts[0].split(".")[-1] == a_parts[0].split(".")[-1]:
            for pp, ap in zip(p_parts[1:], a_parts[1:]):
                if pp in impl_names:
                    subst[pp] = ap
    for s_var, c_var in sl_map.items():
        if s_var in subst and c_var not in subst:
            if subst[s_var] == "String":
                subst[c_var] = "Char"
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
    def from_dict(d: dict[str, Any]) -> FieldSpec:
        name = str(d["name"])
        return FieldSpec(
            spec_id=str(d.get("spec_id") or d.get("id") or ""),
            name=name,
            lean_name=str(d.get("lean_name") or name),
            type=str(d["type"]),
            default=d.get("default"),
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
        d: dict[str, Any] = {"spec_id": self.spec_id, "text": self.text, "ctor": self.ctor}
        if self.pred is not None:
            d["pred"] = self.pred
        if self.rank is not None:
            d["rank"] = self.rank
        if self.payload_type is not None:
            d["payload_type"] = self.payload_type
        if self.is_list:
            d["is_list"] = True
        return d

    @staticmethod
    def from_dict(d: dict[str, Any]) -> CtorSpec:
        ctor = str(d["ctor"])
        return CtorSpec(
            spec_id=str(d.get("spec_id") or d.get("id") or ""),
            text=str(d.get("text") or ctor),
            ctor=ctor,
            pred=d.get("pred"),
            rank=int(d["rank"]) if d.get("rank") is not None else None,
            payload_type=d.get("payload_type"),
            is_list=bool(d.get("is_list", False)),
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
        d: dict[str, Any] = {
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
            "params": [p.to_dict() for p in self.params],
            "return_type": self.return_type,
            "effect": self.effect,
            "error_type": self.error_type,
            "manual": self.manual,
            "member_of": self.member_of,
            "ctor": self.ctor,
            "field_name": self.field_name,
            "elem_fn": self.elem_fn,
            "list_helper": self.list_helper,
            "fields": [f.to_dict() for f in self.fields] if self.fields is not None else None,
            "ctors": [c.to_dict() for c in self.ctors] if self.ctors is not None else None,
            "context_params": [p.to_dict() for p in self.context_params],
            "data_lean_attrs": self.data_lean_attrs,
        }
        if self.aliasing is not None:
            d["aliasing"] = self.aliasing
        if self.value_type is not None:
            d["value_type"] = self.value_type
        if self.refined_type is not None:
            d["refined_type"] = self.refined_type
        if self.refined_base is not None:
            d["refined_base"] = self.refined_base
        if self.invariant_fn is not None:
            d["invariant_fn"] = self.invariant_fn
        if self.fixed_len is not None:
            d["fixed_len"] = self.fixed_len
        if self.unit_meta is not None:
            def _json_safe(v: Any) -> Any:
                if hasattr(v, "to_dict") and callable(v.to_dict):
                    return v.to_dict()
                if isinstance(v, dict):
                    return {str(k): _json_safe(val) for k, val in v.items()}
                if isinstance(v, (list, tuple)):
                    return [_json_safe(item) for item in v]
                return v

            d["unit_meta"] = _json_safe(self.unit_meta)
        if self.rank is not None:
            d["rank"] = self.rank
        return d

    @staticmethod
    def from_dict(d: dict[str, Any]) -> Symbol:
        raw_params = d.get("params")
        if isinstance(raw_params, str):
            params = parse_lean_params(raw_params)
        else:
            params = [ParamSpec.from_dict(p) for p in (raw_params or [])]
        raw_ctx = d.get("context_params")
        if isinstance(raw_ctx, str):
            ctx_params = parse_lean_params(raw_ctx)
        else:
            ctx_params = [ParamSpec.from_dict(p) for p in (raw_ctx or [])]
        return Symbol(
            spec=str(d["spec"]).lower(),
            id=str(d["id"]),
            lean_name=str(d["lean_name"]),
            local_name=str(d.get("local_name") or d["lean_name"].split(".")[-1]),
            kind=str(d.get("kind") or "algorithm"),
            module=d.get("module"),
            old_ids=list(d.get("old_ids") or []),
            link_texts=list(d.get("link_texts") or []),
            dfn_type=str(d.get("dfn_type") or "dfn"),
            dfn_for=list(d.get("dfn_for") or []),
            type=str(d.get("type") or ""),
            params=params,
            return_type=str(d.get("return_type") or d.get("ret") or ""),
            effect=str(d.get("effect") or "pure"),
            aliasing=d.get("aliasing"),
            error_type=d.get("error_type") if d.get("error_type") is not None else d.get("error-type"),
            manual=d.get("manual"),
            member_of=d.get("member_of"),
            ctor=d.get("ctor"),
            rank=int(d["rank"]) if d.get("rank") is not None else None,
            field_name=d.get("field_name") if d.get("field_name") is not None else d.get("field"),
            elem_fn=d.get("elem_fn"),
            list_helper=d.get("list_helper"),
            value_type=d.get("value_type") if d.get("value_type") is not None else d.get("value-type"),
            refined_type=d.get("refined_type"),
            refined_base=d.get("refined_base"),
            invariant_fn=d.get("invariant_fn"),
            fixed_len=int(d["fixed_len"]) if d.get("fixed_len") is not None else None,
            fields=[FieldSpec.from_dict(f) for f in d["fields"]] if d.get("fields") is not None else None,
            ctors=[CtorSpec.from_dict(c) for c in d["ctors"]] if d.get("ctors") is not None else None,
            context_params=ctx_params,
            unit_meta=d.get("unit_meta"),
            data_lean_attrs=dict(d.get("data_lean_attrs") or {}),
        )


def _norm_base_url(url: str) -> str:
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
        for bu in loaded.base_urls:
            self.base_url_to_spec[_norm_base_url(bu)] = loaded.shortname

    def register(self, sym: Symbol, *, is_local: bool = False) -> None:
        self.by_key[(sym.spec, sym.id)] = sym
        for oid in sym.old_ids:
            self.by_key.setdefault((sym.spec, oid), sym)
        # Never let a thin `kind="type"` alias (e.g. a secondary `<dfn lean-manual="...">`) clobber a rich local type definition.
        rich_kinds = ("struct", "enum", "sum", "set-family")
        existing_ln = self.by_lean_name.get(sym.lean_name)
        if existing_ln is None or not (sym.kind == "type" and existing_ln.kind in rich_kinds):
            self.by_lean_name[sym.lean_name] = sym
        existing_loc = self.by_local_name.get(sym.local_name)
        if existing_loc is None or not (sym.kind == "type" and existing_loc.kind in rich_kinds):
            self.by_local_name[sym.local_name] = sym
        for lt in sym.link_texts:
            self.by_text.setdefault((sym.spec, lt.lower()), []).append(sym)
        if sym.refined_type:
            self.refined_types[sym.refined_type] = sym
            ns = sym.lean_name.rsplit(".", 1)[0] if "." in sym.lean_name else self.namespace
            qual_rt = bs_lean.qualifyLeanName(sym.refined_type, ns)
            self.refined_types[qual_rt] = sym
        self.register_wrapper_type(sym)
        if is_local:
            self.local_symbols[sym.id] = sym

    def register_wrapper_type(self, sym: Symbol) -> None:
        """Index a manual wrapper type once its underlying refined base type is known."""
        if (
            sym.manual
            and sym.refined_base
            and not sym.refined_type
            and sym.manual != sym.refined_base
            and sym.manual.split(".")[-1] != sym.refined_base.split(".")[-1]
        ):
            for k in (sym.manual, sym.lean_name, sym.local_name, sym.manual.split(".")[-1]):
                if k:
                    self.wrapper_types[k] = sym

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
        sym = self.find_by_type_name(key)
        if sym is None and self.namespace and key.startswith(self.namespace + "."):
            sym = self.find_by_type_name(key[len(self.namespace) + 1 :])
        if sym is not None and sym.kind in ("sum", "type") and sym.ctors:
            return sym
        return None

    def find_sum_parent_for_variant(self, sym: Symbol) -> tuple[Symbol, CtorSpec] | None:
        """If `sym` is a variant of a compiled or manual sum type, return `(parent_sum_sym, CtorSpec)`."""
        manual_hit = self.manual_sum_variants.get(sym.id)
        if manual_hit is not None:
            return manual_hit
        if sym.kind == "sum" and sym.member_of and sym.ctor:
            parent = self.find_sum_type(sym.member_of)
            if parent is not None and parent.ctors:
                cspec = next((c for c in parent.ctors if c.ctor == sym.ctor), None)
                if cspec is not None:
                    return (parent, cspec)
        return None

    def collect_focused_inv_deps(self, inv_roots: list[str], markers: list[str]) -> list[str]:
        """Collect transitive deps only from `.Invariant` clauses matching `markers`, falling back to full deps if none match."""
        focused_seeds: list[str] = []
        matched_any = False
        for root in inv_roots:
            clauses = self.inv_clause_deps.get(root)
            if not clauses:
                continue
            for c_str, c_deps in clauses:
                if any(m and m in c_str for m in markers):
                    matched_any = True
                    for d in c_deps:
                        if d not in focused_seeds:
                            focused_seeds.append(d)
        if not matched_any:
            return self.collect_transitive_pred_deps(inv_roots)
        out: list[str] = list(inv_roots)
        for d in self.collect_transitive_pred_deps(focused_seeds):
            if d not in out:
                out.append(d)
        return out

    def record_pred_deps(self, pred_name: str, deps: list[str]) -> None:
        cur = self.pred_deps.setdefault(pred_name, [])
        for d in deps:
            if d and d != pred_name and d not in cur:
                cur.append(d)

    def collect_transitive_pred_deps(self, roots: list[str]) -> list[str]:
        out: list[str] = []
        seen: set[str] = set()
        queue = list(roots)
        while queue:
            nm = queue.pop(0)
            if not nm or nm in seen:
                continue
            seen.add(nm)
            out.append(nm)
            deps = list(self.pred_deps.get(nm, []))
            sym = self.by_lean_name.get(nm) or self.by_local_name.get(nm)
            if sym is not None:
                for alt in (sym.local_name, sym.lean_name):
                    if alt != nm:
                        deps.extend(self.pred_deps.get(alt, []))
            for dep in deps:
                dsym = self.by_lean_name.get(dep) or self.by_local_name.get(dep)
                rendered = self.ref_for_lean(dsym) if dsym is not None else dep
                if rendered not in seen:
                    queue.append(rendered)
        return out

    def extract_local_pred_names(self, text: str) -> list[str]:
        out: list[str] = []
        for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", text):
            sym = self.by_local_name.get(tok)
            if sym is not None and sym.spec == self.current_spec and sym.kind in ("set", "predicate") and tok not in out:
                out.append(tok)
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
        for bu in data.get("base_urls") or []:
            self.base_url_to_spec[_norm_base_url(str(bu))] = spec_name
        for sym_key, sym_dict in (data.get("symbols") or {}).items():
            merged = dict(sym_dict)
            merged.setdefault("spec", spec_name)
            merged.setdefault("id", str(sym_key))
            sym = Symbol.from_dict(merged)
            self.register(sym, is_local=False)
        for pnm, pdeps in (data.get("pred_deps") or {}).items():
            if isinstance(pdeps, list):
                self.record_pred_deps(str(pnm), [str(d) for d in pdeps])
        return data

    def ref_for_lean(self, sym: Symbol) -> str:
        """Render a symbol name for generated Lean code in `self.namespace`."""
        if sym.manual is not None:
            return sym.manual
        if sym.spec == self.current_spec:
            return sym.local_name
        return sym.lean_name

    def ref_for_lean_refined(self, sym: Symbol) -> str:
        """Render the refinement struct name for a predicate symbol (`refined_type`)."""
        rt = sym.refined_type or ""
        if not rt or sym.spec == self.current_spec:
            return rt
        ns = sym.lean_name.rsplit(".", 1)[0] if "." in sym.lean_name else None
        return bs_lean.qualifyLeanName(rt, ns)

    def resolve_href(self, href: str) -> Symbol | None:
        href = href.strip()
        if not href:
            return None
        if href.startswith("#"):
            frag = href[1:]
            return self.by_key.get((self.current_spec, frag))
        if "#" in href:
            base, frag = href.split("#", 1)
            # 1. Exact Ref.spec recorded by Bikeshed's processAutolinks
            sp = self.href_to_spec.get(href)
            if sp and (sp, frag) in self.by_key:
                return self.by_key[(sp, frag)]
            # 2. Match base URL against manifest base_urls
            sp2 = self.base_url_to_spec.get(_norm_base_url(base))
            if sp2 and (sp2, frag) in self.by_key:
                return self.by_key[(sp2, frag)]
            # 3. Match by spec shortname prefix if URL hostname/path matches an imported manifest spec
            for (k_spec, k_frag), sym in self.by_key.items():
                if k_frag == frag and (
                    f"://{k_spec}." in base.lower()
                    or f"/{k_spec}/" in (base.lower() + "/")
                    or base.lower().endswith(f"/{k_spec}")
                ):
                    return sym
        return None

    def resolve_tok(self, tok: Tok, line: int, *, required: bool = True) -> Symbol | None:
        if tok.kind != "ref":
            return None
        sym = self.resolve_href(tok.href)
        if sym is not None:
            return sym
        # Fallback: match explicit `bs-link-spec` + link text when href was synthetic
        sp = (tok.meta.get("bs-link-spec") or self.current_spec).lower()
        for key_txt in filter(None, (tok.lt.lower(), tok.val.lower())):
            cands = self.by_text.get((sp, key_txt), [])
            if len(cands) == 1:
                return cands[0]
            if not sp or sp != self.current_spec:
                cands_local = self.by_text.get((self.current_spec, key_txt), [])
                if len(cands_local) == 1:
                    return cands_local[0]
        if required:
            raise CompileError(
                f"Unresolved specification link [{tok.val}] (href={tok.href!r}); "
                "import its manifest (generated or hand-authored `*.lean-manifest.json`) via `--import-manifest`.",
                source=self.source_name,
                line=line,
            )
        return None

    def find_by_type_name(self, name: str) -> Symbol | None:
        return self.by_lean_name.get(name) or self.by_local_name.get(name)

    def find_enum_ctor_for_type(self, enum_type: str | None, tok: Tok) -> CtorSpec | None:
        sym = self.resolve_tok(tok, 0, required=False)
        if sym is not None and sym.ctor:
            if enum_type is None or sym.member_of in (enum_type, enum_type.split(".")[-1]):
                return CtorSpec(spec_id=sym.id, text=sym.link_texts[0] if sym.link_texts else tok.val, ctor=sym.ctor)
        if enum_type:
            esym = self.find_by_type_name(enum_type)
            if esym and esym.ctors:
                key = (tok.lt or tok.val).lower().strip()
                for c in esym.ctors:
                    if c.text.lower() == key or c.ctor.lower() == key:
                        return c
        return None

    def build_manifest(
        self,
        *,
        base_urls: list[str],
        module: str | None,
        imports: list[str],
        aliasing: str | None = None,
    ) -> dict[str, Any]:
        m: dict[str, Any] = {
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
        for lsym in self.local_symbols.values():
            raw_deps = self.pred_deps.get(lsym.local_name) or self.pred_deps.get(lsym.lean_name)
            if raw_deps:
                qual_deps: list[str] = []
                for d in raw_deps:
                    dsym = self.by_local_name.get(d) or self.by_lean_name.get(d)
                    q = dsym.lean_name if dsym is not None else d
                    if q not in qual_deps:
                        qual_deps.append(q)
                if qual_deps:
                    local_pdeps[lsym.lean_name] = qual_deps
        if local_pdeps:
            m["pred_deps"] = local_pdeps
        return m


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
    frag_id = (dfn.get("id") or "").strip()
    manual = el_attr(dfn, "data-lean-manual")
    if manual is not None:
        qual = el_attr(dfn, "data-lean-name") or manual
        loc = local_name or qual.split(".")[-1]
        mod = el_attr(dfn, "data-lean-module")
    else:
        qual = el_attr(dfn, "data-lean-name") or (
            bs_lean.qualifyLeanName(local_name, namespace) if local_name else ""
        )
        if not local_name:
            if namespace and qual.startswith(namespace + "."):
                loc = qual[len(namespace) + 1 :]
            else:
                loc = qual
        else:
            loc = local_name
            if not qual:
                qual = bs_lean.qualifyLeanName(loc, namespace)
        mod = el_attr(dfn, "data-lean-module") or module

    dfn_for_raw = dfn.get("data-dfn-for") or ""
    dfn_for = [x.strip() for x in dfn_for_raw.split(",") if x.strip()]
    kw = dict(kwargs)
    if not kw.get("type"):
        attr_ty = el_attr(dfn, "data-lean-type")
        if attr_ty:
            kw["type"] = attr_ty
    if "aliasing" not in kw:
        kw["aliasing"] = el_attr(dfn, "data-lean-aliasing")
    return Symbol(
        spec=spec.lower(),
        id=frag_id,
        lean_name=qual,
        local_name=loc,
        kind=kind,
        module=mod,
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
        **kw,
    )
