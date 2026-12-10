"""Spec-agnostic writing-grammar (`lean-kind=grammar`) compiler to Lean 4 `Prop` definitions."""

from __future__ import annotations

from dataclasses import dataclass, field
import re
from typing import Any

from bikeshed import lean as bs_lean
from bikeshed.h.tree import Element

from .dom import (
    CompileError,
    Tok,
    clean_ws,
    direct_children,
    el_attr,
    el_line,
    el_text,
    is_ignored,
    lean_char,
    lean_str,
    sanitize_ident,
    tok_str,
    tokenize_inline,
)
from .codegen import _resolve_sym_as_lean_type
from .expr import ExprCompiler
from .symbols import ParamSpec, Symbol, SymbolRegistry, explicit_params, extract_text_typeclasses, is_proof_param, parse_lean_params, uint_bound

_WORD_COUNTS: dict[str, int] = {
    "one": 1, "two": 2, "three": 3, "four": 4, "five": 5,
    "six": 6, "seven": 7, "eight": 8, "nine": 9, "ten": 10,
}


@dataclass
class GExpr:
    kind: str
    data: dict[str, Any] = field(default_factory=dict)


@dataclass
class GrammarRuleEntry:
    sym: Symbol
    p_el: Element
    dfn_el: Element
    tail: list[Element]
    line: int
    local_params: list[ParamSpec]
    direct_ctx_params: list[ParamSpec]
    explicit_ctx_params: bool = False
    ast: GExpr | None = None
    ctx_params: list[ParamSpec] = field(default_factory=list)


class GrammarCompiler:
    """Compiles opted-in `lean-kind=grammar` rules into topologically ordered Lean `Prop`s."""

    def __init__(
        self,
        reg: SymbolRegistry,
        ignored_classes: frozenset[str],
        source: str,
    ) -> None:
        self.reg = reg
        self.ignored = ignored_classes
        self.source = source
        self.entries: dict[str, GrammarRuleEntry] = {}  # sym.id -> GrammarRuleEntry
        self.order_added: list[str] = []
        self.measure_dfn_ids: set[str] = set()
        # Maps rule sym.id -> additive weight `plus K` parsed from measure definitions
        self.measure_weights: dict[str, int] = {}
        self.ctx_origin_lines: dict[str, int] = {}

    @staticmethod
    def _alloc_var(base: str, used: frozenset[str], *, sibling_total: int = 1, sibling_idx: int = 1) -> str:
        """Pick a descriptive existential variable name, appending a small 1-based index only on collision or sibling multiplicity."""
        if sibling_total > 1:
            n = sibling_idx
            while f"{base}{n}" in used:
                n += 1
            return f"{base}{n}"
        if base not in used:
            return base
        n = 2
        while f"{base}{n}" in used:
            n += 1
        return f"{base}{n}"

    def add_rule(
        self,
        sym: Symbol,
        p_el: Element,
        dfn_el: Element,
        tail: list[Element],
        *,
        scope_ctx_params: str | None = None,
    ) -> None:
        line = el_line(dfn_el) or el_line(p_el)
        ctx_raw = (
            el_attr(dfn_el, "data-lean-context-params")
            or el_attr(p_el, "data-lean-context-params")
            or scope_ctx_params
            or ""
        )
        direct_ctx = parse_lean_params(ctx_raw) if ctx_raw else []
        for cp in direct_ctx:
            prev_ln = self.ctx_origin_lines.get(cp.name)
            if prev_ln is None or line < prev_ln:
                self.ctx_origin_lines[cp.name] = line
        self.entries[sym.id] = GrammarRuleEntry(
            sym=sym,
            p_el=p_el,
            dfn_el=dfn_el,
            tail=tail,
            line=line,
            local_params=[],
            direct_ctx_params=direct_ctx,
            explicit_ctx_params=bool(direct_ctx),
        )
        self.order_added.append(sym.id)

    @staticmethod
    def _split_sentences(toks: list[Tok]) -> list[list[Tok]]:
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

    @staticmethod
    def _split_measure_sentence(sent: list[Tok]) -> tuple[list[Tok], list[Tok]] | None:
        """Split a sentence around `is the number of`, returning `(before, after)` if present."""
        pat = re.compile(r"\bis\s+the\s+number\s+of\b", re.I)
        before: list[Tok] = []
        after: list[Tok] = []
        found = False
        for t in sent:
            if not found and t.kind == "text":
                m = pat.search(t.val)
                if m:
                    pre = t.val[: m.start()].strip()
                    post = t.val[m.end() :].strip()
                    if pre:
                        before.append(Tok("text", pre))
                    if post:
                        after.append(Tok("text", post))
                    found = True
                    continue
            if found:
                after.append(t)
            else:
                before.append(t)
        return (before, after) if found else None

    def is_measure_paragraph(self, p_el: Element, dfn_el: Element) -> bool:
        """Return True if `<p>` defines a grammar piece-count measure (`The <dfn>...</dfn> of a <rule> is the number of ...`)."""
        frag = (dfn_el.get("id") or "").strip()
        toks = tokenize_inline(p_el, self.ignored)
        sents = self._split_sentences(toks)
        if not sents:
            return False
        first = sents[0]
        dfn_idx = next(
            (i for i, t in enumerate(first) if t.kind == "dfn" and (not frag or t.meta.get("id") == frag)),
            -1,
        )
        if dfn_idx < 0:
            return False
        pre_txt = " ".join(t.val.lower() for t in first[:dfn_idx] if t.kind == "text").strip()
        if pre_txt != "the":
            return False
        split = self._split_measure_sentence(first[dfn_idx + 1 :])
        if split is None:
            return False
        before_num, after_num = split
        before_txt = " ".join(t.val.lower() for t in before_num if t.kind == "text").strip()
        if not re.match(r"^of\s+(?:a|an|the)\b", before_txt):
            return False
        line = el_line(p_el)
        has_subj_rule = any(
            t.kind == "ref"
            and (rs := self.reg.resolve_tok(t, line, required=False)) is not None
            and rs.id in self.entries
            and rs.id != frag
            for t in before_num
        )
        has_counted_ref = any(t.kind == "ref" for t in after_num)
        return has_subj_rule and has_counted_ref

    def register_measure_paragraph(self, p_el: Element, dfn_el: Element) -> None:
        """Register a grammar measure paragraph, synthesizing `(<measureParam> : Nat)` on subject rules and `plus K` weights."""
        frag = (dfn_el.get("id") or "").strip()
        if frag:
            self.measure_dfn_ids.add(frag)
            if frag in self.entries:
                del self.entries[frag]
                self.order_added = [sid for sid in self.order_added if sid != frag]
        raw_measure = clean_ws(el_text(dfn_el, self.ignored))
        derived_measure = bs_lean.deriveLeanName(raw_measure, "const") if raw_measure else ""
        measure_param = sanitize_ident(derived_measure) if derived_measure and derived_measure != "unnamed" else "measure"
        toks = tokenize_inline(p_el, self.ignored)
        line = el_line(p_el)
        for sent in self._split_sentences(toks):
            split = self._split_measure_sentence(sent)
            if split is None:
                continue
            before_num, after_num = split
            subj_entry: GrammarRuleEntry | None = None
            for t in before_num:
                if t.kind == "ref":
                    rsym = self.reg.resolve_tok(t, line, required=False)
                    if rsym is not None and rsym.id != frag and rsym.id in self.entries:
                        subj_entry = self.entries[rsym.id]
                        break
            if subj_entry is None:
                continue
            if not subj_entry.local_params:
                subj_entry.local_params = [ParamSpec(name=measure_param, type="Nat")]
            after_txt = " ".join(t.val.lower() for t in after_num if t.kind == "text")
            m_plus = re.search(r"\bplus\s+(\d+)\b", after_txt)
            if m_plus:
                self.measure_weights[subj_entry.sym.id] = int(m_plus.group(1))

    def _resolve_rule_ref(self, tok: Tok, line: int) -> GrammarRuleEntry | None:
        sym = self.reg.resolve_tok(tok, line, required=False)
        if sym is not None and sym.id in self.entries:
            return self.entries[sym.id]
        return None

    def _infer_opt_ctx_param_from_toks(self, entry: GrammarRuleEntry, toks: list[Tok], line: int) -> ParamSpec | None:
        """Synthesize an `Option <T>` context param from a `type`/`struct` `<ref>` in `toks` when not explicitly declared."""
        for t in toks:
            if t.kind != "ref":
                continue
            sym = self.reg.resolve_tok(t, line, required=False)
            if sym is None or sym.field_name is not None or sym.kind not in ("type", "struct"):
                continue
            target_ty = _resolve_sym_as_lean_type(sym, self.reg) or self.reg.ref_for_lean(sym)
            if not target_ty:
                continue
            target_primary = sym.link_texts[0] if sym.link_texts else target_ty
            if sym.manual:
                t_sym = self.reg.find_by_type_name(sym.manual)
                if t_sym is not None and t_sym.link_texts:
                    target_primary = t_sym.link_texts[0]
            ref_txt = t.val.strip()
            if ref_txt.lower() != target_primary.strip().lower():
                pname = sanitize_ident(bs_lean.deriveSumCtorName(ref_txt, target_primary))
            else:
                pname = sanitize_ident(ref_txt)
            p = ParamSpec(name=pname, type=f"Option {target_ty}")
            if not any(existing.name == p.name for existing in entry.direct_ctx_params):
                entry.direct_ctx_params.append(p)
            prev_ln = self.ctx_origin_lines.get(p.name)
            if prev_ln is None or entry.line < prev_ln:
                self.ctx_origin_lines[p.name] = entry.line
            return p
        return None

    def discover_implicit_ctx_params(self) -> None:
        """Pre-discover implicit `Option <Struct>` context params on grammar rules before whole-spec propagation."""
        for sid in self.order_added:
            entry = self.entries[sid]
            p_toks = tokenize_inline(entry.p_el, self.ignored)
            p_txt = " ".join(t.val.lower() for t in p_toks if t.kind == "text")
            if "requires a non-null" in p_txt:
                after_nn = ExprCompiler._toks_after_re(p_toks, r"\bnon-null\b")
                if self._find_opt_ctx_param(entry, after_nn or p_toks, entry.line, allow_infer=False) is None:
                    self._infer_opt_ctx_param_from_toks(entry, after_nn or p_toks, entry.line)
            for tail_el in entry.tail:
                if tail_el.tag != "ul":
                    continue
                for li in direct_children(tail_el, "li", self.ignored):
                    li_line = el_line(li) or entry.line
                    ps = direct_children(li, "p", self.ignored)
                    lead_toks = tokenize_inline(ps[0] if ps else li, self.ignored)
                    lead_txt = " ".join(t.val.lower() for t in lead_toks if t.kind == "text")
                    dls = direct_children(li, "dl", self.ignored)
                    if dls and "switching on" in lead_txt:
                        if self._find_opt_ctx_param(entry, lead_toks, li_line, allow_infer=False) is None:
                            self._infer_opt_ctx_param_from_toks(entry, lead_toks, li_line)
                    elif "when a non-null" in lead_txt and "is given" in lead_txt:
                        after_nn = ExprCompiler._toks_after_re(lead_toks, r"\bnon-null\b")
                        if self._find_opt_ctx_param(entry, after_nn or lead_toks, li_line, allow_infer=False) is None:
                            self._infer_opt_ctx_param_from_toks(entry, after_nn or lead_toks, li_line)
                    elif lead_txt.startswith("if "):
                        if self._find_opt_ctx_param(entry, lead_toks, li_line, allow_infer=False) is None:
                            self._infer_opt_ctx_param_from_toks(entry, lead_toks, li_line)

    def _find_opt_ctx_param(
        self,
        entry: GrammarRuleEntry,
        toks: list[Tok],
        line: int,
        *,
        allow_infer: bool = True,
    ) -> ParamSpec | None:
        """Find (or infer) a context param of type `Option <T>` matching a `<ref>` in `toks`."""
        ref_types: set[str] = set()
        for t in toks:
            if t.kind == "ref":
                sym = self.reg.resolve_tok(t, line, required=False)
                if sym is not None:
                    ref_types.add(self.reg.ref_for_lean(sym))
                    ref_types.add(sym.local_name)
                    ref_types.add(sym.lean_name)
        all_ctx = list(entry.direct_ctx_params) + list(entry.ctx_params) + list(entry.sym.context_params)
        for p in all_ctx:
            if p.type.startswith("Option "):
                inner = p.type[len("Option ") :].strip()
                if not ref_types or inner in ref_types or inner.split(".")[-1] in ref_types:
                    return p
        fallback = next((p for p in all_ctx if p.type.startswith("Option ")), None)
        if fallback is not None:
            return fallback
        if allow_infer:
            return self._infer_opt_ctx_param_from_toks(entry, toks, line)
        return None

    def _parse_all(self) -> None:
        for sid in self.order_added:
            entry = self.entries[sid]
            entry.ast = self._parse_rule_body(entry)
        self._propagate_context_params()

    def _collect_rule_deps(self, g: GExpr) -> list[str]:
        if g.kind in ("ref", "rule_match_filter"):
            return [g.data["target_id"]]
        if g.kind == "measure_split":
            out: list[str] = []
            if g.data.get("pre_id"):
                out.append(g.data["pre_id"])
            out.extend(g.data.get("post_ids", []))
            return out
        if g.kind == "switch":
            out = []
            for _, body in g.data.get("cases", []):
                out.extend(self._collect_rule_deps(body))
            if g.data.get("default") is not None:
                out.extend(self._collect_rule_deps(g.data["default"]))
            return out
        out = []
        for v in g.data.values():
            if isinstance(v, GExpr):
                out.extend(self._collect_rule_deps(v))
            elif isinstance(v, list):
                for item in v:
                    if isinstance(item, GExpr):
                        out.extend(self._collect_rule_deps(item))
        return out

    def _collect_pred_sym_deps(self, g: GExpr) -> list[Symbol]:
        if g.kind == "pred_sym":
            return [g.data["sym"]]
        if g.kind == "rule_match_filter":
            return list(g.data.get("pred_syms", []))
        if g.kind == "switch":
            out: list[Symbol] = []
            for _, body in g.data.get("cases", []):
                out.extend(self._collect_pred_sym_deps(body))
            if g.data.get("default") is not None:
                out.extend(self._collect_pred_sym_deps(g.data["default"]))
            return out
        out = []
        for v in g.data.values():
            if isinstance(v, GExpr):
                out.extend(self._collect_pred_sym_deps(v))
            elif isinstance(v, list):
                for item in v:
                    if isinstance(item, GExpr):
                        out.extend(self._collect_pred_sym_deps(item))
        return out

    def _propagate_context_params(self) -> None:
        for sid in self.order_added:
            e = self.entries[sid]
            e.ctx_params = list(e.direct_ctx_params)
            seen = {p.name for p in e.ctx_params}
            for p in e.sym.context_params:
                if p.name not in seen:
                    e.ctx_params.append(p)
                    seen.add(p.name)

        changed = True
        while changed:
            changed = False
            for sid in self.order_added:
                e = self.entries[sid]
                assert e.ast is not None
                existing_names = {p.name for p in e.ctx_params}
                for psym in self._collect_pred_sym_deps(e.ast):
                    for p in psym.context_params:
                        if p.name not in existing_names:
                            e.ctx_params.append(p)
                            existing_names.add(p.name)
                            changed = True
                for dep_id in self._collect_rule_deps(e.ast):
                    dep = self.entries.get(dep_id)
                    if dep is None:
                        continue
                    for p in dep.ctx_params:
                        if p.name not in existing_names:
                            e.ctx_params.append(p)
                            existing_names.add(p.name)
                            changed = True

        # Order inferred/propagated context params deterministically by origin line (preserving explicit author order).
        for sid in self.order_added:
            e = self.entries[sid]
            if not e.explicit_ctx_params and len(e.ctx_params) > 1:
                e.ctx_params = [
                    p
                    for _, p in sorted(
                        enumerate(e.ctx_params),
                        key=lambda pair: (self.ctx_origin_lines.get(pair[1].name, 10**9), pair[0]),
                    )
                ]

    def _parse_rule_body(self, entry: GrammarRuleEntry) -> GExpr:
        toks = tokenize_inline(entry.p_el, self.ignored)
        line = entry.line
        rhs_toks = self._strip_rule_lhs(toks, line)
        rhs_txt = " ".join(t.val.lower() for t in rhs_toks if t.kind == "text")

        uls = [n for n in entry.tail if n.tag == "ul"]
        dls = [n for n in entry.tail if n.tag == "dl"]
        post_ps = [n for n in entry.tail if n.tag == "p"]

        full_txt = " ".join(t.val.lower() for t in toks if t.kind == "text")
        req_nonnull = "requires a non-null" in full_txt

        if dls:
            core = self._parse_switch_dl(entry, dls[0], line)
        elif uls:
            branches: list[GExpr] = []
            for li in direct_children(uls[0], "li", self.ignored):
                branches.extend(self._parse_ul_item(entry, li))
            alt = GExpr("alt", {"branches": branches})
            if "optionally followed by one of the following" in rhs_txt:
                pre_toks = self._toks_before_phrase(rhs_toks, r",?\s*optionally\s+followed\s+by\s+one\s+of\s+the\s+following")
                base_e = self._parse_inline(entry, pre_toks, line)
                core = GExpr("seq", {"items": [base_e, GExpr("opt", {"body": alt})]})
            elif (
                "must be one of" in full_txt
                or "one of the following" in rhs_txt
                or not rhs_toks
                or rhs_txt in (":", "")
            ):
                core = alt
            else:
                raise CompileError(
                    f"Unhandled <p>+<ul> grammar header for '{entry.sym.local_name}': {tok_str(rhs_toks)}",
                    source=self.source,
                    line=line,
                )
        else:
            core = self._parse_inline(entry, rhs_toks, line)

        for post_p in post_ps:
            ptoks = tokenize_inline(post_p, self.ignored)
            stripped = self._strip_leading_text(ptoks, r"^any\s+")
            suffix_g = self._parse_inline(entry, stripped, el_line(post_p) or line)
            core = GExpr("seq", {"items": [core, suffix_g]})

        if req_nonnull:
            ctx_p = self._find_opt_ctx_param(entry, toks, line)
            if ctx_p is None:
                raise CompileError(
                    f"Grammar rule '{entry.sym.local_name}' requires a non-null context parameter; add `lean-context-params`.",
                    source=self.source,
                    line=line,
                )
            core = GExpr("guard_nonnull", {"param": ctx_p.name, "body": core})
        return core

    def _parse_switch_dl(self, entry: GrammarRuleEntry, dl: Element, line: int) -> GExpr:
        ec = ExprCompiler(self.reg, self.source)
        env = {p.name: p.name for p in entry.direct_ctx_params if not p.implicit and not p.instance}
        for p in entry.direct_ctx_params:
            if not p.implicit and not p.instance:
                env[f"_ty_{p.name}"] = p.type
        cases: list[tuple[str, GExpr]] = []
        default_body: GExpr | None = None
        pending_dts: list[Element] = []
        for ch in dl.children:
            if not isinstance(ch, Element) or is_ignored(ch, self.ignored):
                continue
            if ch.tag == "dt":
                pending_dts.append(ch)
            elif ch.tag == "dd":
                dd_ps = direct_children(ch, "p", self.ignored)
                dd_toks = tokenize_inline(dd_ps[0] if dd_ps else ch, self.ignored)
                body = self._parse_inline(entry, dd_toks, el_line(ch) or line)
                for dt in pending_dts:
                    dt_toks = tokenize_inline(dt, self.ignored)
                    dt_txt = " ".join(t.val.lower() for t in dt_toks if t.kind == "text").strip(" ,:")
                    if dt_txt in ("otherwise", "else", "default"):
                        default_body = body
                    else:
                        stripped = self._strip_leading_text(dt_toks, r"^if\s+")
                        cond_e = ec.compile_cond_toks(stripped, env, el_line(dt) or line)
                        cases.append((cond_e, body))
                pending_dts = []
        if not cases and default_body is None:
            raise CompileError(f"Empty `<dl>` switch in grammar rule '{entry.sym.local_name}'.", source=self.source, line=line)
        return GExpr("switch", {"cases": cases, "default": default_body})

    def _strip_rule_lhs(self, toks: list[Tok], line: int) -> list[Tok]:
        dfn_idx = next((i for i, t in enumerate(toks) if t.kind == "dfn"), None)
        if dfn_idx is None:
            raise CompileError(f"Expected <dfn> in grammar rule: {tok_str(toks)}", source=self.source, line=line)
        after = toks[dfn_idx + 1 :]
        for i, t in enumerate(after):
            if t.kind != "text":
                continue
            m = re.search(
                r"\b(?:must\s+be(?:\s+one\s+of\s+the\s+following:?)?|is(?:\s+defined\s+as)?)\b",
                t.val,
                flags=re.I,
            )
            if m:
                rem = t.val[m.end() :].lstrip(" :").strip()
                res = ([Tok("text", rem)] if rem else []) + after[i + 1 :]
                trimmed: list[Tok] = []
                for rt in res:
                    if rt.kind == "text":
                        m_end = re.search(r"\.(?:\s|$)", rt.val)
                        if m_end:
                            pre = rt.val[: m_end.start()].strip()
                            if pre:
                                trimmed.append(Tok("text", pre))
                            break
                    trimmed.append(rt)
                return trimmed
        raise CompileError(f"Could not find copula ('must be'/'is') in grammar rule: {tok_str(toks)}", source=self.source, line=line)

    @staticmethod
    def _strip_leading_text(toks: list[Tok], pat: str) -> list[Tok]:
        out = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
        if out and out[0].kind == "text":
            out[0].val = re.sub(pat, "", out[0].val, flags=re.I).strip()
            if not out[0].val:
                out.pop(0)
        if out and out[-1].kind == "text":
            out[-1].val = out[-1].val.rstrip(".").strip()
            if not out[-1].val:
                out.pop()
        return out

    @staticmethod
    def _toks_before_phrase(toks: list[Tok], pat: str) -> list[Tok]:
        out: list[Tok] = []
        for t in toks:
            if t.kind == "text":
                m = re.search(pat, t.val, flags=re.I)
                if m:
                    pre = t.val[: m.start()].strip()
                    if pre:
                        out.append(Tok("text", pre))
                    return out
            out.append(t)
        return out

    def _parse_ul_item(self, entry: GrammarRuleEntry, li: Element) -> list[GExpr]:
        line = el_line(li)
        ps = direct_children(li, "p", self.ignored)
        dls = direct_children(li, "dl", self.ignored)
        if dls:
            # Generic `switching on <ctx>'s <field>:`
            lead_toks = tokenize_inline(ps[0] if ps else li, self.ignored)
            ctx_p = self._find_opt_ctx_param(entry, lead_toks, line)
            field_name: str | None = None
            field_ty: str = ""
            for t in lead_toks:
                if t.kind == "ref":
                    rsym = self.reg.resolve_tok(t, line, required=False)
                    if rsym is not None and rsym.field_name:
                        field_name = rsym.field_name
                        field_ty = rsym.type or rsym.return_type or ""
                        break
            if ctx_p is None or field_name is None:
                raise CompileError(
                    f"Grammar `<dl class=switch>` requires an Option context param and a struct field link: {tok_str(lead_toks)}",
                    source=self.source,
                    line=line,
                )
            branches: list[GExpr] = []
            prev_conds: list[str] = []
            cur_dt: Element | None = None
            for ch in dls[0].children:
                if not isinstance(ch, Element) or is_ignored(ch, self.ignored):
                    continue
                if ch.tag == "dt":
                    cur_dt = ch
                elif ch.tag == "dd" and cur_dt is not None:
                    dt_toks = tokenize_inline(cur_dt, self.ignored)
                    dd_p = direct_children(ch, "p", self.ignored)
                    dd_toks = tokenize_inline(dd_p[0] if dd_p else ch, self.ignored)
                    dd_g = self._parse_inline(entry, dd_toks, el_line(ch) or line)
                    cond_expr = self._compile_switch_dt_cond(dt_toks, f"ctxVal.{field_name}", prev_conds, el_line(cur_dt) or line, val_ty=field_ty)
                    if not (len(dt_toks) == 1 and dt_toks[0].kind == "text" and dt_toks[0].val.strip().lower() in ("anything else", "otherwise")):
                        prev_conds.append(cond_expr)
                    branches.append(GExpr("guard_ctx_cond", {"param": ctx_p.name, "cond": cond_expr, "body": dd_g}))
                    cur_dt = None
            return branches
        toks = tokenize_inline(ps[0] if ps else li, self.ignored)
        return [self._parse_inline(entry, toks, line)]

    def _call_bool_pred(self, psym: Symbol, s_arg: str, prefix_args: list[str] | None = None, *, val_ty: str = "") -> str:
        """Emit a `Bool` predicate call on `s_arg`, guarding refined `String` params only when `s_arg` is a plain `String`."""
        fn = self.reg.ref_for_lean(psym)
        pargs = list(prefix_args or [])
        exp_ps = [p for p in psym.params if not p.implicit and not p.instance and not is_proof_param(p)]
        last_ty = exp_ps[-1].type if exp_ps else ""
        ref_sym = self.reg.find_refined_type(last_ty) if last_ty else None
        val_ref = self.reg.find_refined_type(val_ty) if val_ty else None
        if ref_sym is not None and (ref_sym.refined_base or "String") == "String":
            if val_ref is not None and val_ref.refined_type == ref_sym.refined_type:
                call_args = " ".join(pargs + [s_arg])
                return f"{fn} {call_args}"
            r_pred = self.reg.ref_for_lean(ref_sym)
            call_args = " ".join(pargs + [f"⟨{s_arg}, isValid⟩"])
            return f"(if isValid : {r_pred} ({s_arg}) = true then {fn} {call_args} else false)"
        arg_expr = f"{s_arg}.val" if (val_ref is not None and (val_ref.refined_base or "String") == "String" and last_ty == "String") else s_arg
        call_args = " ".join(pargs + [arg_expr])
        return f"{fn} {call_args}"

    def _compile_switch_dt_cond(
        self,
        dt_toks: list[Tok],
        val_expr: str,
        prev_conds: list[str],
        line: int,
        *,
        val_ty: str = "",
    ) -> str:
        txt = " ".join(t.val.lower() for t in dt_toks if t.kind == "text").strip(" .")
        codes = [t for t in dt_toks if t.kind == "code"]
        refs = [t for t in dt_toks if t.kind == "ref"]
        if txt in ("anything else", "otherwise") and not codes and not refs:
            if not prev_conds:
                return "True"
            return " ∧ ".join(f"¬({c})" for c in prev_conds)
        val_ref = self.reg.find_refined_type(val_ty) if val_ty else None
        cmp_expr = f"{val_expr}.val" if (val_ref is not None and (val_ref.refined_base or "String") == "String") else val_expr
        parts: list[str] = []
        if refs:
            for r in refs:
                rsym = self.reg.resolve_tok(r, line, required=True)
                assert rsym is not None
                if rsym.kind in ("predicate", "set", "lookup-table"):
                    parts.append(f"{self._call_bool_pred(rsym, val_expr, val_ty=val_ty)} = true")
            if codes and ("not" in txt or "excluding" in txt):
                for c in codes:
                    parts.append(f"{cmp_expr} ≠ {lean_str(c.val)}")
        elif len(codes) == 1:
            parts.append(f"{cmp_expr} = {lean_str(codes[0].val)}")
        else:
            raise CompileError(f"Unrecognized grammar switch case: {tok_str(dt_toks)}", source=self.source, line=line)
        return " ∧ ".join(parts)

    def _parse_inline(self, entry: GrammarRuleEntry, toks: list[Tok], line: int) -> GExpr:
        toks = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
        if toks and toks[-1].kind == "text":
            toks[-1].val = toks[-1].val.rstrip(".").strip()
            if not toks[-1].val:
                toks.pop()
        if not toks:
            raise CompileError("Empty grammar expression.", source=self.source, line=line)

        txt_all = " ".join(t.val.lower() for t in toks if t.kind == "text")
        full_plain = " ".join(t.val.lower() for t in toks if t.kind in ("text", "ref")).strip()

        # 1. `when a non-null <ctx> is given, <body>`
        if txt_all.startswith("when a non-null") and "is given" in txt_all:
            for i, t in enumerate(toks):
                if t.kind == "text" and "is given," in t.val.lower():
                    after = re.split(r"is\s+given,", t.val, maxsplit=1, flags=re.I)[1].strip()
                    sub = ([Tok("text", after)] if after else []) + toks[i + 1 :]
                    ctx_p = self._find_opt_ctx_param(entry, toks[: i + 1], line)
                    if ctx_p is None:
                        raise CompileError(f"Missing Option context param for non-null guard: {tok_str(toks)}", source=self.source, line=line)
                    return GExpr("guard_nonnull", {"param": ctx_p.name, "body": self._parse_inline(entry, sub, line)})

        # 2. `if <ctx> has [not / does not have] a[n] <pred-ref>, <body>`
        if txt_all.startswith("if "):
            for i, t in enumerate(toks):
                if t.kind == "ref":
                    rsym = self.reg.resolve_tok(t, line, required=False)
                    if rsym is not None and rsym.kind == "predicate" and i + 1 < len(toks):
                        pre_txt = " ".join(x.val.lower() for x in toks[:i] if x.kind == "text")
                        if "has" in pre_txt or "have" in pre_txt or "is" in pre_txt:
                            neg = "does not" in pre_txt or " not " in (" " + pre_txt + " ")
                            sub = toks[i + 1 :]
                            if sub and sub[0].kind == "text":
                                sub[0] = Tok("text", sub[0].val.lstrip(",").strip())
                                if not sub[0].val:
                                    sub.pop(0)
                            ctx_p = self._find_opt_ctx_param(entry, toks[:i], line)
                            if ctx_p is None:
                                raise CompileError(f"Missing Option context param in guard: {tok_str(toks)}", source=self.source, line=line)
                            pred_fn = self.reg.ref_for_lean(rsym)
                            want = "false" if neg else "true"
                            return GExpr(
                                "guard_ctx_cond",
                                {
                                    "param": ctx_p.name,
                                    "cond": f"{pred_fn} ctxVal = {want}",
                                    "body": self._parse_inline(entry, sub, line),
                                },
                            )

        # 3. Additive bounded measure split:
        # `<sep>, optionally preceded by <R1>, and optionally followed by [either] <R2> [or <R3>], such that the sum of the <measure> ... is at most <M>`
        if "such that the sum of the" in full_plain and "at most" in full_plain:
            m_max = re.search(r"at\s+most\s+(\d+)", full_plain)
            if not m_max:
                raise CompileError(f"Expected integer bound after 'at most': {tok_str(toks)}", source=self.source, line=line)
            max_total = int(m_max.group(1))
            lit_cps: list[int] = []
            for t in toks:
                if t.kind == "cp":
                    lit_cps.append(int(t.meta["int"]))
                elif t.kind == "text" and "," in t.val:
                    break
            sep_lit = "".join(chr(c) for c in lit_cps)
            rule_refs: list[str] = []
            for t in toks:
                if t.kind == "ref":
                    re_entry = self._resolve_rule_ref(t, line)
                    if re_entry is not None:
                        rule_refs.append(re_entry.sym.id)
            if len(rule_refs) < 2:
                raise CompileError(f"Expected at least 2 grammar rule refs in bounded split: {tok_str(toks)}", source=self.source, line=line)
            return GExpr(
                "measure_split",
                {"lit": sep_lit, "pre_id": rule_refs[0], "post_ids": rule_refs[1:], "max": max_total},
            )

        # 4. `<rule-ref> with <measure-ref> <N>`
        m_meas = re.search(r"\bwith\s+.*?\s+(\d+)$", full_plain)
        if m_meas:
            meas_rule_refs = [self._resolve_rule_ref(t, line) for t in toks if t.kind == "ref"]
            meas_refs_clean = [r for r in meas_rule_refs if r is not None]
            if len(meas_refs_clean) == 1 and meas_refs_clean[0].local_params:
                return GExpr("ref", {"target_id": meas_refs_clean[0].sym.id, "local_arg": m_meas.group(1)})

        # 5. `<base> that does not start with: <gexpr>`
        if "that does not start with:" in full_plain:
            base_toks = self._toks_before_phrase(toks, r"\bthat\s+does\s+not\s+start\s+with:")
            idx = next(i for i, t in enumerate(toks) if t.kind == "text" and "that does not start with:" in t.val.lower())
            raw_after = re.split(r"that\s+does\s+not\s+start\s+with:", toks[idx].val, maxsplit=1, flags=re.I)[1].strip()
            pref_toks = ([Tok("text", raw_after)] if raw_after else []) + toks[idx + 1 :]
            return GExpr(
                "filter_not_prefix_g",
                {
                    "base": self._parse_inline(entry, base_toks, line),
                    "prefix": self._parse_inline(entry, pref_toks, line),
                },
            )

        # 6. Chainable `, optionally followed by` / `and optionally followed by`
        if "optionally followed by" in txt_all:
            segs: list[tuple[bool, list[Tok]]] = []
            cur: list[Tok] = []
            opt_flag = False
            for t in toks:
                if t.kind == "text" and re.search(r"(?:,\s*(?:and\s+)?|\band\s+)?optionally\s+followed\s+by\b", t.val, flags=re.I):
                    parts = re.split(r"(?:,\s*(?:and\s+)?|\band\s+)?optionally\s+followed\s+by\b", t.val, flags=re.I)
                    for si, p in enumerate(parts):
                        if si > 0:
                            segs.append((opt_flag, cur))
                            cur = []
                            opt_flag = True
                        if p.strip().strip(","):
                            cur.append(Tok("text", p.strip().strip(",")))
                else:
                    cur.append(t)
            segs.append((opt_flag, cur))
            items: list[GExpr] = []
            for is_opt, sg in segs:
                sg = [x for x in sg if x.kind != "text" or x.val.strip()]
                if not sg:
                    continue
                ge = self._parse_inline(entry, sg, line)
                items.append(GExpr("opt", {"body": ge}) if is_opt else ge)
            return items[0] if len(items) == 1 else GExpr("seq", {"items": items})

        # 7. `followed by` sequence
        if "followed by" in txt_all:
            segs2: list[list[Tok]] = []
            cur2: list[Tok] = []
            for t in toks:
                if t.kind == "text" and re.search(r"(?:,\s*)?\bfollowed\s+by\b", t.val, flags=re.I):
                    parts = re.split(r"(?:,\s*)?\bfollowed\s+by\b", t.val, flags=re.I)
                    for si, p in enumerate(parts):
                        if si > 0 and cur2:
                            segs2.append(cur2)
                            cur2 = []
                        if p.strip().strip(","):
                            cur2.append(Tok("text", p.strip().strip(",")))
                else:
                    cur2.append(t)
            if cur2:
                segs2.append(cur2)
            if len(segs2) > 1:
                return GExpr("seq", {"items": [self._parse_inline(entry, s, line) for s in segs2]})

        # 8. `<lhs> one of: <alt1>, <alt2>, or <alt3>`
        if "one of:" in txt_all:
            for i, t in enumerate(toks):
                if t.kind == "text" and "one of:" in t.val.lower():
                    pos = t.val.lower().index("one of:")
                    pre = t.val[:pos].strip().rstrip(", ").strip()
                    post = t.val[pos + len("one of:") :].strip()
                    lhs = toks[:i] + ([Tok("text", pre)] if pre else [])
                    rhs = ([Tok("text", post)] if post else []) + toks[i + 1 :]
                    if lhs and lhs[-1].kind == "text":
                        lhs[-1] = Tok("text", re.sub(r"(?:,\s*)?\band\s*$", "", lhs[-1].val, flags=re.I).strip())
                        if not lhs[-1].val:
                            lhs.pop()
                    alt_branches = [self._parse_inline(entry, b, line) for b in self._split_or_list(rhs)]
                    return GExpr("seq", {"items": [self._parse_inline(entry, lhs, line), GExpr("alt", {"branches": alt_branches})]})

        return self._parse_atom_or_filter(entry, toks, line)

    @staticmethod
    def _split_or_list(toks: list[Tok]) -> list[list[Tok]]:
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        for t in toks:
            if t.kind == "text":
                for si, sg in enumerate(re.split(r"(?:,\s*(?:or(?:\s+|$))?|(?:\s+|^)\bor\b(?:\s+|$))", t.val, flags=re.I)):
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

    def _parse_atom_or_filter(self, entry: GrammarRuleEntry, toks: list[Tok], line: int) -> GExpr:
        txt_all = " ".join(t.val.lower() for t in toks if t.kind == "text")
        full_plain = " ".join(t.val.lower() for t in toks if t.kind in ("text", "ref")).strip()

        # 1. `<rule> that is [not] a[n] <case-match-ref> match for [a <pred-ref>] [that is not / and not [a ... match for] "<code>"]`
        # Checked BEFORE `string that is a <pred-ref>` so `<rule> string that is a[n] <match-ref> match for ...` routes here.
        if "match for" in full_plain:
            rule_ent = next((self._resolve_rule_ref(t, line) for t in toks if t.kind == "ref" and self._resolve_rule_ref(t, line) is not None), None)
            if rule_ent is not None:
                pred_syms: list[Symbol] = []
                fold_fn: str | None = None
                for t in toks:
                    if t.kind != "ref":
                        continue
                    rsym = self.reg.resolve_tok(t, line, required=False)
                    if rsym is None or rsym.id == rule_ent.sym.id:
                        continue
                    # Case-insensitive binary predicate (2 String params -> Bool) vs unary lookup/predicate (1 String param -> Bool)
                    exp_ps = [p for p in rsym.params if not (p.implicit or p.instance)]
                    if rsym.kind in ("predicate", "algorithm") and len(exp_ps) == 2 and rsym.return_type == "Bool":
                        fold_fn = self.reg.ref_for_lean(rsym)
                    elif rsym.kind in ("predicate", "lookup-table", "set") and len(exp_ps) <= 1:
                        pred_syms.append(rsym)
                codes = [t.val for t in toks if t.kind == "code"]
                col_cps = [int(t.meta["int"]) for t in toks if t.kind == "cp"]
                # Determine negated match vs positive match with excluded literal
                before_match, after_match = full_plain.split("match for", 1)
                is_neg_outer = bool(re.search(r"\bthat\s+is\s+not\b", before_match))
                is_excl_code = bool(
                    re.search(r"\b(?:that\s+is\s+not|and\s+not(?:\s+(?:an?\s+.*?)?match\s+for)?)\b", after_match)
                )
                filt_g = GExpr(
                    "rule_match_filter",
                    {
                        "target_id": rule_ent.sym.id,
                        "pred_syms": pred_syms,
                        "fold_fn": fold_fn,
                        "codes": codes,
                        "neg_outer": is_neg_outer,
                        "excl_code": is_excl_code,
                    },
                )
                if col_cps:
                    return GExpr("seq", {"items": [filt_g, GExpr("lit", {"str": chr(col_cps[0])})]})
                return filt_g

        # 2. `a string that is a <pred-ref>`
        if "string that is a" in full_plain:
            for t in toks:
                if t.kind == "ref":
                    rsym = self.reg.resolve_tok(t, line, required=False)
                    if rsym is not None and rsym.kind in ("predicate", "algorithm"):
                        return GExpr("pred_sym", {"sym": rsym})

        # 3. `<base> that does not start with <word-count> U+XXXX`
        m_two = re.search(r"\bthat\s+does\s+not\s+start\s+with\s+(one|two|three|four|\d+)\b", full_plain)
        if m_two:
            cnt = _WORD_COUNTS.get(m_two.group(1), int(m_two.group(1)) if m_two.group(1).isdigit() else 1)
            cp = int([t.meta["int"] for t in toks if t.kind == "cp"][-1])
            base_toks = self._toks_before_phrase(toks, r"\bthat\s+does\s+not\s+start\s+with\b")
            return GExpr("filter_not_prefix", {"base": self._parse_inline(entry, base_toks, line), "prefix_lit": chr(cp) * cnt})

        # 4. `<base>, [and not start with | that does not start with | not starting with] <cp | code | const-ref>`
        m_not_start = re.search(
            r",?\s*\b(?:and\s+not\s+start\s+with|that\s+does\s+not\s+start\s+with|not\s+starting\s+with)\b",
            txt_all,
            flags=re.I,
        )
        if m_not_start:
            base_toks = self._toks_before_phrase(
                toks,
                r",?\s*\b(?:and\s+not\s+start\s+with|that\s+does\s+not\s+start\s+with|not\s+starting\s+with)\b",
            )
            after_toks = toks[len(base_toks) :]
            cps_after = [int(t.meta["int"]) for t in after_toks if t.kind == "cp"]
            codes_after = [t.val for t in after_toks if t.kind == "code"]
            refs_after = [t for t in after_toks if t.kind == "ref"]
            if cps_after:
                return GExpr("filter_not_prefix", {"base": self._parse_inline(entry, base_toks, line), "prefix_lit": chr(cps_after[-1])})
            if codes_after:
                return GExpr("filter_not_prefix", {"base": self._parse_inline(entry, base_toks, line), "prefix_lit": codes_after[-1]})
            if refs_after:
                rsym = self.reg.resolve_tok(refs_after[-1], line, required=True)
                assert rsym is not None
                if rsym.kind == "const":
                    return GExpr("filter_not_prefix", {"base": self._parse_inline(entry, base_toks, line), "prefix_expr": self.reg.ref_for_lean(rsym)})
                return GExpr("filter_not_prefix_g", {"base": self._parse_inline(entry, base_toks, line), "prefix": self._parse_inline(entry, after_toks, line)})

        # 5. `<base>, the first of which (if any) is not U+XXXX`
        if "the first of which" in txt_all and "is not" in txt_all:
            base_toks = self._toks_before_phrase(toks, r",\s*the\s+first\s+of\s+which\b")
            cp = int([t.meta["int"] for t in toks[len(base_toks) :] if t.kind == "cp"][-1])
            return GExpr("filter_first_not", {"base": self._parse_inline(entry, base_toks, line), "cp": cp})

        # 6. `<base>, that together are not <pred1> or <pred2>`
        if "that together are not" in txt_all:
            base_toks = self._toks_before_phrase(toks, r",?\s*\bthat\s+together\s+are\s+not\b")
            neg_syms: list[Symbol] = []
            for t in toks[len(base_toks) :]:
                if t.kind == "ref":
                    rsym = self.reg.resolve_tok(t, line, required=True)
                    assert rsym is not None
                    neg_syms.append(rsym)
            return GExpr("filter_not_preds", {"base": self._parse_inline(entry, base_toks, line), "preds": neg_syms})

        # 7. Numeric range (`[count] shortest possible string(s) ... range lo to hi`)
        if "shortest possible string" in txt_all and "range" in txt_all:
            m_rng = re.search(r"range\s+(0x[0-9a-f]+|\d+)\s+to\s+(0x[0-9a-f]+|\d+)", txt_all, flags=re.I)
            if not m_rng:
                raise CompileError(f"Expected numeric range in {txt_all!r}", source=self.source, line=line)
            lo = int(m_rng.group(1), 0)
            hi = int(m_rng.group(2), 0)
            radix = 16 if "hex" in txt_all else (8 if "octal" in txt_all else 10)
            num_g = GExpr("shortest_num", {"radix": radix, "lo": lo, "hi": hi})
            if "separated from each other by" in txt_all:
                sep = int([t.meta["int"] for t in toks if t.kind == "cp"][-1])
                count: int | None = None
                for w, n in _WORD_COUNTS.items():
                    if re.search(rf"\b{w}\b", txt_all):
                        count = n
                        break
                min_n = count if count is not None else (1 if "one or more" in txt_all else 0)
                return GExpr("repeat", {"elem": num_g, "min": min_n, "max": count, "sep": chr(sep)})
            return num_g

        # 8. `one or more <digit-ref> representing a [decimal|hex] number that is a <UIntN-type-ref>`
        if "representing" in txt_all and "number" in txt_all:
            radix = 16 if "hex" in txt_all else 10
            m_rng = re.search(r"range\s+(0x[0-9a-f]+|\d+)\s+to\s+(0x[0-9a-f]+|\d+)", txt_all, flags=re.I)
            if m_rng:
                return GExpr("num_range", {"radix": radix, "lo": int(m_rng.group(1), 0), "hi": int(m_rng.group(2), 0)})
            for t in toks:
                if t.kind == "ref":
                    rsym = self.reg.resolve_tok(t, line, required=False)
                    if rsym is not None and uint_bound(rsym.lean_name) is not None:
                        ub = uint_bound(rsym.lean_name)
                        assert ub is not None
                        lo, hi = 0, ub - 1
                        return GExpr("num_range", {"radix": radix, "lo": lo, "hi": hi})

        # 8b. `a [decimal|hex|octal] integer/number between lo and hi[, inclusive]`
        m_between = re.search(
            r"\b(?:decimal|hex|hexadecimal|octal)\s+(?:integer|number)\s+between\s+(0x[0-9a-f]+|\d+)\s+and\s+(0x[0-9a-f]+|\d+)",
            txt_all,
            flags=re.I,
        )
        if m_between:
            radix = 16 if "hex" in txt_all else (8 if "octal" in txt_all else 10)
            return GExpr("num_range", {"radix": radix, "lo": int(m_between.group(1), 0), "hi": int(m_between.group(2), 0)})

        # 9. Separated repetition of a grammar rule (`one or more <rule>, separated from each other by U+XXXX`)
        if "separated from each other by" in txt_all:
            sep = int([t.meta["int"] for t in toks if t.kind == "cp"][-1])
            rule_ent = next((self._resolve_rule_ref(t, line) for t in toks if t.kind == "ref" and self._resolve_rule_ref(t, line) is not None), None)
            if rule_ent is None:
                raise CompileError(f"Expected grammar rule ref before 'separated from each other by': {tok_str(toks)}", source=self.source, line=line)
            min_n = 1 if "one or more" in txt_all else 0
            return GExpr("repeat", {"elem": GExpr("ref", {"target_id": rule_ent.sym.id}), "min": min_n, "max": None, "sep": chr(sep)})

        # 10. Composite `unit` sequence (`zero or more` / `one or more` `<unit-seq-ref> [excluding ...]`)
        for idx, t in enumerate(toks):
            if t.kind == "ref":
                rsym = self.reg.resolve_tok(t, line, required=False)
                if rsym is not None and rsym.kind == "unit" and rsym.unit_meta and rsym.unit_meta.get("form") == "sequence":
                    min_n = 1 if full_plain.startswith("one or more") else 0
                    excl_fn = self._parse_unit_exclusions(toks[idx + 1 :], line)
                    return GExpr("unit_seq", {"sym": rsym, "min": min_n, "excluded": excl_fn})

        # 11. Character-class repetition (`zero or more [of] <set/cp list>`, `one or more [of] <set/cp list>`, `one <set-ref>`)
        if re.match(r"^(?:zero|one)\s+or\s+more\b", full_plain):
            preds = self._parse_char_class_toks(toks, line)
            if preds:
                min_n = 1 if full_plain.startswith("one or more") else 0
                return GExpr("char_rep", {"preds": preds, "min": min_n, "max": None})
        if full_plain.startswith("one ") and any(t.kind == "ref" for t in toks):
            r0 = next(t for t in toks if t.kind == "ref")
            rsym = self.reg.resolve_tok(r0, line, required=False)
            if rsym is not None and rsym.kind == "set":
                return GExpr("char_rep", {"preds": [f"{self.reg.ref_for_lean(rsym)} c"], "min": 1, "max": 1})

        # 12. Sequential `A and B` (e.g. `U+003A (:) and a <rule>`)
        and_pos = next((i for i, t in enumerate(toks) if t.kind == "text" and re.search(r"\band\b", t.val, flags=re.I)), None)
        if and_pos is not None and txt_all != "the empty string":
            t_and = toks[and_pos]
            m = re.search(r",?\s*\band\b\s*", t_and.val, flags=re.I)
            assert m is not None
            lhs = toks[:and_pos] + ([Tok("text", t_and.val[: m.start()].strip())] if t_and.val[: m.start()].strip() else [])
            rhs = ([Tok("text", t_and.val[m.end() :].strip())] if t_and.val[m.end() :].strip() else []) + toks[and_pos + 1 :]
            if any(x.kind != "text" for x in lhs) and any(x.kind != "text" for x in rhs):
                return GExpr("seq", {"items": [self._parse_atom_or_filter(entry, lhs, line), self._parse_inline(entry, rhs, line)]})

        # 13. Atomic literals, rule references, predicate references
        non_text = [t for t in toks if t.kind != "text"]
        if txt_all == "the empty string" and not non_text:
            return GExpr("lit", {"str": ""})
        if len(non_text) == 1:
            nt = non_text[0]
            if nt.kind == "cp":
                return GExpr("lit", {"str": chr(int(nt.meta["int"]))})
            if nt.kind == "code":
                return GExpr("lit", {"str": nt.val})
            if nt.kind == "ref":
                re_ent = self._resolve_rule_ref(nt, line)
                if re_ent is not None:
                    return GExpr("ref", {"target_id": re_ent.sym.id})
                rsym = self.reg.resolve_tok(nt, line, required=True)
                assert rsym is not None
                if rsym.kind in ("predicate", "algorithm"):
                    return GExpr("pred_sym", {"sym": rsym})
                if rsym.kind == "set":
                    return GExpr("char_rep", {"preds": [f"{self.reg.ref_for_lean(rsym)} c"], "min": 1, "max": 1})

        raise CompileError(f"Unrecognized grammar phrase: {tok_str(toks)}", source=self.source, line=line)

    def _parse_unit_exclusions(self, tail: list[Tok], line: int) -> str:
        cps = [int(t.meta["int"]) for t in tail if t.kind == "cp"]
        pred_parts: list[str] = []
        for t in tail:
            if t.kind == "ref":
                rsym = self.reg.resolve_tok(t, line, required=True)
                assert rsym is not None
                if rsym.kind in ("set", "predicate"):
                    pred_parts.append(f"{self.reg.ref_for_lean(rsym)} char")
        for c in cps:
            pred_parts.append(f"char == {lean_char(c)}")
        if not pred_parts:
            return "(fun _ => false)"
        if len(pred_parts) == 1 and pred_parts[0].endswith(" char") and "==" not in pred_parts[0]:
            return pred_parts[0][:-5]
        return f"(fun char => {' || '.join(pred_parts)})"

    def _parse_char_class_toks(self, toks: list[Tok], line: int) -> list[str]:
        preds: list[str] = []
        for t in toks:
            if t.kind == "ref":
                rsym = self.reg.resolve_tok(t, line, required=True)
                assert rsym is not None
                if rsym.kind in ("set", "predicate"):
                    preds.append(f"{self.reg.ref_for_lean(rsym)} c")
                elif rsym.kind != "type":
                    raise CompileError(f"Non-predicate ref [{t.val}] in character class", source=self.source, line=line)
            elif t.kind == "cp":
                preds.append(f"c == {lean_char(int(t.meta['int']))}")
        if not preds:
            raise CompileError(f"Empty character class in grammar: {tok_str(toks)}", source=self.source, line=line)
        return preds

    def emit_blocks(self) -> list[list[str]]:
        if not self.order_added:
            return []
        self._parse_all()

        # Topological sort: leaf rules before callers
        emitted: set[str] = set()
        ordered: list[str] = []

        def visit(sid: str) -> None:
            if sid in emitted or sid not in self.entries:
                return
            emitted.add(sid)
            ast = self.entries[sid].ast
            assert ast is not None
            for dep in self._collect_rule_deps(ast):
                visit(dep)
            ordered.append(sid)

        for sid in self.order_added:
            visit(sid)

        blocks: list[list[str]] = []
        for sid in ordered:
            e = self.entries[sid]
            assert e.ast is not None
            used_prefix = {p.name for p in e.ctx_params} | {p.name for p in e.local_params}
            input_var = "str" if "input" in used_prefix else "input"
            all_params = list(e.ctx_params) + list(e.local_params) + [ParamSpec(name=input_var, type="String")]
            e.sym.context_params = list(e.ctx_params)
            e.sym.params = all_params
            e.sym.return_type = "Prop"
            e.sym.type = " → ".join(p.type for p in all_params if p.type) + " → Prop"

            binders = " ".join(p.to_lean_binder() for p in all_params)
            local_var = e.local_params[0].name if e.local_params else None
            init_used = frozenset(p.name for p in all_params)
            prop_str = self._compile_gexpr(e.ast, input_var, e, local_var=local_var, used=init_used)
            blocks.append(
                [
                    f"/-- Compiled from `{self.source}`:L{e.line} (`#{e.sym.id}`). -/",
                    f"def {e.sym.local_name} {binders} : Prop :=",
                    f"  {prop_str}",
                ]
            )
        return blocks

    def emit_all(self) -> list[str]:
        lines: list[str] = []
        for blk in self.emit_blocks():
            lines.extend(blk)
            lines.append("")
        return lines

    def _call_rule(self, target_id: str, s_arg: str, local_arg: str | None = None) -> str:
        t_ent = self.entries[target_id]
        args = [p.name for p in t_ent.ctx_params]
        if local_arg is not None:
            args.append(local_arg)
        args.append(s_arg)
        return f"{t_ent.sym.local_name} " + " ".join(args)

    def _compile_gexpr(
        self,
        g: GExpr,
        s_var: str,
        cur: GrammarRuleEntry,
        *,
        local_var: str | None = None,
        used: frozenset[str] = frozenset(),
    ) -> str:
        k = g.kind
        if k == "lit":
            return f"{s_var} = {lean_str(g.data['str'])}"
        if k == "pred_sym":
            psym: Symbol = g.data["sym"]
            args = [p.name for p in psym.context_params]
            # Also pass matching context params from `cur` if `psym`'s params match by name
            cur_ctx_names = {p.name for p in cur.ctx_params}
            for p in psym.params[:-1]:
                if not p.implicit and not p.instance and not is_proof_param(p) and p.name in cur_ctx_names and p.name not in args:
                    args.append(p.name)
            return f"{self._call_bool_pred(psym, s_var, args)} = true"
        if k == "ref":
            tid = g.data["target_id"]
            larg = g.data.get("local_arg")
            if larg is None and local_var is not None and tid in self.entries and not self.entries[tid].local_params:
                w = self.measure_weights.get(cur.sym.id)
                if w is not None:
                    return f"{local_var} = {w} ∧ {self._call_rule(tid, s_var)}"
            return self._call_rule(tid, s_var, larg)
        if k == "shortest_num":
            return f"Bikeshed2Lean.isShortestRadixInRange {g.data['radix']} {g.data['lo']} {g.data['hi']} {s_var} = true"
        if k == "num_range":
            return f"Bikeshed2Lean.isRadixInRange {g.data['radix']} {g.data['lo']} {g.data['hi']} {s_var} = true"
        if k == "unit_seq":
            usym: Symbol = g.data["sym"]
            fn = self.reg.ref_for_lean(usym)
            cond = f"{fn} {g.data['excluded']} {s_var}.toList = true"
            if g.data["min"] >= 1:
                return f"{cond} ∧ {s_var} ≠ \"\""
            return cond
        if k == "char_rep":
            pred_body = " || ".join(g.data["preds"])
            v = self._alloc_var("char", used)
            pred_renamed = re.sub(r"\bc\b", v, pred_body)
            if g.data["min"] == 1 and g.data["max"] == 1:
                return f"∃ {v} : Char, {s_var} = String.singleton {v} ∧ ({pred_renamed}) = true"
            base = f"∀ {v} ∈ {s_var}.toList, ({pred_renamed}) = true"
            if g.data["min"] >= 1:
                return f"{s_var} ≠ \"\" ∧ ({base})"
            return base
        if k == "rule_match_filter":
            tid = g.data["target_id"]
            base_call = self._call_rule(tid, s_var)
            fold_fn: str | None = g.data["fold_fn"]
            pred_syms: list[Symbol] = g.data["pred_syms"]
            codes: list[str] = g.data["codes"]
            neg_outer: bool = g.data["neg_outer"]
            excl_code: bool = g.data["excl_code"]
            # Prefer a registered lowercase normalizer if fold_fn is a binary case-insensitive matcher;
            # otherwise test directly against the binary predicate for literals and lowered value for predicates.
            conds = [base_call]
            for ps in pred_syms:
                val_arg = s_var
                # Look for a unary String -> String case-folding function in the same spec as fold_fn if available
                if fold_fn:
                    lower_sym = self._find_case_lower_fn(fold_fn)
                    if lower_sym is not None:
                        val_arg = f"({self.reg.ref_for_lean(lower_sym)} {s_var})"
                want = "false" if neg_outer else "true"
                conds.append(f"{self._call_bool_pred(ps, val_arg)} = {want}")
            for lit in codes:
                if fold_fn:
                    want = "false" if (excl_code or (neg_outer and not pred_syms)) else "true"
                    conds.append(f"{fold_fn} {s_var} {lean_str(lit)} = {want}")
                else:
                    op = "≠" if (excl_code or (neg_outer and not pred_syms)) else "="
                    conds.append(f"{s_var} {op} {lean_str(lit)}")
            return " ∧ ".join(conds)
        if k == "alt":
            parts = [f"({self._compile_gexpr(b, s_var, cur, local_var=local_var, used=used)})" for b in g.data["branches"]]
            return " ∨ ".join(parts)
        if k == "opt":
            return f"{s_var} = \"\" ∨ ({self._compile_gexpr(g.data['body'], s_var, cur, used=used)})"
        if k == "repeat":
            elem = g.data["elem"]
            sep = g.data["sep"]
            min_n = g.data["min"]
            max_n = g.data["max"]
            xs = self._alloc_var("segments", used)
            used_after_xs = used | {xs}
            p = self._alloc_var("segment", used_after_xs)
            used_inner = used_after_xs | {p}
            clauses: list[str] = []
            if min_n == max_n and min_n is not None:
                clauses.append(f"{xs}.length = {min_n}")
            elif local_var is not None:
                clauses.append(f"{xs}.length = {local_var}")
            elif min_n >= 1:
                clauses.append(f"{xs}.length ≥ {min_n}")
            elem_p = self._compile_gexpr(elem, p, cur, used=used_inner)
            clauses.append(f"(∀ {p} ∈ {xs}, {elem_p})")
            clauses.append(f"{s_var} = String.ofList (List.intercalate [{lean_char(ord(sep))}] ({xs}.map String.toList))")
            if local_var is not None and min_n >= 1:
                return f"{local_var} ≥ {min_n} ∧ ∃ {xs} : List String, " + " ∧ ".join(clauses)
            return f"∃ {xs} : List String, " + " ∧ ".join(clauses)
        if k == "seq":
            items: list[GExpr] = []
            for it in g.data["items"]:
                if it.kind == "seq":
                    items.extend(it.data["items"])
                else:
                    items.append(it)
            weight = self.measure_weights.get(cur.sym.id) if local_var is not None else None
            has_local_ref = any(
                it.kind == "ref" and it.data["target_id"] in self.entries and bool(self.entries[it.data["target_id"]].local_params)
                for it in items
            )
            use_weighted_sub = weight is not None and has_local_ref
            non_lit_count = sum(1 for it in items if it.kind != "lit")
            vars_: list[str] = []
            item_vars: list[tuple[GExpr, str | None]] = []
            cur_used = set(used)
            sib_idx = 0
            for it in items:
                if it.kind == "lit":
                    item_vars.append((it, None))
                    continue
                sib_idx += 1
                vi = self._alloc_var("part", frozenset(cur_used), sibling_total=non_lit_count, sibling_idx=sib_idx)
                cur_used.add(vi)
                vars_.append(vi)
                item_vars.append((it, vi))
            inner_used = frozenset(cur_used)
            seq_conds: list[str] = []
            lit_strs: list[str] = []
            rem_arg = f"({local_var} - {weight})" if use_weighted_sub else None
            for it, vi in item_vars:
                if vi is None:
                    lit_strs.append(lean_str(it.data["str"]))
                    continue
                lit_strs.append(vi)
                if use_weighted_sub and it.kind == "ref" and self.entries[it.data["target_id"]].local_params:
                    seq_conds.append(self._call_rule(it.data["target_id"], vi, rem_arg))
                else:
                    seq_conds.append(f"({self._compile_gexpr(it, vi, cur, used=inner_used)})")
            if not vars_:
                return f"{s_var} = " + " ++ ".join(lit_strs)
            q_vars = [f"({v} : String)" for v in vars_]
            prefix_w = f"{local_var} ≥ {weight + 1} ∧ " if use_weighted_sub and weight is not None else ""
            return prefix_w + "∃ " + " ".join(q_vars) + ", " + " ∧ ".join(seq_conds + [f"{s_var} = " + " ++ ".join(lit_strs)])
        if k == "filter_not_prefix":
            base_p = self._compile_gexpr(g.data["base"], s_var, cur, used=used)
            pref = g.data["prefix_expr"] if "prefix_expr" in g.data else lean_str(g.data["prefix_lit"])
            return f"({base_p}) ∧ {s_var}.startsWith {pref} = false"
        if k == "filter_not_prefix_g":
            base_p = self._compile_gexpr(g.data["base"], s_var, cur, used=used)
            pre = self._alloc_var("leading", used)
            post = self._alloc_var("rest", used | {pre})
            pref_p = self._compile_gexpr(g.data["prefix"], pre, cur, used=used | {pre, post})
            return f"({base_p}) ∧ ¬(∃ ({pre} : String) ({post} : String), ({pref_p}) ∧ {s_var} = {pre} ++ {post})"
        if k == "filter_first_not":
            base_p = self._compile_gexpr(g.data["base"], s_var, cur, used=used)
            return f"({base_p}) ∧ {s_var}.toList.head? ≠ some {lean_char(g.data['cp'])}"
        if k == "filter_not_preds":
            base_p = self._compile_gexpr(g.data["base"], s_var, cur, used=used)
            negs = [f"{self._call_bool_pred(ps, s_var)} = false" for ps in g.data["preds"]]
            return f"({base_p}) ∧ " + " ∧ ".join(negs)
        if k == "guard_nonnull":
            p = g.data["param"]
            inner = self._compile_gexpr(g.data["body"], s_var, cur, local_var=local_var, used=used)
            return f"{p}.isSome = true ∧ ({inner})"
        if k == "guard_ctx_cond":
            p = g.data["param"]
            cond = g.data["cond"]
            inner = self._compile_gexpr(g.data["body"], s_var, cur, local_var=local_var, used=used | {"ctxVal"})
            return f"(∃ ctxVal, {p} = some ctxVal ∧ ({cond}) ∧ ({inner}))"
        if k == "measure_split":
            pre_v = self._alloc_var("before", used)
            post_v = self._alloc_var("after", used | {pre_v})
            n1 = self._alloc_var("count", used | {pre_v, post_v}, sibling_total=2, sibling_idx=1)
            n2 = self._alloc_var("count", used | {pre_v, post_v, n1}, sibling_total=2, sibling_idx=2)
            pre_call = self._call_rule(g.data["pre_id"], pre_v, n1)
            post_calls = [f"({self._call_rule(pid, post_v, n2)})" for pid in g.data["post_ids"]]
            post_disj = " ∨ ".join(post_calls)
            return (
                f"∃ ({pre_v} : String) ({post_v} : String) ({n1} : Nat) ({n2} : Nat), "
                f"{n1} + {n2} ≤ {g.data['max']} ∧ "
                f"(({pre_v} = \"\" ∧ {n1} = 0) ∨ {pre_call}) ∧ "
                f"(({post_v} = \"\" ∧ {n2} = 0) ∨ {post_disj}) ∧ "
                f"{s_var} = {pre_v} ++ {lean_str(g.data['lit'])} ++ {post_v}"
            )
        if k == "switch":
            default_g = g.data.get("default")
            acc = self._compile_gexpr(default_g, s_var, cur, local_var=local_var, used=used) if default_g is not None else "False"
            for cond_e, body_g in reversed(g.data["cases"]):
                body_p = self._compile_gexpr(body_g, s_var, cur, local_var=local_var, used=used)
                acc = f"(if {cond_e} then ({body_p}) else ({acc}))"
            return acc
        raise CompileError(f"Unsupported GExpr kind {k!r}", source=self.source, line=cur.line)

    def _find_case_lower_fn(self, fold_fn_name: str) -> Symbol | None:
        """If a unary String → String (or polymorphic `StringLike S C` `S → S`) lowercase function exists in the same spec as `fold_fn_name`, return it."""
        fold_sym = self.reg.find_by_type_name(fold_fn_name)
        if fold_sym is None:
            return None
        for sym in self.reg.by_lean_name.values():
            if sym.spec == fold_sym.spec and sym.kind == "algorithm" and sym.elem_fn is not None:
                exp = explicit_params(sym.params)
                sl_map, _ = extract_text_typeclasses(sym.params)
                if (
                    len(exp) == 1
                    and exp[0].type == sym.return_type
                    and (exp[0].type == "String" or exp[0].type in sl_map)
                    and "lower" in sym.local_name.lower()
                ):
                    return sym
        return None
