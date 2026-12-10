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
    clean_whitespace,
    direct_children,
    el_attr,
    el_line,
    el_text,
    is_ignored,
    lean_char,
    lean_str,
    sanitize_ident,
    tokens_to_str,
    tokenize_inline,
)
from .codegen import _resolve_symbol_as_lean_type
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
    symbol: Symbol
    p_el: Element
    dfn_el: Element
    tail: list[Element]
    line: int
    local_params: list[ParamSpec]
    direct_context_params: list[ParamSpec]
    explicit_context_params: bool = False
    ast: GExpr | None = None
    context_params: list[ParamSpec] = field(default_factory=list)


class GrammarCompiler:
    """Compiles opted-in `lean-kind=grammar` rules into topologically ordered Lean `Prop`s."""

    def __init__(
        self,
        registry: SymbolRegistry,
        ignored_classes: frozenset[str],
        source: str,
    ) -> None:
        self.registry = registry
        self.ignored = ignored_classes
        self.source = source
        self.entries: dict[str, GrammarRuleEntry] = {}  # sym.id -> GrammarRuleEntry
        self.order_added: list[str] = []
        self.measure_dfn_ids: set[str] = set()
        # Maps rule sym.id -> additive weight `plus K` parsed from measure definitions
        self.measure_weights: dict[str, int] = {}
        self.context_origin_lines: dict[str, int] = {}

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
        symbol: Symbol,
        p_el: Element,
        dfn_el: Element,
        tail: list[Element],
        *,
        scope_ctx_params: str | None = None,
    ) -> None:
        line = el_line(dfn_el) or el_line(p_el)
        context_raw = (
            el_attr(dfn_el, "data-lean-context-params")
            or el_attr(p_el, "data-lean-context-params")
            or scope_ctx_params
            or ""
        )
        direct_context = parse_lean_params(context_raw) if context_raw else []
        for context_param in direct_context:
            prev_origin_line = self.context_origin_lines.get(context_param.name)
            if prev_origin_line is None or line < prev_origin_line:
                self.context_origin_lines[context_param.name] = line
        self.entries[symbol.id] = GrammarRuleEntry(
            symbol=symbol,
            p_el=p_el,
            dfn_el=dfn_el,
            tail=tail,
            line=line,
            local_params=[],
            direct_context_params=direct_context,
            explicit_context_params=bool(direct_context),
        )
        self.order_added.append(symbol.id)

    @staticmethod
    def _split_sentences(tokens: list[Tok]) -> list[list[Tok]]:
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

    @staticmethod
    def _split_measure_sentence(sentence: list[Tok]) -> tuple[list[Tok], list[Tok]] | None:
        """Split a sentence around `is the number of`, returning `(before, after)` if present."""
        pat = re.compile(r"\bis\s+the\s+number\s+of\b", re.I)
        before: list[Tok] = []
        after: list[Tok] = []
        found = False
        for token in sentence:
            if not found and token.kind == "text":
                match = pat.search(token.val)
                if match:
                    pre = token.val[: match.start()].strip()
                    post = token.val[match.end() :].strip()
                    if pre:
                        before.append(Tok("text", pre))
                    if post:
                        after.append(Tok("text", post))
                    found = True
                    continue
            if found:
                after.append(token)
            else:
                before.append(token)
        return (before, after) if found else None

    def is_measure_paragraph(self, p_el: Element, dfn_el: Element) -> bool:
        """Return True if `<p>` defines a grammar piece-count measure (`The <dfn>...</dfn> of a <rule> is the number of ...`)."""
        fragment = (dfn_el.get("id") or "").strip()
        tokens = tokenize_inline(p_el, self.ignored)
        sentences = self._split_sentences(tokens)
        if not sentences:
            return False
        first = sentences[0]
        dfn_idx = next(
            (i for i, token in enumerate(first) if token.kind == "dfn" and (not fragment or token.meta.get("id") == fragment)),
            -1,
        )
        if dfn_idx < 0:
            return False
        pre_text = " ".join(token.val.lower() for token in first[:dfn_idx] if token.kind == "text").strip()
        if pre_text != "the":
            return False
        split = self._split_measure_sentence(first[dfn_idx + 1 :])
        if split is None:
            return False
        before_num, after_num = split
        before_text = " ".join(token.val.lower() for token in before_num if token.kind == "text").strip()
        if not re.match(r"^of\s+(?:a|an|the)\b", before_text):
            return False
        line = el_line(p_el)
        has_subj_rule = any(
            token.kind == "ref"
            and (resolved_symbol := self.registry.resolve_token(token, line, required=False)) is not None
            and resolved_symbol.id in self.entries
            and resolved_symbol.id != fragment
            for token in before_num
        )
        has_counted_ref = any(token.kind == "ref" for token in after_num)
        return has_subj_rule and has_counted_ref

    def register_measure_paragraph(self, p_el: Element, dfn_el: Element) -> None:
        """Register a grammar measure paragraph, synthesizing `(<measureParam> : Nat)` on subject rules and `plus K` weights."""
        fragment = (dfn_el.get("id") or "").strip()
        if fragment:
            self.measure_dfn_ids.add(fragment)
            if fragment in self.entries:
                del self.entries[fragment]
                self.order_added = [section_id for section_id in self.order_added if section_id != fragment]
        raw_measure = clean_whitespace(el_text(dfn_el, self.ignored))
        derived_measure = bs_lean.deriveLeanName(raw_measure, "const") if raw_measure else ""
        measure_param = sanitize_ident(derived_measure) if derived_measure and derived_measure != "unnamed" else "measure"
        tokens = tokenize_inline(p_el, self.ignored)
        line = el_line(p_el)
        for sentence in self._split_sentences(tokens):
            split = self._split_measure_sentence(sentence)
            if split is None:
                continue
            before_num, after_num = split
            subj_entry: GrammarRuleEntry | None = None
            for token in before_num:
                if token.kind == "ref":
                    ref_symbol = self.registry.resolve_token(token, line, required=False)
                    if ref_symbol is not None and ref_symbol.id != fragment and ref_symbol.id in self.entries:
                        subj_entry = self.entries[ref_symbol.id]
                        break
            if subj_entry is None:
                continue
            if not subj_entry.local_params:
                subj_entry.local_params = [ParamSpec(name=measure_param, type="Nat")]
            after_text = " ".join(token.val.lower() for token in after_num if token.kind == "text")
            plus_match = re.search(r"\bplus\s+(\d+)\b", after_text)
            if plus_match:
                self.measure_weights[subj_entry.symbol.id] = int(plus_match.group(1))

    def _resolve_rule_ref(self, token: Tok, line: int) -> GrammarRuleEntry | None:
        symbol = self.registry.resolve_token(token, line, required=False)
        if symbol is not None and symbol.id in self.entries:
            return self.entries[symbol.id]
        return None

    def _infer_opt_context_param_from_tokens(self, entry: GrammarRuleEntry, tokens: list[Tok], line: int) -> ParamSpec | None:
        """Synthesize an `Option <T>` context param from a `type`/`struct` `<ref>` in `toks` when not explicitly declared."""
        for token in tokens:
            if token.kind != "ref":
                continue
            symbol = self.registry.resolve_token(token, line, required=False)
            if symbol is None or symbol.field_name is not None or symbol.kind not in ("type", "struct"):
                continue
            target_type = _resolve_symbol_as_lean_type(symbol, self.registry) or self.registry.ref_for_lean(symbol)
            if not target_type:
                continue
            target_primary = symbol.link_texts[0] if symbol.link_texts else target_type
            if symbol.manual:
                target_symbol = self.registry.find_by_type_name(symbol.manual)
                if target_symbol is not None and target_symbol.link_texts:
                    target_primary = target_symbol.link_texts[0]
            ref_text = token.val.strip()
            if ref_text.lower() != target_primary.strip().lower():
                pname = sanitize_ident(bs_lean.deriveSumCtorName(ref_text, target_primary))
            else:
                pname = sanitize_ident(ref_text)
            param = ParamSpec(name=pname, type=f"Option {target_type}")
            if not any(existing.name == param.name for existing in entry.direct_context_params):
                entry.direct_context_params.append(param)
            prev_origin_line = self.context_origin_lines.get(param.name)
            if prev_origin_line is None or entry.line < prev_origin_line:
                self.context_origin_lines[param.name] = entry.line
            return param
        return None

    def discover_implicit_context_params(self) -> None:
        """Pre-discover implicit `Option <Struct>` context params on grammar rules before whole-spec propagation."""
        for section_id in self.order_added:
            entry = self.entries[section_id]
            p_tokens = tokenize_inline(entry.p_el, self.ignored)
            p_text = " ".join(token.val.lower() for token in p_tokens if token.kind == "text")
            if "requires a non-null" in p_text:
                after_nn = ExprCompiler._tokens_after_regex(p_tokens, r"\bnon-null\b")
                if self._find_opt_context_param(entry, after_nn or p_tokens, entry.line, allow_infer=False) is None:
                    self._infer_opt_context_param_from_tokens(entry, after_nn or p_tokens, entry.line)
            for tail_el in entry.tail:
                if tail_el.tag != "ul":
                    continue
                for li in direct_children(tail_el, "li", self.ignored):
                    li_line = el_line(li) or entry.line
                    parts = direct_children(li, "p", self.ignored)
                    lead_tokens = tokenize_inline(parts[0] if parts else li, self.ignored)
                    lead_text = " ".join(token.val.lower() for token in lead_tokens if token.kind == "text")
                    dl_els = direct_children(li, "dl", self.ignored)
                    if dl_els and "switching on" in lead_text:
                        if self._find_opt_context_param(entry, lead_tokens, li_line, allow_infer=False) is None:
                            self._infer_opt_context_param_from_tokens(entry, lead_tokens, li_line)
                    elif "when a non-null" in lead_text and "is given" in lead_text:
                        after_nn = ExprCompiler._tokens_after_regex(lead_tokens, r"\bnon-null\b")
                        if self._find_opt_context_param(entry, after_nn or lead_tokens, li_line, allow_infer=False) is None:
                            self._infer_opt_context_param_from_tokens(entry, after_nn or lead_tokens, li_line)
                    elif lead_text.startswith("if "):
                        if self._find_opt_context_param(entry, lead_tokens, li_line, allow_infer=False) is None:
                            self._infer_opt_context_param_from_tokens(entry, lead_tokens, li_line)

    def _find_opt_context_param(
        self,
        entry: GrammarRuleEntry,
        tokens: list[Tok],
        line: int,
        *,
        allow_infer: bool = True,
    ) -> ParamSpec | None:
        """Find (or infer) a context param of type `Option <T>` matching a `<ref>` in `toks`."""
        ref_types: set[str] = set()
        for token in tokens:
            if token.kind == "ref":
                symbol = self.registry.resolve_token(token, line, required=False)
                if symbol is not None:
                    ref_types.add(self.registry.ref_for_lean(symbol))
                    ref_types.add(symbol.local_name)
                    ref_types.add(symbol.lean_name)
        all_context = list(entry.direct_context_params) + list(entry.context_params) + list(entry.symbol.context_params)
        for param in all_context:
            if param.type.startswith("Option "):
                inner = param.type[len("Option ") :].strip()
                if not ref_types or inner in ref_types or inner.split(".")[-1] in ref_types:
                    return param
        fallback = next((param for param in all_context if param.type.startswith("Option ")), None)
        if fallback is not None:
            return fallback
        if allow_infer:
            return self._infer_opt_context_param_from_tokens(entry, tokens, line)
        return None

    def _parse_all(self) -> None:
        for section_id in self.order_added:
            entry = self.entries[section_id]
            entry.ast = self._parse_rule_body(entry)
        self._propagate_context_params()

    def _collect_rule_deps(self, grammar_expr: GExpr) -> list[str]:
        if grammar_expr.kind in ("ref", "rule_match_filter"):
            return [grammar_expr.data["target_id"]]
        if grammar_expr.kind == "measure_split":
            out: list[str] = []
            if grammar_expr.data.get("pre_id"):
                out.append(grammar_expr.data["pre_id"])
            out.extend(grammar_expr.data.get("post_ids", []))
            return out
        if grammar_expr.kind == "switch":
            out = []
            for _, body in grammar_expr.data.get("cases", []):
                out.extend(self._collect_rule_deps(body))
            if grammar_expr.data.get("default") is not None:
                out.extend(self._collect_rule_deps(grammar_expr.data["default"]))
            return out
        out = []
        for v in grammar_expr.data.values():
            if isinstance(v, GExpr):
                out.extend(self._collect_rule_deps(v))
            elif isinstance(v, list):
                for item in v:
                    if isinstance(item, GExpr):
                        out.extend(self._collect_rule_deps(item))
        return out

    def _collect_pred_symbol_deps(self, grammar_expr: GExpr) -> list[Symbol]:
        if grammar_expr.kind == "pred_sym":
            return [grammar_expr.data["sym"]]
        if grammar_expr.kind == "rule_match_filter":
            return list(grammar_expr.data.get("pred_syms", []))
        if grammar_expr.kind == "switch":
            out: list[Symbol] = []
            for _, body in grammar_expr.data.get("cases", []):
                out.extend(self._collect_pred_symbol_deps(body))
            if grammar_expr.data.get("default") is not None:
                out.extend(self._collect_pred_symbol_deps(grammar_expr.data["default"]))
            return out
        out = []
        for v in grammar_expr.data.values():
            if isinstance(v, GExpr):
                out.extend(self._collect_pred_symbol_deps(v))
            elif isinstance(v, list):
                for item in v:
                    if isinstance(item, GExpr):
                        out.extend(self._collect_pred_symbol_deps(item))
        return out

    def _propagate_context_params(self) -> None:
        for section_id in self.order_added:
            entry = self.entries[section_id]
            entry.context_params = list(entry.direct_context_params)
            seen = {param.name for param in entry.context_params}
            for param in entry.symbol.context_params:
                if param.name not in seen:
                    entry.context_params.append(param)
                    seen.add(param.name)

        changed = True
        while changed:
            changed = False
            for section_id in self.order_added:
                entry = self.entries[section_id]
                assert entry.ast is not None
                existing_names = {param.name for param in entry.context_params}
                for pred_symbol in self._collect_pred_symbol_deps(entry.ast):
                    for param in pred_symbol.context_params:
                        if param.name not in existing_names:
                            entry.context_params.append(param)
                            existing_names.add(param.name)
                            changed = True
                for dep_id in self._collect_rule_deps(entry.ast):
                    dep = self.entries.get(dep_id)
                    if dep is None:
                        continue
                    for param in dep.context_params:
                        if param.name not in existing_names:
                            entry.context_params.append(param)
                            existing_names.add(param.name)
                            changed = True

        # Order inferred/propagated context params deterministically by origin line (preserving explicit author order).
        for section_id in self.order_added:
            entry = self.entries[section_id]
            if not entry.explicit_context_params and len(entry.context_params) > 1:
                entry.context_params = [
                    param
                    for _, param in sorted(
                        enumerate(entry.context_params),
                        key=lambda pair: (self.context_origin_lines.get(pair[1].name, 10**9), pair[0]),
                    )
                ]

    def _parse_rule_body(self, entry: GrammarRuleEntry) -> GExpr:
        tokens = tokenize_inline(entry.p_el, self.ignored)
        line = entry.line
        rhs_tokens = self._strip_rule_lhs(tokens, line)
        rhs_text = " ".join(token.val.lower() for token in rhs_tokens if token.kind == "text")

        ul_els = [n for n in entry.tail if n.tag == "ul"]
        dl_els = [n for n in entry.tail if n.tag == "dl"]
        post_paragraphs = [n for n in entry.tail if n.tag == "p"]

        full_text = " ".join(token.val.lower() for token in tokens if token.kind == "text")
        requires_nonnull = "requires a non-null" in full_text

        if dl_els:
            core = self._parse_switch_dl(entry, dl_els[0], line)
        elif ul_els:
            branches: list[GExpr] = []
            for li in direct_children(ul_els[0], "li", self.ignored):
                branches.extend(self._parse_ul_item(entry, li))
            alt = GExpr("alt", {"branches": branches})
            if "optionally followed by one of the following" in rhs_text:
                pre_tokens = self._tokens_before_phrase(rhs_tokens, r",?\s*optionally\s+followed\s+by\s+one\s+of\s+the\s+following")
                base_expr = self._parse_inline(entry, pre_tokens, line)
                core = GExpr("seq", {"items": [base_expr, GExpr("opt", {"body": alt})]})
            elif (
                "must be one of" in full_text
                or "one of the following" in rhs_text
                or not rhs_tokens
                or rhs_text in (":", "")
            ):
                core = alt
            else:
                raise CompileError(
                    f"Unhandled <p>+<ul> grammar header for '{entry.symbol.local_name}': {tokens_to_str(rhs_tokens)}",
                    source=self.source,
                    line=line,
                )
        else:
            core = self._parse_inline(entry, rhs_tokens, line)

        for post_p in post_paragraphs:
            part_tokens = tokenize_inline(post_p, self.ignored)
            stripped = self._strip_leading_text(part_tokens, r"^any\s+")
            suffix_expr = self._parse_inline(entry, stripped, el_line(post_p) or line)
            core = GExpr("seq", {"items": [core, suffix_expr]})

        if requires_nonnull:
            context_param = self._find_opt_context_param(entry, tokens, line)
            if context_param is None:
                raise CompileError(
                    f"Grammar rule '{entry.symbol.local_name}' requires a non-null context parameter; add `lean-context-params`.",
                    source=self.source,
                    line=line,
                )
            core = GExpr("guard_nonnull", {"param": context_param.name, "body": core})
        return core

    def _parse_switch_dl(self, entry: GrammarRuleEntry, dl: Element, line: int) -> GExpr:
        expr_compiler = ExprCompiler(self.registry, self.source)
        env = {param.name: param.name for param in entry.direct_context_params if not param.implicit and not param.instance}
        for param in entry.direct_context_params:
            if not param.implicit and not param.instance:
                env[f"_ty_{param.name}"] = param.type
        cases: list[tuple[str, GExpr]] = []
        default_body: GExpr | None = None
        pending_dts: list[Element] = []
        for child in dl.children:
            if not isinstance(child, Element) or is_ignored(child, self.ignored):
                continue
            if child.tag == "dt":
                pending_dts.append(child)
            elif child.tag == "dd":
                dd_paragraphs = direct_children(child, "p", self.ignored)
                dd_tokens = tokenize_inline(dd_paragraphs[0] if dd_paragraphs else child, self.ignored)
                body = self._parse_inline(entry, dd_tokens, el_line(child) or line)
                for dt in pending_dts:
                    dt_tokens = tokenize_inline(dt, self.ignored)
                    dt_text = " ".join(token.val.lower() for token in dt_tokens if token.kind == "text").strip(" ,:")
                    if dt_text in ("otherwise", "else", "default"):
                        default_body = body
                    else:
                        stripped = self._strip_leading_text(dt_tokens, r"^if\s+")
                        cond_expr = expr_compiler.compile_condition_tokens(stripped, env, el_line(dt) or line)
                        cases.append((cond_expr, body))
                pending_dts = []
        if not cases and default_body is None:
            raise CompileError(f"Empty `<dl>` switch in grammar rule '{entry.symbol.local_name}'.", source=self.source, line=line)
        return GExpr("switch", {"cases": cases, "default": default_body})

    def _strip_rule_lhs(self, tokens: list[Tok], line: int) -> list[Tok]:
        dfn_idx = next((i for i, token in enumerate(tokens) if token.kind == "dfn"), None)
        if dfn_idx is None:
            raise CompileError(f"Expected <dfn> in grammar rule: {tokens_to_str(tokens)}", source=self.source, line=line)
        after = tokens[dfn_idx + 1 :]
        for i, token in enumerate(after):
            if token.kind != "text":
                continue
            match = re.search(
                r"\b(?:must\s+be(?:\s+one\s+of\s+the\s+following:?)?|is(?:\s+defined\s+as)?)\b",
                token.val,
                flags=re.I,
            )
            if match:
                remaining = token.val[match.end() :].lstrip(" :").strip()
                res = ([Tok("text", remaining)] if remaining else []) + after[i + 1 :]
                trimmed: list[Tok] = []
                for item_token in res:
                    if item_token.kind == "text":
                        end_match = re.search(r"\.(?:\s|$)", item_token.val)
                        if end_match:
                            pre = item_token.val[: end_match.start()].strip()
                            if pre:
                                trimmed.append(Tok("text", pre))
                            break
                    trimmed.append(item_token)
                return trimmed
        raise CompileError(f"Could not find copula ('must be'/'is') in grammar rule: {tokens_to_str(tokens)}", source=self.source, line=line)

    @staticmethod
    def _strip_leading_text(tokens: list[Tok], pat: str) -> list[Tok]:
        out = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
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
    def _tokens_before_phrase(tokens: list[Tok], pat: str) -> list[Tok]:
        out: list[Tok] = []
        for token in tokens:
            if token.kind == "text":
                match = re.search(pat, token.val, flags=re.I)
                if match:
                    pre = token.val[: match.start()].strip()
                    if pre:
                        out.append(Tok("text", pre))
                    return out
            out.append(token)
        return out

    def _parse_ul_item(self, entry: GrammarRuleEntry, li: Element) -> list[GExpr]:
        line = el_line(li)
        parts = direct_children(li, "p", self.ignored)
        dl_els = direct_children(li, "dl", self.ignored)
        if dl_els:
            # Generic `switching on <ctx>'s <field>:`
            lead_tokens = tokenize_inline(parts[0] if parts else li, self.ignored)
            context_param = self._find_opt_context_param(entry, lead_tokens, line)
            field_name: str | None = None
            field_type: str = ""
            for token in lead_tokens:
                if token.kind == "ref":
                    ref_symbol = self.registry.resolve_token(token, line, required=False)
                    if ref_symbol is not None and ref_symbol.field_name:
                        field_name = ref_symbol.field_name
                        field_type = ref_symbol.type or ref_symbol.return_type or ""
                        break
            if context_param is None or field_name is None:
                raise CompileError(
                    f"Grammar `<dl class=switch>` requires an Option context param and a struct field link: {tokens_to_str(lead_tokens)}",
                    source=self.source,
                    line=line,
                )
            branches: list[GExpr] = []
            prev_conds: list[str] = []
            cur_dt: Element | None = None
            for child in dl_els[0].children:
                if not isinstance(child, Element) or is_ignored(child, self.ignored):
                    continue
                if child.tag == "dt":
                    cur_dt = child
                elif child.tag == "dd" and cur_dt is not None:
                    dt_tokens = tokenize_inline(cur_dt, self.ignored)
                    dd_prop = direct_children(child, "p", self.ignored)
                    dd_tokens = tokenize_inline(dd_prop[0] if dd_prop else child, self.ignored)
                    dd_expr = self._parse_inline(entry, dd_tokens, el_line(child) or line)
                    cond_expr = self._compile_switch_dt_cond(dt_tokens, f"ctxVal.{field_name}", prev_conds, el_line(cur_dt) or line, value_type=field_type)
                    if not (len(dt_tokens) == 1 and dt_tokens[0].kind == "text" and dt_tokens[0].val.strip().lower() in ("anything else", "otherwise")):
                        prev_conds.append(cond_expr)
                    branches.append(GExpr("guard_ctx_cond", {"param": context_param.name, "cond": cond_expr, "body": dd_expr}))
                    cur_dt = None
            return branches
        tokens = tokenize_inline(parts[0] if parts else li, self.ignored)
        return [self._parse_inline(entry, tokens, line)]

    def _call_bool_pred(self, pred_symbol: Symbol, s_arg: str, prefix_args: list[str] | None = None, *, value_type: str = "") -> str:
        """Emit a `Bool` predicate call on `s_arg`, guarding refined `String` params only when `s_arg` is a plain `String`."""
        fn = self.registry.ref_for_lean(pred_symbol)
        pargs = list(prefix_args or [])
        explicit_param_list = [param for param in pred_symbol.params if not param.implicit and not param.instance and not is_proof_param(param)]
        last_type = explicit_param_list[-1].type if explicit_param_list else ""
        ref_symbol = self.registry.find_refined_type(last_type) if last_type else None
        val_ref = self.registry.find_refined_type(value_type) if value_type else None
        if ref_symbol is not None and (ref_symbol.refined_base or "String") == "String":
            if val_ref is not None and val_ref.refined_type == ref_symbol.refined_type:
                call_args = " ".join(pargs + [s_arg])
                return f"{fn} {call_args}"
            refined_pred = self.registry.ref_for_lean(ref_symbol)
            call_args = " ".join(pargs + [f"⟨{s_arg}, isValid⟩"])
            return f"(if isValid : {refined_pred} ({s_arg}) = true then {fn} {call_args} else false)"
        arg_expr = f"{s_arg}.val" if (val_ref is not None and (val_ref.refined_base or "String") == "String" and last_type == "String") else s_arg
        call_args = " ".join(pargs + [arg_expr])
        return f"{fn} {call_args}"

    def _compile_switch_dt_cond(
        self,
        dt_tokens: list[Tok],
        val_expr: str,
        prev_conds: list[str],
        line: int,
        *,
        value_type: str = "",
    ) -> str:
        text = " ".join(token.val.lower() for token in dt_tokens if token.kind == "text").strip(" .")
        codes = [token for token in dt_tokens if token.kind == "code"]
        refs = [token for token in dt_tokens if token.kind == "ref"]
        if text in ("anything else", "otherwise") and not codes and not refs:
            if not prev_conds:
                return "True"
            return " ∧ ".join(f"¬({cond_item})" for cond_item in prev_conds)
        val_ref = self.registry.find_refined_type(value_type) if value_type else None
        cmp_expr = f"{val_expr}.val" if (val_ref is not None and (val_ref.refined_base or "String") == "String") else val_expr
        parts: list[str] = []
        if refs:
            for ref_token in refs:
                ref_symbol = self.registry.resolve_token(ref_token, line, required=True)
                assert ref_symbol is not None
                if ref_symbol.kind in ("predicate", "set", "lookup-table"):
                    parts.append(f"{self._call_bool_pred(ref_symbol, val_expr, value_type=value_type)} = true")
            if codes and ("not" in text or "excluding" in text):
                for code_val in codes:
                    parts.append(f"{cmp_expr} ≠ {lean_str(code_val.val)}")
        elif len(codes) == 1:
            parts.append(f"{cmp_expr} = {lean_str(codes[0].val)}")
        else:
            raise CompileError(f"Unrecognized grammar switch case: {tokens_to_str(dt_tokens)}", source=self.source, line=line)
        return " ∧ ".join(parts)

    def _parse_inline(self, entry: GrammarRuleEntry, tokens: list[Tok], line: int) -> GExpr:
        tokens = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
        if tokens and tokens[-1].kind == "text":
            tokens[-1].val = tokens[-1].val.rstrip(".").strip()
            if not tokens[-1].val:
                tokens.pop()
        if not tokens:
            raise CompileError("Empty grammar expression.", source=self.source, line=line)

        all_text = " ".join(token.val.lower() for token in tokens if token.kind == "text")
        full_plain = " ".join(token.val.lower() for token in tokens if token.kind in ("text", "ref")).strip()

        # 1. `when a non-null <ctx> is given, <body>`
        if all_text.startswith("when a non-null") and "is given" in all_text:
            for i, token in enumerate(tokens):
                if token.kind == "text" and "is given," in token.val.lower():
                    after = re.split(r"is\s+given,", token.val, maxsplit=1, flags=re.I)[1].strip()
                    sub = ([Tok("text", after)] if after else []) + tokens[i + 1 :]
                    context_param = self._find_opt_context_param(entry, tokens[: i + 1], line)
                    if context_param is None:
                        raise CompileError(f"Missing Option context param for non-null guard: {tokens_to_str(tokens)}", source=self.source, line=line)
                    return GExpr("guard_nonnull", {"param": context_param.name, "body": self._parse_inline(entry, sub, line)})

        # 2. `if <ctx> has [not / does not have] a[n] <pred-ref>, <body>`
        if all_text.startswith("if "):
            for i, token in enumerate(tokens):
                if token.kind == "ref":
                    ref_symbol = self.registry.resolve_token(token, line, required=False)
                    if ref_symbol is not None and ref_symbol.kind == "predicate" and i + 1 < len(tokens):
                        pre_text = " ".join(x.val.lower() for x in tokens[:i] if x.kind == "text")
                        if "has" in pre_text or "have" in pre_text or "is" in pre_text:
                            negated = "does not" in pre_text or " not " in (" " + pre_text + " ")
                            sub = tokens[i + 1 :]
                            if sub and sub[0].kind == "text":
                                sub[0] = Tok("text", sub[0].val.lstrip(",").strip())
                                if not sub[0].val:
                                    sub.pop(0)
                            context_param = self._find_opt_context_param(entry, tokens[:i], line)
                            if context_param is None:
                                raise CompileError(f"Missing Option context param in guard: {tokens_to_str(tokens)}", source=self.source, line=line)
                            pred_fn = self.registry.ref_for_lean(ref_symbol)
                            want = "false" if negated else "true"
                            return GExpr(
                                "guard_ctx_cond",
                                {
                                    "param": context_param.name,
                                    "cond": f"{pred_fn} ctxVal = {want}",
                                    "body": self._parse_inline(entry, sub, line),
                                },
                            )

        # 3. Additive bounded measure split:
        # `<sep>, optionally preceded by <R1>, and optionally followed by [either] <R2> [or <R3>], such that the sum of the <measure> ... is at most <M>`
        if "such that the sum of the" in full_plain and "at most" in full_plain:
            max_match = re.search(r"at\s+most\s+(\d+)", full_plain)
            if not max_match:
                raise CompileError(f"Expected integer bound after 'at most': {tokens_to_str(tokens)}", source=self.source, line=line)
            max_total = int(max_match.group(1))
            literal_code_points: list[int] = []
            for token in tokens:
                if token.kind == "cp":
                    literal_code_points.append(int(token.meta["int"]))
                elif token.kind == "text" and "," in token.val:
                    break
            separator_literal = "".join(chr(code_point) for code_point in literal_code_points)
            rule_refs: list[str] = []
            for token in tokens:
                if token.kind == "ref":
                    re_entry = self._resolve_rule_ref(token, line)
                    if re_entry is not None:
                        rule_refs.append(re_entry.symbol.id)
            if len(rule_refs) < 2:
                raise CompileError(f"Expected at least 2 grammar rule refs in bounded split: {tokens_to_str(tokens)}", source=self.source, line=line)
            return GExpr(
                "measure_split",
                {"lit": separator_literal, "pre_id": rule_refs[0], "post_ids": rule_refs[1:], "max": max_total},
            )

        # 4. `<rule-ref> with <measure-ref> <N>`
        measure_match = re.search(r"\bwith\s+.*?\s+(\d+)$", full_plain)
        if measure_match:
            meas_rule_refs = [self._resolve_rule_ref(token, line) for token in tokens if token.kind == "ref"]
            meas_refs_clean = [ref_token for ref_token in meas_rule_refs if ref_token is not None]
            if len(meas_refs_clean) == 1 and meas_refs_clean[0].local_params:
                return GExpr("ref", {"target_id": meas_refs_clean[0].symbol.id, "local_arg": measure_match.group(1)})

        # 5. `<base> that does not start with: <gexpr>`
        if "that does not start with:" in full_plain:
            base_tokens = self._tokens_before_phrase(tokens, r"\bthat\s+does\s+not\s+start\s+with:")
            idx = next(i for i, token in enumerate(tokens) if token.kind == "text" and "that does not start with:" in token.val.lower())
            raw_after = re.split(r"that\s+does\s+not\s+start\s+with:", tokens[idx].val, maxsplit=1, flags=re.I)[1].strip()
            prefix_tokens = ([Tok("text", raw_after)] if raw_after else []) + tokens[idx + 1 :]
            return GExpr(
                "filter_not_prefix_g",
                {
                    "base": self._parse_inline(entry, base_tokens, line),
                    "prefix": self._parse_inline(entry, prefix_tokens, line),
                },
            )

        # 6. Chainable `, optionally followed by` / `and optionally followed by`
        if "optionally followed by" in all_text:
            segments: list[tuple[bool, list[Tok]]] = []
            cur: list[Tok] = []
            opt_flag = False
            for token in tokens:
                if token.kind == "text" and re.search(r"(?:,\s*(?:and\s+)?|\band\s+)?optionally\s+followed\s+by\b", token.val, flags=re.I):
                    parts = re.split(r"(?:,\s*(?:and\s+)?|\band\s+)?optionally\s+followed\s+by\b", token.val, flags=re.I)
                    for split_idx, part in enumerate(parts):
                        if split_idx > 0:
                            segments.append((opt_flag, cur))
                            cur = []
                            opt_flag = True
                        if part.strip().strip(","):
                            cur.append(Tok("text", part.strip().strip(",")))
                else:
                    cur.append(token)
            segments.append((opt_flag, cur))
            items: list[GExpr] = []
            for is_opt, segment in segments:
                segment = [x for x in segment if x.kind != "text" or x.val.strip()]
                if not segment:
                    continue
                grammar_expr = self._parse_inline(entry, segment, line)
                items.append(GExpr("opt", {"body": grammar_expr}) if is_opt else grammar_expr)
            return items[0] if len(items) == 1 else GExpr("seq", {"items": items})

        # 7. `followed by` sequence
        if "followed by" in all_text:
            next_segments: list[list[Tok]] = []
            next_cur: list[Tok] = []
            for token in tokens:
                if token.kind == "text" and re.search(r"(?:,\s*)?\bfollowed\s+by\b", token.val, flags=re.I):
                    parts = re.split(r"(?:,\s*)?\bfollowed\s+by\b", token.val, flags=re.I)
                    for split_idx, part in enumerate(parts):
                        if split_idx > 0 and next_cur:
                            next_segments.append(next_cur)
                            next_cur = []
                        if part.strip().strip(","):
                            next_cur.append(Tok("text", part.strip().strip(",")))
                else:
                    next_cur.append(token)
            if next_cur:
                next_segments.append(next_cur)
            if len(next_segments) > 1:
                return GExpr("seq", {"items": [self._parse_inline(entry, s, line) for s in next_segments]})

        # 8. `<lhs> one of: <alt1>, <alt2>, or <alt3>`
        if "one of:" in all_text:
            for i, token in enumerate(tokens):
                if token.kind == "text" and "one of:" in token.val.lower():
                    pos = token.val.lower().index("one of:")
                    pre = token.val[:pos].strip().rstrip(", ").strip()
                    post = token.val[pos + len("one of:") :].strip()
                    lhs = tokens[:i] + ([Tok("text", pre)] if pre else [])
                    rhs = ([Tok("text", post)] if post else []) + tokens[i + 1 :]
                    if lhs and lhs[-1].kind == "text":
                        lhs[-1] = Tok("text", re.sub(r"(?:,\s*)?\band\s*$", "", lhs[-1].val, flags=re.I).strip())
                        if not lhs[-1].val:
                            lhs.pop()
                    alt_branches = [self._parse_inline(entry, branch, line) for branch in self._split_or_list(rhs)]
                    return GExpr("seq", {"items": [self._parse_inline(entry, lhs, line), GExpr("alt", {"branches": alt_branches})]})

        return self._parse_atom_or_filter(entry, tokens, line)

    @staticmethod
    def _split_or_list(tokens: list[Tok]) -> list[list[Tok]]:
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        for token in tokens:
            if token.kind == "text":
                for split_idx, segment in enumerate(re.split(r"(?:,\s*(?:or(?:\s+|$))?|(?:\s+|^)\bor\b(?:\s+|$))", token.val, flags=re.I)):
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

    def _parse_atom_or_filter(self, entry: GrammarRuleEntry, tokens: list[Tok], line: int) -> GExpr:
        all_text = " ".join(token.val.lower() for token in tokens if token.kind == "text")
        full_plain = " ".join(token.val.lower() for token in tokens if token.kind in ("text", "ref")).strip()

        # 1. `<rule> that is [not] a[n] <case-match-ref> match for [a <pred-ref>] [that is not / and not [a ... match for] "<code>"]`
        # Checked BEFORE `string that is a <pred-ref>` so `<rule> string that is a[n] <match-ref> match for ...` routes here.
        if "match for" in full_plain:
            rule_entry = next((self._resolve_rule_ref(token, line) for token in tokens if token.kind == "ref" and self._resolve_rule_ref(token, line) is not None), None)
            if rule_entry is not None:
                pred_symbols: list[Symbol] = []
                fold_fn: str | None = None
                for token in tokens:
                    if token.kind != "ref":
                        continue
                    ref_symbol = self.registry.resolve_token(token, line, required=False)
                    if ref_symbol is None or ref_symbol.id == rule_entry.symbol.id:
                        continue
                    # Case-insensitive binary predicate (2 String params -> Bool) vs unary lookup/predicate (1 String param -> Bool)
                    explicit_param_list = [param for param in ref_symbol.params if not (param.implicit or param.instance)]
                    if ref_symbol.kind in ("predicate", "algorithm") and len(explicit_param_list) == 2 and ref_symbol.return_type == "Bool":
                        fold_fn = self.registry.ref_for_lean(ref_symbol)
                    elif ref_symbol.kind in ("predicate", "lookup-table", "set") and len(explicit_param_list) <= 1:
                        pred_symbols.append(ref_symbol)
                codes = [token.val for token in tokens if token.kind == "code"]
                collected_code_points = [int(token.meta["int"]) for token in tokens if token.kind == "cp"]
                # Determine negated match vs positive match with excluded literal
                before_match, after_match = full_plain.split("match for", 1)
                is_neg_outer = bool(re.search(r"\bthat\s+is\s+not\b", before_match))
                is_excl_code = bool(
                    re.search(r"\b(?:that\s+is\s+not|and\s+not(?:\s+(?:an?\s+.*?)?match\s+for)?)\b", after_match)
                )
                filtered_expr = GExpr(
                    "rule_match_filter",
                    {
                        "target_id": rule_entry.symbol.id,
                        "pred_syms": pred_symbols,
                        "fold_fn": fold_fn,
                        "codes": codes,
                        "neg_outer": is_neg_outer,
                        "excl_code": is_excl_code,
                    },
                )
                if collected_code_points:
                    return GExpr("seq", {"items": [filtered_expr, GExpr("lit", {"str": chr(collected_code_points[0])})]})
                return filtered_expr

        # 2. `a string that is a <pred-ref>`
        if "string that is a" in full_plain:
            for token in tokens:
                if token.kind == "ref":
                    ref_symbol = self.registry.resolve_token(token, line, required=False)
                    if ref_symbol is not None and ref_symbol.kind in ("predicate", "algorithm"):
                        return GExpr("pred_sym", {"sym": ref_symbol})

        # 3. `<base> that does not start with <word-count> U+XXXX`
        two_part_match = re.search(r"\bthat\s+does\s+not\s+start\s+with\s+(one|two|three|four|\d+)\b", full_plain)
        if two_part_match:
            repeat_count = _WORD_COUNTS.get(two_part_match.group(1), int(two_part_match.group(1)) if two_part_match.group(1).isdigit() else 1)
            code_point = int([token.meta["int"] for token in tokens if token.kind == "cp"][-1])
            base_tokens = self._tokens_before_phrase(tokens, r"\bthat\s+does\s+not\s+start\s+with\b")
            return GExpr("filter_not_prefix", {"base": self._parse_inline(entry, base_tokens, line), "prefix_lit": chr(code_point) * repeat_count})

        # 4. `<base>, [and not start with | that does not start with | not starting with] <cp | code | const-ref>`
        not_start_match = re.search(
            r",?\s*\b(?:and\s+not\s+start\s+with|that\s+does\s+not\s+start\s+with|not\s+starting\s+with)\b",
            all_text,
            flags=re.I,
        )
        if not_start_match:
            base_tokens = self._tokens_before_phrase(
                tokens,
                r",?\s*\b(?:and\s+not\s+start\s+with|that\s+does\s+not\s+start\s+with|not\s+starting\s+with)\b",
            )
            after_tokens = tokens[len(base_tokens) :]
            code_points_after = [int(token.meta["int"]) for token in after_tokens if token.kind == "cp"]
            codes_after = [token.val for token in after_tokens if token.kind == "code"]
            refs_after = [token for token in after_tokens if token.kind == "ref"]
            if code_points_after:
                return GExpr("filter_not_prefix", {"base": self._parse_inline(entry, base_tokens, line), "prefix_lit": chr(code_points_after[-1])})
            if codes_after:
                return GExpr("filter_not_prefix", {"base": self._parse_inline(entry, base_tokens, line), "prefix_lit": codes_after[-1]})
            if refs_after:
                ref_symbol = self.registry.resolve_token(refs_after[-1], line, required=True)
                assert ref_symbol is not None
                if ref_symbol.kind == "const":
                    return GExpr("filter_not_prefix", {"base": self._parse_inline(entry, base_tokens, line), "prefix_expr": self.registry.ref_for_lean(ref_symbol)})
                return GExpr("filter_not_prefix_g", {"base": self._parse_inline(entry, base_tokens, line), "prefix": self._parse_inline(entry, after_tokens, line)})

        # 5. `<base>, the first of which (if any) is not U+XXXX`
        if "the first of which" in all_text and "is not" in all_text:
            base_tokens = self._tokens_before_phrase(tokens, r",\s*the\s+first\s+of\s+which\b")
            code_point = int([token.meta["int"] for token in tokens[len(base_tokens) :] if token.kind == "cp"][-1])
            return GExpr("filter_first_not", {"base": self._parse_inline(entry, base_tokens, line), "cp": code_point})

        # 6. `<base>, that together are not <pred1> or <pred2>`
        if "that together are not" in all_text:
            base_tokens = self._tokens_before_phrase(tokens, r",?\s*\bthat\s+together\s+are\s+not\b")
            negated_symbols: list[Symbol] = []
            for token in tokens[len(base_tokens) :]:
                if token.kind == "ref":
                    ref_symbol = self.registry.resolve_token(token, line, required=True)
                    assert ref_symbol is not None
                    negated_symbols.append(ref_symbol)
            return GExpr("filter_not_preds", {"base": self._parse_inline(entry, base_tokens, line), "preds": negated_symbols})

        # 7. Numeric range (`[count] shortest possible string(s) ... range lo to hi`)
        if "shortest possible string" in all_text and "range" in all_text:
            range_match = re.search(r"range\s+(0x[0-9a-f]+|\d+)\s+to\s+(0x[0-9a-f]+|\d+)", all_text, flags=re.I)
            if not range_match:
                raise CompileError(f"Expected numeric range in {all_text!r}", source=self.source, line=line)
            low = int(range_match.group(1), 0)
            high = int(range_match.group(2), 0)
            radix = 16 if "hex" in all_text else (8 if "octal" in all_text else 10)
            num_expr = GExpr("shortest_num", {"radix": radix, "lo": low, "hi": high})
            if "separated from each other by" in all_text:
                separator = int([token.meta["int"] for token in tokens if token.kind == "cp"][-1])
                count: int | None = None
                for word, n in _WORD_COUNTS.items():
                    if re.search(rf"\b{word}\b", all_text):
                        count = n
                        break
                min_n = count if count is not None else (1 if "one or more" in all_text else 0)
                return GExpr("repeat", {"elem": num_expr, "min": min_n, "max": count, "sep": chr(separator)})
            return num_expr

        # 8. `one or more <digit-ref> representing a [decimal|hex] number that is a <UIntN-type-ref>`
        if "representing" in all_text and "number" in all_text:
            radix = 16 if "hex" in all_text else 10
            range_match = re.search(r"range\s+(0x[0-9a-f]+|\d+)\s+to\s+(0x[0-9a-f]+|\d+)", all_text, flags=re.I)
            if range_match:
                return GExpr("num_range", {"radix": radix, "lo": int(range_match.group(1), 0), "hi": int(range_match.group(2), 0)})
            for token in tokens:
                if token.kind == "ref":
                    ref_symbol = self.registry.resolve_token(token, line, required=False)
                    if ref_symbol is not None and uint_bound(ref_symbol.lean_name) is not None:
                        upper_bound = uint_bound(ref_symbol.lean_name)
                        assert upper_bound is not None
                        low, high = 0, upper_bound - 1
                        return GExpr("num_range", {"radix": radix, "lo": low, "hi": high})

        # 8b. `a [decimal|hex|octal] integer/number between lo and hi[, inclusive]`
        between_match = re.search(
            r"\b(?:decimal|hex|hexadecimal|octal)\s+(?:integer|number)\s+between\s+(0x[0-9a-f]+|\d+)\s+and\s+(0x[0-9a-f]+|\d+)",
            all_text,
            flags=re.I,
        )
        if between_match:
            radix = 16 if "hex" in all_text else (8 if "octal" in all_text else 10)
            return GExpr("num_range", {"radix": radix, "lo": int(between_match.group(1), 0), "hi": int(between_match.group(2), 0)})

        # 9. Separated repetition of a grammar rule (`one or more <rule>, separated from each other by U+XXXX`)
        if "separated from each other by" in all_text:
            separator = int([token.meta["int"] for token in tokens if token.kind == "cp"][-1])
            rule_entry = next((self._resolve_rule_ref(token, line) for token in tokens if token.kind == "ref" and self._resolve_rule_ref(token, line) is not None), None)
            if rule_entry is None:
                raise CompileError(f"Expected grammar rule ref before 'separated from each other by': {tokens_to_str(tokens)}", source=self.source, line=line)
            min_n = 1 if "one or more" in all_text else 0
            return GExpr("repeat", {"elem": GExpr("ref", {"target_id": rule_entry.symbol.id}), "min": min_n, "max": None, "sep": chr(separator)})

        # 10. Composite `unit` sequence (`zero or more` / `one or more` `<unit-seq-ref> [excluding ...]`)
        for idx, token in enumerate(tokens):
            if token.kind == "ref":
                ref_symbol = self.registry.resolve_token(token, line, required=False)
                if ref_symbol is not None and ref_symbol.kind == "unit" and ref_symbol.unit_meta and ref_symbol.unit_meta.get("form") == "sequence":
                    min_n = 1 if full_plain.startswith("one or more") else 0
                    excl_fn = self._parse_unit_exclusions(tokens[idx + 1 :], line)
                    return GExpr("unit_seq", {"sym": ref_symbol, "min": min_n, "excluded": excl_fn})

        # 11. Character-class repetition (`zero or more [of] <set/cp list>`, `one or more [of] <set/cp list>`, `one <set-ref>`)
        if re.match(r"^(?:zero|one)\s+or\s+more\b", full_plain):
            preds = self._parse_char_class_tokens(tokens, line)
            if preds:
                min_n = 1 if full_plain.startswith("one or more") else 0
                return GExpr("char_rep", {"preds": preds, "min": min_n, "max": None})
        if full_plain.startswith("one ") and any(token.kind == "ref" for token in tokens):
            first_ref = next(token for token in tokens if token.kind == "ref")
            ref_symbol = self.registry.resolve_token(first_ref, line, required=False)
            if ref_symbol is not None and ref_symbol.kind == "set":
                return GExpr("char_rep", {"preds": [f"{self.registry.ref_for_lean(ref_symbol)} c"], "min": 1, "max": 1})

        # 12. Sequential `A and B` (e.g. `U+003A (:) and a <rule>`)
        and_pos = next((i for i, token in enumerate(tokens) if token.kind == "text" and re.search(r"\band\b", token.val, flags=re.I)), None)
        if and_pos is not None and all_text != "the empty string":
            and_token = tokens[and_pos]
            match = re.search(r",?\s*\band\b\s*", and_token.val, flags=re.I)
            assert match is not None
            lhs = tokens[:and_pos] + ([Tok("text", and_token.val[: match.start()].strip())] if and_token.val[: match.start()].strip() else [])
            rhs = ([Tok("text", and_token.val[match.end() :].strip())] if and_token.val[match.end() :].strip() else []) + tokens[and_pos + 1 :]
            if any(x.kind != "text" for x in lhs) and any(x.kind != "text" for x in rhs):
                return GExpr("seq", {"items": [self._parse_atom_or_filter(entry, lhs, line), self._parse_inline(entry, rhs, line)]})

        # 13. Atomic literals, rule references, predicate references
        non_text = [token for token in tokens if token.kind != "text"]
        if all_text == "the empty string" and not non_text:
            return GExpr("lit", {"str": ""})
        if len(non_text) == 1:
            nonterminal = non_text[0]
            if nonterminal.kind == "cp":
                return GExpr("lit", {"str": chr(int(nonterminal.meta["int"]))})
            if nonterminal.kind == "code":
                return GExpr("lit", {"str": nonterminal.val})
            if nonterminal.kind == "ref":
                referenced_rule_entry = self._resolve_rule_ref(nonterminal, line)
                if referenced_rule_entry is not None:
                    return GExpr("ref", {"target_id": referenced_rule_entry.symbol.id})
                ref_symbol = self.registry.resolve_token(nonterminal, line, required=True)
                assert ref_symbol is not None
                if ref_symbol.kind in ("predicate", "algorithm"):
                    return GExpr("pred_sym", {"sym": ref_symbol})
                if ref_symbol.kind == "set":
                    return GExpr("char_rep", {"preds": [f"{self.registry.ref_for_lean(ref_symbol)} c"], "min": 1, "max": 1})

        raise CompileError(f"Unrecognized grammar phrase: {tokens_to_str(tokens)}", source=self.source, line=line)

    def _parse_unit_exclusions(self, tail: list[Tok], line: int) -> str:
        code_points = [int(token.meta["int"]) for token in tail if token.kind == "cp"]
        pred_parts: list[str] = []
        for token in tail:
            if token.kind == "ref":
                ref_symbol = self.registry.resolve_token(token, line, required=True)
                assert ref_symbol is not None
                if ref_symbol.kind in ("set", "predicate"):
                    pred_parts.append(f"{self.registry.ref_for_lean(ref_symbol)} char")
        for code_point in code_points:
            pred_parts.append(f"char == {lean_char(code_point)}")
        if not pred_parts:
            return "(fun _ => false)"
        if len(pred_parts) == 1 and pred_parts[0].endswith(" char") and "==" not in pred_parts[0]:
            return pred_parts[0][:-5]
        return f"(fun char => {' || '.join(pred_parts)})"

    def _parse_char_class_tokens(self, tokens: list[Tok], line: int) -> list[str]:
        preds: list[str] = []
        for token in tokens:
            if token.kind == "ref":
                ref_symbol = self.registry.resolve_token(token, line, required=True)
                assert ref_symbol is not None
                if ref_symbol.kind in ("set", "predicate"):
                    preds.append(f"{self.registry.ref_for_lean(ref_symbol)} c")
                elif ref_symbol.kind != "type":
                    raise CompileError(f"Non-predicate ref [{token.val}] in character class", source=self.source, line=line)
            elif token.kind == "cp":
                preds.append(f"c == {lean_char(int(token.meta['int']))}")
        if not preds:
            raise CompileError(f"Empty character class in grammar: {tokens_to_str(tokens)}", source=self.source, line=line)
        return preds

    def emit_blocks(self) -> list[list[str]]:
        if not self.order_added:
            return []
        self._parse_all()

        # Topological sort: leaf rules before callers
        emitted: set[str] = set()
        ordered: list[str] = []

        def visit(section_id: str) -> None:
            if section_id in emitted or section_id not in self.entries:
                return
            emitted.add(section_id)
            grammar_ast = self.entries[section_id].ast
            assert grammar_ast is not None
            for dep in self._collect_rule_deps(grammar_ast):
                visit(dep)
            ordered.append(section_id)

        for section_id in self.order_added:
            visit(section_id)

        blocks: list[list[str]] = []
        for section_id in ordered:
            entry = self.entries[section_id]
            assert entry.ast is not None
            used_prefix = {param.name for param in entry.context_params} | {param.name for param in entry.local_params}
            input_var = "str" if "input" in used_prefix else "input"
            all_params = list(entry.context_params) + list(entry.local_params) + [ParamSpec(name=input_var, type="String")]
            entry.symbol.context_params = list(entry.context_params)
            entry.symbol.params = all_params
            entry.symbol.return_type = "Prop"
            entry.symbol.type = " → ".join(param.type for param in all_params if param.type) + " → Prop"

            binders = " ".join(param.to_lean_binder() for param in all_params)
            local_var = entry.local_params[0].name if entry.local_params else None
            init_used = frozenset(param.name for param in all_params)
            prop_str = self._compile_gexpr(entry.ast, input_var, entry, local_var=local_var, used=init_used)
            blocks.append(
                [
                    f"/-- Compiled from `{self.source}`:L{entry.line} (`#{entry.symbol.id}`). -/",
                    f"def {entry.symbol.local_name} {binders} : Prop :=",
                    f"  {prop_str}",
                ]
            )
        return blocks

    def emit_all(self) -> list[str]:
        lines: list[str] = []
        for block in self.emit_blocks():
            lines.extend(block)
            lines.append("")
        return lines

    def _call_rule(self, target_id: str, s_arg: str, local_arg: str | None = None) -> str:
        target_entry = self.entries[target_id]
        args = [param.name for param in target_entry.context_params]
        if local_arg is not None:
            args.append(local_arg)
        args.append(s_arg)
        return f"{target_entry.symbol.local_name} " + " ".join(args)

    def _compile_gexpr(
        self,
        grammar_expr: GExpr,
        s_var: str,
        cur: GrammarRuleEntry,
        *,
        local_var: str | None = None,
        used: frozenset[str] = frozenset(),
    ) -> str:
        k = grammar_expr.kind
        if k == "lit":
            return f"{s_var} = {lean_str(grammar_expr.data['str'])}"
        if k == "pred_sym":
            pred_symbol: Symbol = grammar_expr.data["sym"]
            args = [param.name for param in pred_symbol.context_params]
            # Also pass matching context params from `cur` if `psym`'s params match by name
            cur_context_names = {param.name for param in cur.context_params}
            for param in pred_symbol.params[:-1]:
                if not param.implicit and not param.instance and not is_proof_param(param) and param.name in cur_context_names and param.name not in args:
                    args.append(param.name)
            return f"{self._call_bool_pred(pred_symbol, s_var, args)} = true"
        if k == "ref":
            target_id = grammar_expr.data["target_id"]
            local_arg = grammar_expr.data.get("local_arg")
            if local_arg is None and local_var is not None and target_id in self.entries and not self.entries[target_id].local_params:
                measure_weight = self.measure_weights.get(cur.symbol.id)
                if measure_weight is not None:
                    return f"{local_var} = {measure_weight} ∧ {self._call_rule(target_id, s_var)}"
            return self._call_rule(target_id, s_var, local_arg)
        if k == "shortest_num":
            return f"Bikeshed2Lean.isShortestRadixInRange {grammar_expr.data['radix']} {grammar_expr.data['lo']} {grammar_expr.data['hi']} {s_var} = true"
        if k == "num_range":
            return f"Bikeshed2Lean.isRadixInRange {grammar_expr.data['radix']} {grammar_expr.data['lo']} {grammar_expr.data['hi']} {s_var} = true"
        if k == "unit_seq":
            used_symbol: Symbol = grammar_expr.data["sym"]
            fn = self.registry.ref_for_lean(used_symbol)
            cond = f"{fn} {grammar_expr.data['excluded']} {s_var}.toList = true"
            if grammar_expr.data["min"] >= 1:
                return f"{cond} ∧ {s_var} ≠ \"\""
            return cond
        if k == "char_rep":
            pred_body = " || ".join(grammar_expr.data["preds"])
            v = self._alloc_var("char", used)
            pred_renamed = re.sub(r"\bc\b", v, pred_body)
            if grammar_expr.data["min"] == 1 and grammar_expr.data["max"] == 1:
                return f"∃ {v} : Char, {s_var} = String.singleton {v} ∧ ({pred_renamed}) = true"
            base = f"∀ {v} ∈ {s_var}.toList, ({pred_renamed}) = true"
            if grammar_expr.data["min"] >= 1:
                return f"{s_var} ≠ \"\" ∧ ({base})"
            return base
        if k == "rule_match_filter":
            target_id = grammar_expr.data["target_id"]
            base_call = self._call_rule(target_id, s_var)
            fold_fn: str | None = grammar_expr.data["fold_fn"]
            pred_symbols: list[Symbol] = grammar_expr.data["pred_syms"]
            codes: list[str] = grammar_expr.data["codes"]
            neg_outer: bool = grammar_expr.data["neg_outer"]
            excl_code: bool = grammar_expr.data["excl_code"]
            # Prefer a registered lowercase normalizer if fold_fn is a binary case-insensitive matcher;
            # otherwise test directly against the binary predicate for literals and lowered value for predicates.
            conds = [base_call]
            for sub_parts in pred_symbols:
                val_arg = s_var
                # Look for a unary String -> String case-folding function in the same spec as fold_fn if available
                if fold_fn:
                    lower_symbol = self._find_case_lower_function(fold_fn)
                    if lower_symbol is not None:
                        val_arg = f"({self.registry.ref_for_lean(lower_symbol)} {s_var})"
                want = "false" if neg_outer else "true"
                conds.append(f"{self._call_bool_pred(sub_parts, val_arg)} = {want}")
            for lit in codes:
                if fold_fn:
                    want = "false" if (excl_code or (neg_outer and not pred_symbols)) else "true"
                    conds.append(f"{fold_fn} {s_var} {lean_str(lit)} = {want}")
                else:
                    op = "≠" if (excl_code or (neg_outer and not pred_symbols)) else "="
                    conds.append(f"{s_var} {op} {lean_str(lit)}")
            return " ∧ ".join(conds)
        if k == "alt":
            parts = [f"({self._compile_gexpr(branch, s_var, cur, local_var=local_var, used=used)})" for branch in grammar_expr.data["branches"]]
            return " ∨ ".join(parts)
        if k == "opt":
            return f"{s_var} = \"\" ∨ ({self._compile_gexpr(grammar_expr.data['body'], s_var, cur, used=used)})"
        if k == "repeat":
            elem = grammar_expr.data["elem"]
            separator = grammar_expr.data["sep"]
            min_n = grammar_expr.data["min"]
            max_n = grammar_expr.data["max"]
            list_items = self._alloc_var("segments", used)
            used_after_items = used | {list_items}
            param = self._alloc_var("segment", used_after_items)
            used_inner = used_after_items | {param}
            clauses: list[str] = []
            if min_n == max_n and min_n is not None:
                clauses.append(f"{list_items}.length = {min_n}")
            elif local_var is not None:
                clauses.append(f"{list_items}.length = {local_var}")
            elif min_n >= 1:
                clauses.append(f"{list_items}.length ≥ {min_n}")
            elem_prop = self._compile_gexpr(elem, param, cur, used=used_inner)
            clauses.append(f"(∀ {param} ∈ {list_items}, {elem_prop})")
            clauses.append(f"{s_var} = String.ofList (List.intercalate [{lean_char(ord(separator))}] ({list_items}.map String.toList))")
            if local_var is not None and min_n >= 1:
                return f"{local_var} ≥ {min_n} ∧ ∃ {list_items} : List String, " + " ∧ ".join(clauses)
            return f"∃ {list_items} : List String, " + " ∧ ".join(clauses)
        if k == "seq":
            items: list[GExpr] = []
            for item in grammar_expr.data["items"]:
                if item.kind == "seq":
                    items.extend(item.data["items"])
                else:
                    items.append(item)
            weight = self.measure_weights.get(cur.symbol.id) if local_var is not None else None
            has_local_ref = any(
                item.kind == "ref" and item.data["target_id"] in self.entries and bool(self.entries[item.data["target_id"]].local_params)
                for item in items
            )
            use_weighted_sub = weight is not None and has_local_ref
            non_lit_count = sum(1 for item in items if item.kind != "lit")
            vars_: list[str] = []
            item_vars: list[tuple[GExpr, str | None]] = []
            cur_used = set(used)
            sib_idx = 0
            for item in items:
                if item.kind == "lit":
                    item_vars.append((item, None))
                    continue
                sib_idx += 1
                var_idx = self._alloc_var("part", frozenset(cur_used), sibling_total=non_lit_count, sibling_idx=sib_idx)
                cur_used.add(var_idx)
                vars_.append(var_idx)
                item_vars.append((item, var_idx))
            inner_used = frozenset(cur_used)
            seq_conds: list[str] = []
            lit_strs: list[str] = []
            remaining_arg = f"({local_var} - {weight})" if use_weighted_sub else None
            for item, var_idx in item_vars:
                if var_idx is None:
                    lit_strs.append(lean_str(item.data["str"]))
                    continue
                lit_strs.append(var_idx)
                if use_weighted_sub and item.kind == "ref" and self.entries[item.data["target_id"]].local_params:
                    seq_conds.append(self._call_rule(item.data["target_id"], var_idx, remaining_arg))
                else:
                    seq_conds.append(f"({self._compile_gexpr(item, var_idx, cur, used=inner_used)})")
            if not vars_:
                return f"{s_var} = " + " ++ ".join(lit_strs)
            quantified_vars = [f"({v} : String)" for v in vars_]
            prefix_weight = f"{local_var} ≥ {weight + 1} ∧ " if use_weighted_sub and weight is not None else ""
            return prefix_weight + "∃ " + " ".join(quantified_vars) + ", " + " ∧ ".join(seq_conds + [f"{s_var} = " + " ++ ".join(lit_strs)])
        if k == "filter_not_prefix":
            base_prop = self._compile_gexpr(grammar_expr.data["base"], s_var, cur, used=used)
            prefix = grammar_expr.data["prefix_expr"] if "prefix_expr" in grammar_expr.data else lean_str(grammar_expr.data["prefix_lit"])
            return f"({base_prop}) ∧ {s_var}.startsWith {prefix} = false"
        if k == "filter_not_prefix_g":
            base_prop = self._compile_gexpr(grammar_expr.data["base"], s_var, cur, used=used)
            pre = self._alloc_var("leading", used)
            post = self._alloc_var("rest", used | {pre})
            prefix_prop = self._compile_gexpr(grammar_expr.data["prefix"], pre, cur, used=used | {pre, post})
            return f"({base_prop}) ∧ ¬(∃ ({pre} : String) ({post} : String), ({prefix_prop}) ∧ {s_var} = {pre} ++ {post})"
        if k == "filter_first_not":
            base_prop = self._compile_gexpr(grammar_expr.data["base"], s_var, cur, used=used)
            return f"({base_prop}) ∧ {s_var}.toList.head? ≠ some {lean_char(grammar_expr.data['cp'])}"
        if k == "filter_not_preds":
            base_prop = self._compile_gexpr(grammar_expr.data["base"], s_var, cur, used=used)
            negated_props = [f"{self._call_bool_pred(parts, s_var)} = false" for parts in grammar_expr.data["preds"]]
            return f"({base_prop}) ∧ " + " ∧ ".join(negated_props)
        if k == "guard_nonnull":
            param = grammar_expr.data["param"]
            inner = self._compile_gexpr(grammar_expr.data["body"], s_var, cur, local_var=local_var, used=used)
            return f"{param}.isSome = true ∧ ({inner})"
        if k == "guard_ctx_cond":
            param = grammar_expr.data["param"]
            cond = grammar_expr.data["cond"]
            inner = self._compile_gexpr(grammar_expr.data["body"], s_var, cur, local_var=local_var, used=used | {"ctxVal"})
            return f"(∃ ctxVal, {param} = some ctxVal ∧ ({cond}) ∧ ({inner}))"
        if k == "measure_split":
            pre_v = self._alloc_var("before", used)
            post_v = self._alloc_var("after", used | {pre_v})
            min_count = self._alloc_var("count", used | {pre_v, post_v}, sibling_total=2, sibling_idx=1)
            max_count = self._alloc_var("count", used | {pre_v, post_v, min_count}, sibling_total=2, sibling_idx=2)
            pre_call = self._call_rule(grammar_expr.data["pre_id"], pre_v, min_count)
            post_calls = [f"({self._call_rule(post_id, post_v, max_count)})" for post_id in grammar_expr.data["post_ids"]]
            post_disjuncts = " ∨ ".join(post_calls)
            return (
                f"∃ ({pre_v} : String) ({post_v} : String) ({min_count} : Nat) ({max_count} : Nat), "
                f"{min_count} + {max_count} ≤ {grammar_expr.data['max']} ∧ "
                f"(({pre_v} = \"\" ∧ {min_count} = 0) ∨ {pre_call}) ∧ "
                f"(({post_v} = \"\" ∧ {max_count} = 0) ∨ {post_disjuncts}) ∧ "
                f"{s_var} = {pre_v} ++ {lean_str(grammar_expr.data['lit'])} ++ {post_v}"
            )
        if k == "switch":
            default_expr = grammar_expr.data.get("default")
            accumulated = self._compile_gexpr(default_expr, s_var, cur, local_var=local_var, used=used) if default_expr is not None else "False"
            for cond_expr, body_expr in reversed(grammar_expr.data["cases"]):
                body_prop = self._compile_gexpr(body_expr, s_var, cur, local_var=local_var, used=used)
                accumulated = f"(if {cond_expr} then ({body_prop}) else ({accumulated}))"
            return accumulated
        raise CompileError(f"Unsupported GExpr kind {k!r}", source=self.source, line=cur.line)

    def _find_case_lower_function(self, fold_fn_name: str) -> Symbol | None:
        """If a unary String → String (or polymorphic `StringLike S C` `S → S`) lowercase function exists in the same spec as `fold_fn_name`, return it."""
        fold_symbol = self.registry.find_by_type_name(fold_fn_name)
        if fold_symbol is None:
            return None
        for symbol in self.registry.by_lean_name.values():
            if symbol.spec == fold_symbol.spec and symbol.kind == "algorithm" and symbol.elem_fn is not None:
                exp = explicit_params(symbol.params)
                sl_map, _ = extract_text_typeclasses(symbol.params)
                if (
                    len(exp) == 1
                    and exp[0].type == symbol.return_type
                    and (exp[0].type == "String" or exp[0].type in sl_map)
                    and "lower" in symbol.local_name.lower()
                ):
                    return symbol
        return None
