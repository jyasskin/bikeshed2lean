"""Spec-agnostic imperative prose parser (`<ol>`, `<ul>`, `<dl class=switch>`, termination notes -> `Stmt` AST)."""

from __future__ import annotations

from dataclasses import dataclass, field
import re
from typing import Any

from bikeshed.h.tree import Element

from .dom import (
    CompileError,
    Tok,
    clean_whitespace,
    direct_children,
    el_attr,
    el_classes,
    el_line,
    el_raw_text,
    el_text,
    is_ignored,
    tokens_to_str,
    tokenize_inline,
)
from .symbols import Symbol, SymbolRegistry

_WORD_NUMS: dict[str, int] = {"one": 1, "two": 2, "three": 3, "four": 4}
_ORDINAL_IDX: dict[str, int] = {"first": 0, "second": 1, "third": 2, "fourth": 3, "fifth": 4}


@dataclass
class Stmt:
    kind: str
    data: dict[str, Any] = field(default_factory=dict)
    line: int = 0


_TERMINATION_PREFIX_RE = re.compile(r"^(?:Note[:,]\s+)?Termination:\s*", flags=re.I)


def parse_termination_note_el(p_el: Element, line: int, source: str) -> dict[str, Any]:
    """Parse a visible `<p class=note>Termination: ...</p>` or `Note: Termination: ...` element into a measure AST."""
    raw_text = clean_whitespace(el_raw_text(p_el))
    if not _TERMINATION_PREFIX_RE.match(raw_text):
        raise CompileError(f"Expected 'Termination:' note, got: {raw_text}", source=source, line=line)
    body_text = _TERMINATION_PREFIX_RE.sub("", raw_text, count=1).strip()
    vars_in_p = [clean_whitespace(el_raw_text(v)) for v in p_el.iterElements("var")]

    # 1. Lexicographic state-machine measure with explicit state ranks
    lex_match = re.search(
        r"strictly decreases the lexicographic pair\s*\(state rank,\s*remaining (?:code points|bytes|items) in\s+([A-Za-z0-9_]+)\),\s*where the state ranks are:\s*(.+?)\.?\s*$",
        body_text,
        flags=re.I,
    )
    if lex_match:
        seq_var = lex_match.group(1)
        ranks: dict[str, int] = {}
        for entry in lex_match.group(2).split(","):
            entry = entry.strip().rstrip(".")
            if not entry:
                continue
            range_match = re.match(r"^(.+?)\s*=\s*(\d+)$", entry)
            if not range_match:
                raise CompileError(f"Malformed state rank entry {entry!r} in Termination note", source=source, line=line)
            ranks[" ".join(range_match.group(1).lower().split())] = int(range_match.group(2))
        if not ranks:
            raise CompileError("Empty state rank map in Termination note", source=source, line=line)
        return {"kind": "state_machine_lex", "seq": seq_var, "ranks": ranks}

    # 2. Remaining bytes / code points / items / code units in <var>seq</var>
    remaining_match = re.search(
        r"strictly decreases (?:the number of )?remaining (bytes|code points|code units|items) in\s+([A-Za-z0-9_]+)\b",
        body_text,
        flags=re.I,
    )
    if remaining_match:
        unit = remaining_match.group(1).lower()
        kind = {
            "bytes": "remaining_bytes",
            "code points": "remaining_cps",
            "code units": "remaining_cus",
            "items": "remaining_items",
        }[unit]
        return {"kind": kind, "seq": remaining_match.group(2)}

    # 3. Bounded subtraction `N - <var>` (Unicode minus U+2212 or ASCII '-')
    sub_match = re.search(r"strictly decreases\s+(\d+)\s*[\u2212\-]\s*([A-Za-z0-9_]+)\b", body_text, flags=re.I)
    if sub_match:
        return {"kind": "sub", "bound": int(sub_match.group(1)), "var": sub_match.group(2)}

    # 4. Consumer queue length + optional error (`the length of <q> plus 1 if <opt> is non-null`)
    queue_match = re.search(
        r"strictly decreases the length of\s+([A-Za-z0-9_]+)\s+plus\s+1\s+if\s+([A-Za-z0-9_]+)\s+is\s+non-null\b",
        body_text,
        flags=re.I,
    )
    if queue_match:
        return {"kind": "consumer", "queue": queue_match.group(1), "opt": queue_match.group(2)}

    # 5. Difference `length of <seq> - <var>` (or `<seq>'s [code point] length [+ N] - <var>`)
    len_sub_match = re.search(
        r"strictly decreases\s+(?:the\s+(?:code\s+point\s+)?length\s+of\s+([A-Za-z0-9_]+)|([A-Za-z0-9_]+)[\'\u2019]s\s+(?:code\s+point\s+)?length)(?:\s*\+\s*(\d+))?\s*[\u2212\-]\s*([A-Za-z0-9_]+)\b",
        body_text,
        flags=re.I,
    )
    if len_sub_match:
        seq = len_sub_match.group(1) or len_sub_match.group(2)
        extra = int(len_sub_match.group(3)) if len_sub_match.group(3) else 0
        len_ref: Tok | None = None
        tokens = tokenize_inline(p_el, frozenset())
        for token_idx, token in enumerate(tokens):
            if token.kind == "ref" and re.fullmatch(r"(?:code\s+point\s+)?length", token.val.strip(), flags=re.I):
                if (
                    token_idx >= 2
                    and tokens[token_idx - 2].kind == "var"
                    and tokens[token_idx - 2].val == seq
                    and tokens[token_idx - 1].kind == "text"
                    and tokens[token_idx - 1].val.strip() in ("'s", "\u2019s")
                ):
                    len_ref = token
                    break
                if (
                    token_idx + 2 < len(tokens)
                    and tokens[token_idx + 1].kind == "text"
                    and tokens[token_idx + 1].val.strip().lower() == "of"
                    and tokens[token_idx + 2].kind == "var"
                    and tokens[token_idx + 2].val == seq
                ):
                    len_ref = token
                    break
        res: dict[str, Any] = {"kind": "len_sub", "seq": seq, "extra": extra, "var": len_sub_match.group(4)}
        if len_ref is not None:
            res["len_ref"] = len_ref
        return res

    # 6. Direct decreasing variable
    var_match = re.search(r"strictly decreases\s+([A-Za-z0-9_]+)\b", body_text, flags=re.I)
    if var_match and (not vars_in_p or var_match.group(1) in vars_in_p):
        return {"kind": "var", "var": var_match.group(1)}

    raise CompileError(f"Unrecognized Termination note: {raw_text}", source=source, line=line)


class ImperativeParser:
    """Parses Bikeshed `<ol>` / `<ul>` / `<dl class=switch>` steps into `Stmt` AST."""

    def __init__(
        self,
        registry: SymbolRegistry,
        ignored_classes: frozenset[str],
        source: str,
        *,
        active_error_type: str | None = None,
        active_state_type: str | None = None,
        infer_error_enum: bool = False,
    ) -> None:
        self.registry = registry
        self.ignored = ignored_classes
        self.source = source
        self.active_error_type = active_error_type
        self.active_state_type = active_state_type
        self.infer_error_enum = infer_error_enum

    def _is_error_ref(self, token: Tok) -> Symbol | None:
        if token.kind != "ref":
            return None
        symbol = self.registry.resolve_token(token, 0, required=False)
        if symbol is None or not symbol.ctor or not symbol.member_of:
            return None
        if self.active_error_type:
            if symbol.member_of in (self.active_error_type, self.active_error_type.split(".")[-1]):
                return symbol
            return None
        if self.infer_error_enum and symbol.kind == "enum":
            if self.active_state_type and symbol.member_of in (
                self.active_state_type,
                self.active_state_type.split(".")[-1],
            ):
                return None
            parent = self.registry.find_by_type_name(symbol.member_of)
            if parent is not None and parent.id.startswith("sm-enum-"):
                return None
            return symbol
        return None

    def _is_action_ref(self, token: Tok) -> bool:
        if token.kind != "ref":
            return False
        if self._is_error_ref(token) is not None:
            return True
        resolved_label = (token.lt or token.val).lower()
        if resolved_label in ("continue", "break", "append", "appending", "prepend", "prepending", "remove", "empty", "clear", "throw", "assert", "extend", "set", "setting", "push", "pop", "enqueue", "dequeue"):
            return True
        symbol = self.registry.resolve_token(token, 0, required=False)
        if symbol is not None and symbol.kind in ("algorithm", "state-machine"):
            return True
        return False

    def parse_ol(self, ol: Element) -> list[Stmt]:
        stmts: list[Stmt] = []
        for li in direct_children(ol, "li", self.ignored):
            for stmt in self.parse_li(li):
                if stmt.kind == "elif":
                    if not stmts or stmts[-1].kind != "if":
                        raise CompileError(f"Orphan Otherwise-if statement: {stmt}", source=self.source, line=el_line(li))
                    self._attach_else(stmts[-1], [Stmt("if", stmt.data, stmt.line)])
                elif stmt.kind == "else":
                    if not stmts or stmts[-1].kind != "if":
                        raise CompileError(f"Orphan Otherwise statement: {stmt}", source=self.source, line=el_line(li))
                    self._attach_else(stmts[-1], stmt.data["body"])
                else:
                    stmts.append(stmt)
        return stmts

    def _attach_else(self, if_stmt: Stmt, else_body: list[Stmt]) -> None:
        cur = if_stmt
        while cur.data["else"] and len(cur.data["else"]) == 1 and cur.data["else"][0].kind == "if":
            cur = cur.data["else"][0]
        if cur.data["else"]:
            raise CompileError("Duplicate Otherwise branch attached.", source=self.source, line=if_stmt.line)
        cur.data["else"] = else_body

    def _extract_termination(self, container: Element, line: int) -> dict[str, Any] | None:
        for child in container.children:
            if isinstance(child, Element) and child.tag == "p" and "note" in el_classes(child):
                text = clean_whitespace(el_raw_text(child))
                if _TERMINATION_PREFIX_RE.match(text):
                    return parse_termination_note_el(child, el_line(child) or line, self.source)
        return None

    def _split_li_parts(
        self, li: Element
    ) -> tuple[list[Tok], Element | None, Element | None, Element | None, Element | None]:
        p_els = direct_children(li, "p", self.ignored)
        ul_els = direct_children(li, "ul", self.ignored)
        ol_els = direct_children(li, "ol", self.ignored)
        dl_els = direct_children(li, "dl", self.ignored)
        if p_els:
            lead_tokens = tokenize_inline(p_els[0], self.ignored)
            post_p = p_els[1] if len(p_els) > 1 else None
        else:
            lead_tokens = tokenize_inline(li, self.ignored)
            post_p = None
        return lead_tokens, (ul_els[0] if ul_els else None), post_p, (ol_els[0] if ol_els else None), (dl_els[0] if dl_els else None)

    def parse_li(self, li: Element) -> list[Stmt]:
        line = el_line(li)
        lead_tokens, ul, post_p, ol, dl = self._split_li_parts(li)

        # `<dl class=switch>` inside `<li>` (state-machine OR imperative/value-producing switch)
        if dl is not None:
            term = self._extract_termination(li, line) or self._extract_termination(dl, line)
            lead_text = " ".join(token.val.lower() for token in lead_tokens if token.kind == "text")
            if "state machine" in lead_text or "switching on" in lead_text:
                return [self._parse_state_machine_dl(lead_tokens, dl, term, line)]
            after_dl_stmts: list[Stmt] = []
            seen_dl = False
            for child in li.children:
                if not isinstance(child, Element):
                    continue
                if child is dl:
                    seen_dl = True
                    continue
                if seen_dl and child.tag == "p" and not is_ignored(child, self.ignored):
                    after_dl_stmts.extend(self._parse_flat_tokens(tokenize_inline(child, self.ignored), el_line(child) or line))
            return self._parse_general_switch_dl(lead_tokens, dl, after_dl_stmts, line)

        post_stmts: list[Stmt] = []
        if post_p is not None:
            sub_tokens = tokenize_inline(post_p, self.ignored)
            if sub_tokens and sub_tokens[0].kind == "text":
                cleaned = re.sub(r"^then[:,]?(?:\s+|$)", "", sub_tokens[0].val, flags=re.I).strip()
                if cleaned:
                    sub_tokens[0] = Tok("text", cleaned)
                else:
                    sub_tokens.pop(0)
            if sub_tokens and sub_tokens[-1].kind == "text":
                cleaned_end = re.sub(r"(?:,\s*)?\band:\s*$", "", sub_tokens[-1].val, flags=re.I).strip()
                if cleaned_end:
                    sub_tokens[-1] = Tok("text", cleaned_end)
                else:
                    sub_tokens.pop()
            if sub_tokens:
                post_stmts = self.parse_inline_actions(sub_tokens, el_line(post_p) or line)

        if ul is not None:
            lead_text = " ".join(token.val.lower() for token in lead_tokens if token.kind == "text")
            is_elif = lead_text.startswith("otherwise")
            is_all = "all of the following" in lead_text
            cond_tokens_list: list[list[Tok]] = []
            for ul_item in direct_children(ul, "li", self.ignored):
                cond_tokens = tokenize_inline(
                    (direct_children(ul_item, "p", self.ignored)[0] if direct_children(ul_item, "p", self.ignored) else ul_item),
                    self.ignored,
                )
                # Strip trailing list punctuation/connectors (`; or`, `, or`, `; and`, `;`, `,`, `.`)
                while cond_tokens and cond_tokens[-1].kind == "text":
                    cleaned = re.sub(r"(?:[;,]\s*(?:or|and)\s*$|[;,.]\s*$)", "", cond_tokens[-1].val, flags=re.I).strip()
                    if cleaned != cond_tokens[-1].val:
                        if cleaned:
                            cond_tokens[-1] = Tok("text", cleaned)
                            break
                        cond_tokens.pop()
                    else:
                        break
                if cond_tokens:
                    cond_tokens_list.append(cond_tokens)
            cond: Any = ("and" if is_all else "or", [("raw", cond_item) for cond_item in cond_tokens_list])
            # Handle leading condition before `and one of the following is true` / `and all of the following are true`
            leading_and_match = re.search(r"\band\s+(?:one|all)\s+of\s+the\s+following\b", lead_text, flags=re.I)
            if leading_and_match:
                pre_cond = self._strip_prefix_suffix(
                    lead_tokens,
                    r"^(?:otherwise,?\s+)?if(?:\s+|$)",
                    r"\s*\band\s+(?:one|all)\s+of\s+the\s+following.*$",
                )
                if pre_cond:
                    cond = ("and", [("raw", pre_cond), cond])
            if ol is not None:
                body = post_stmts + self.parse_ol(ol)
            elif post_stmts:
                body = post_stmts
            else:
                raise CompileError("Expected body after `<ul>` condition.", source=self.source, line=line)
            return [Stmt("elif" if is_elif else "if", {"cond": cond, "then": body, "else": []}, line)]

        if ol is not None:
            body = post_stmts + self.parse_ol(ol)
            term = self._extract_termination(li, line) or self._extract_termination(ol, line)
            return [self._parse_block_header(lead_tokens, body, line, termination=term)]

        return self._parse_flat_tokens(lead_tokens, line)

    @staticmethod
    def _parse_switch_dt_spec(dt_tokens: list[Tok]) -> dict[str, Any]:
        """Classify a `<dt>` in a general `<dl class=switch>` as `otherwise`, `range`, or `val`."""
        text = " ".join(token.val.lower() for token in dt_tokens if token.kind == "text").strip(" .:")
        if text in ("otherwise", "anything else") and not any(token.kind in ("var", "code", "cp", "byte", "ref") for token in dt_tokens):
            return {"kind": "otherwise"}
        # Range: `<lo> to <hi>[, inclusive]`
        if re.search(r"\bto\b", text):
            lo_tokens: list[Tok] = []
            hi_tokens: list[Tok] = []
            found_to = False
            for token in dt_tokens:
                if not found_to and token.kind == "text":
                    match = re.search(r"\bto\b", token.val, flags=re.I)
                    if match:
                        pre = token.val[: match.start()].strip()
                        post = token.val[match.end() :].strip()
                        if pre:
                            lo_tokens.append(Tok("text", pre))
                        if post:
                            hi_tokens.append(Tok("text", post))
                        found_to = True
                        continue
                if found_to:
                    hi_tokens.append(token)
                else:
                    lo_tokens.append(token)
            if hi_tokens and hi_tokens[-1].kind == "text":
                clause = re.sub(r",?\s*\binclusive\b\.?$", "", hi_tokens[-1].val, flags=re.I).strip()
                hi_tokens = hi_tokens[:-1] + ([Tok("text", clause)] if clause else [])
            if lo_tokens and hi_tokens:
                return {"kind": "range", "lo": lo_tokens, "hi": hi_tokens}
        return {"kind": "val", "toks": dt_tokens}

    @staticmethod
    def _split_assign_dd_vals(dd_tokens: list[Tok], n_vars: int) -> list[list[Tok]]:
        """Split a `<dd>` value expression like `1 and 0xC0` into `n_vars` token lists."""
        if n_vars <= 1:
            return [dd_tokens]
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        pat = re.compile(r"(?:,\s*(?:and(?:\s+|$))?|(?:\s+|^)\band\b(?:\s+|$))", re.I)
        for token in dd_tokens:
            if token.kind != "text":
                cur.append(token)
                continue
            pos = 0
            for match in pat.finditer(token.val):
                pre = token.val[pos : match.start()].strip()
                if pre:
                    cur.append(Tok("text", pre))
                if cur:
                    parts.append(cur)
                    cur = []
                pos = match.end()
            remaining = token.val[pos:].strip()
            if remaining:
                cur.append(Tok("text", remaining))
        if cur:
            parts.append(cur)
        return parts

    def _parse_general_switch_dl(
        self,
        lead_tokens: list[Tok],
        dl: Element,
        after_dl_stmts: list[Stmt],
        line: int,
    ) -> list[Stmt]:
        """Parse imperative or value-producing `<dl class=switch>` inside an algorithm `<li>`."""
        lead_text = " ".join(token.val.lower() for token in lead_tokens if token.kind == "text").strip()
        # 1. Value-producing assignment switch:
        #    `Set <v1> [and <v2>...] based on [the range] <target> [is in]:`
        #    OR `Let <v> be the result of:`
        if (re.match(r"^set\b", lead_text) and "based on" in lead_text) or (
            re.match(r"^let\b", lead_text) and "result of" in lead_text
        ):
            if "based on" in lead_text:
                lhs_tokens, rhs_tokens = self._split_keyword_pair(lead_tokens, "based", line)
                target_tokens = self._strip_prefix_suffix(
                    rhs_tokens,
                    r"^on(?:\s+the\s+range)?(?:\s+|$)",
                    r"(?:(?:\s+|^)is\s+in)?\s*:?\.?$",
                )
            else:
                lhs_tokens, _ = self._split_keyword_pair(lead_tokens, "be", line)
                target_tokens = []
            assign_vars = [token.val for token in lhs_tokens if token.kind == "var"]
            if not assign_vars:
                raise CompileError(f"Expected `<var>`(s) in assignment `<dl class=switch>`: {tokens_to_str(lead_tokens)}", source=self.source, line=line)
            arms: list[dict[str, Any]] = []
            pending_dts: list[dict[str, Any]] = []
            for child in dl.children:
                if not isinstance(child, Element) or is_ignored(child, self.ignored):
                    continue
                if child.tag == "dt":
                    pending_dts.append(self._parse_switch_dt_spec(tokenize_inline(child, self.ignored)))
                elif child.tag == "dd":
                    if not pending_dts:
                        raise CompileError("`<dd>` without `<dt>` in assignment `<dl>`.", source=self.source, line=el_line(child) or line)
                    dd_paragraphs = direct_children(child, "p", self.ignored)
                    dd_tokens = tokenize_inline(dd_paragraphs[0] if dd_paragraphs else child, self.ignored)
                    vals = self._split_assign_dd_vals(dd_tokens, len(assign_vars))
                    if len(vals) != len(assign_vars):
                        raise CompileError(
                            f"Expected {len(assign_vars)} value(s) in `<dd>`, got {len(vals)}: {tokens_to_str(dd_tokens)}",
                            source=self.source,
                            line=el_line(child) or line,
                        )
                    arms.append({"dts": list(pending_dts), "vals": vals, "line": el_line(child) or line})
                    pending_dts.clear()
            if not arms:
                raise CompileError("Empty assignment `<dl class=switch>`.", source=self.source, line=line)
            return [
                Stmt(
                    "switch_assign",
                    {"vars": assign_vars, "target": target_tokens or None, "arms": arms},
                    line,
                )
            ] + after_dl_stmts

        # 2. Imperative switch: `[Otherwise,] [if <cond>,] (switch on | based on) <target> ...:`
        switch_match = re.search(r"\b(?:switch\s+on|based\s+on)\b", lead_text)
        if not switch_match:
            raise CompileError(f"Unrecognized `<dl>` inside algorithm step: {tokens_to_str(lead_tokens)}", source=self.source, line=line)

        is_elif = bool(re.match(r"^otherwise\b", lead_text))
        guard_tokens: list[Tok] = []
        switch_target_tokens: list[Tok] = []
        found_sw = False
        switch_pattern = re.compile(r",?\s*\b(?:switch\s+on|based\s+on)\b\s*", re.I)
        for token in lead_tokens:
            if not found_sw and token.kind == "text":
                match = switch_pattern.search(token.val)
                if match:
                    pre = token.val[: match.start()].strip().rstrip(",").strip()
                    post = token.val[match.end() :].strip()
                    if pre:
                        guard_tokens.append(Tok("text", pre))
                    if post:
                        switch_target_tokens.append(Tok("text", post))
                    found_sw = True
                    continue
            if found_sw:
                switch_target_tokens.append(token)
            else:
                guard_tokens.append(token)

        # Strip trailing `and run the associated steps:` / `:` from `sw_target_toks`
        if switch_target_tokens and switch_target_tokens[-1].kind == "text":
            clause = re.sub(r"(?:,?\s*\band\s+run\b.*)?\s*:?\.?$", "", switch_target_tokens[-1].val, flags=re.I).strip()
            switch_target_tokens = switch_target_tokens[:-1] + ([Tok("text", clause)] if clause else [])

        arms = []
        pending_dts = []
        for child in dl.children:
            if not isinstance(child, Element) or is_ignored(child, self.ignored):
                continue
            if child.tag == "dt":
                pending_dts.append(self._parse_switch_dt_spec(tokenize_inline(child, self.ignored)))
            elif child.tag == "dd":
                if not pending_dts:
                    raise CompileError("`<dd>` without `<dt>` in `<dl class=switch>`.", source=self.source, line=el_line(child) or line)
                dd_ol = direct_children(child, "ol", self.ignored)
                if dd_ol:
                    body = self.parse_ol(dd_ol[0])
                else:
                    dd_paragraphs = direct_children(child, "p", self.ignored)
                    body = []
                    for param in dd_paragraphs:
                        body.extend(self._parse_flat_tokens(tokenize_inline(param, self.ignored), el_line(param) or line))
                    if not body:
                        body = self._parse_flat_tokens(tokenize_inline(child, self.ignored), el_line(child) or line)
                arms.append({"dts": list(pending_dts), "body": body, "line": el_line(child) or line})
                pending_dts.clear()
        if not arms:
            raise CompileError("Empty `<dl class=switch>`.", source=self.source, line=line)

        switch_stmt = Stmt("switch", {"target": switch_target_tokens, "arms": arms}, line)
        # Check optional leading `If <cond>` / `Otherwise, if <cond>` guard
        guard_text = " ".join(token.val.lower() for token in guard_tokens if token.kind == "text").strip()
        if re.match(r"^(?:otherwise,?\s+)?if\b", guard_text):
            cond_tokens = self._strip_prefix_suffix(guard_tokens, r"^(?:otherwise,?\s+)?if(?:\s+|$)", r",?$")
            return [Stmt("elif" if is_elif else "if", {"cond": ("raw", cond_tokens), "then": [switch_stmt] + after_dl_stmts, "else": []}, line)]
        if is_elif:
            return [Stmt("else", {"body": [switch_stmt] + after_dl_stmts}, line)]
        return [switch_stmt] + after_dl_stmts

    def _parse_state_machine_dl(
        self,
        lead_tokens: list[Tok],
        dl: Element,
        termination: dict[str, Any] | None,
        line: int,
    ) -> Stmt:
        """Parse `<dl class=switch>` state-machine transitions, supporting multiple `<dt>`s sharing a `<dd>`."""
        # Extract state variable name from `switching on <var>state</var>`
        vars_in_lead = [token.val for token in lead_tokens if token.kind == "var"]
        state_var = vars_in_lead[0] if vars_in_lead else "state"

        cases: list[dict[str, Any]] = []
        pending_dts: list[Element] = []
        for child in dl.children:
            if not isinstance(child, Element) or is_ignored(child, self.ignored):
                continue
            if child.tag == "dt":
                pending_dts.append(child)
            elif child.tag == "dd":
                if not pending_dts:
                    raise CompileError("`<dd>` without preceding `<dt>` in state-machine `<dl>`.", source=self.source, line=el_line(child) or line)
                dd_ol = direct_children(child, "ol", self.ignored)
                if dd_ol:
                    body = self.parse_ol(dd_ol[0])
                else:
                    dd_paragraphs = direct_children(child, "p", self.ignored)
                    body = []
                    for param in dd_paragraphs:
                        body.extend(self._parse_flat_tokens(tokenize_inline(param, self.ignored), el_line(param) or line))
                    if not body:
                        body = self._parse_flat_tokens(tokenize_inline(child, self.ignored), el_line(child) or line)
                cases.append({"dts": list(pending_dts), "body": body, "line": el_line(child) or line})
                pending_dts.clear()
        if not cases:
            raise CompileError("Empty state-machine `<dl>`.", source=self.source, line=line)
        return Stmt(
            "state_machine",
            {
                "lead_toks": lead_tokens,
                "state_var": state_var,
                "cases": cases,
                "termination": termination,
                "dl_el": dl,
            },
            line,
        )

    @staticmethod
    def _has_keyword_prefix(s: str, keyword: str) -> bool:
        return bool(re.match(rf"^{re.escape(keyword)}(?:\b|$)", s))

    @staticmethod
    def _leading_text(tokens: list[Tok]) -> str:
        return tokens[0].val.strip() if tokens and tokens[0].kind == "text" else ""

    @staticmethod
    def _strip_prefix_suffix(tokens: list[Tok], pre_re: str, suf_re: str) -> list[Tok]:
        out = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
        if out and out[0].kind == "text":
            out[0].val = re.sub(pre_re, "", out[0].val, flags=re.I).strip()
            if not out[0].val:
                out.pop(0)
        if out and out[-1].kind == "text":
            out[-1].val = re.sub(suf_re, "", out[-1].val, flags=re.I).strip()
            if not out[-1].val:
                out.pop()
        return out

    def _parse_block_header(
        self,
        tokens: list[Tok],
        body: list[Stmt],
        line: int,
        termination: dict[str, Any] | None = None,
    ) -> Stmt:
        s = self._leading_text(tokens).lower()
        if re.match(r"^otherwise,?\s+if(?:\s|$)", s):
            cond_tokens, pre = self._split_header_cond(tokens, True, line)
            return Stmt("elif", {"cond": ("raw", cond_tokens), "then": pre + body, "else": []}, line)
        if self._has_keyword_prefix(s, "otherwise"):
            return Stmt("else", {"body": body}, line)
        if self._has_keyword_prefix(s, "if"):
            cond_tokens, pre = self._split_header_cond(tokens, False, line)
            return Stmt("if", {"cond": ("raw", cond_tokens), "then": pre + body, "else": []}, line)
        if self._has_keyword_prefix(s, "while") or (tokens and tokens[0].kind == "ref" and (tokens[0].lt or tokens[0].val).lower() == "while"):
            if tokens[0].kind == "ref":
                cond_tokens = self._strip_prefix_suffix(tokens[1:], r"^", r":\s*$")
            else:
                cond_tokens = self._strip_prefix_suffix(tokens, r"^while(?:\s+|$)", r":\s*$")
            return Stmt("while", {"cond": ("raw", cond_tokens), "body": body, "termination": termination}, line)
        flat = " ".join(token.val.lower() for token in tokens[:3] if token.kind in ("text", "ref"))
        if flat.startswith("for each"):
            vars_, seq_tokens = self._parse_foreach_header(tokens, line)
            if len(vars_) == 2:
                return Stmt("foreach_map", {"key_var": vars_[0], "val_var": vars_[1], "seq": seq_tokens, "body": body, "termination": termination}, line)
            return Stmt("foreach", {"var": vars_[0], "seq": seq_tokens, "body": body, "termination": termination}, line)
        raise CompileError(f"Unrecognized block header: {tokens_to_str(tokens)}", source=self.source, line=line)

    def _split_header_cond(self, tokens: list[Tok], is_otherwise_if: bool, line: int) -> tuple[list[Tok], list[Stmt]]:
        stripped = self._strip_prefix_suffix(
            tokens,
            r"^otherwise,?\s+if(?:\s+|$)" if is_otherwise_if else r"^if(?:\s+|$)",
            r":\s*$",
        )
        if stripped and stripped[-1].kind == "text" and re.search(r"\band\s+then$", stripped[-1].val, flags=re.I):
            for idx, token in enumerate(stripped):
                if token.kind == "text":
                    match = re.search(r",\s*then\b", token.val, flags=re.I)
                    if match:
                        pre = token.val[: match.start()].strip()
                        after = token.val[match.end() :].strip()
                        cond = stripped[:idx] + ([Tok("text", pre)] if pre else [])
                        remaining = ([Tok("text", after)] if after else []) + stripped[idx + 1 :]
                        if remaining and remaining[-1].kind == "text":
                            remaining[-1] = Tok("text", re.sub(r"\band\s+then$", "", remaining[-1].val, flags=re.I).strip())
                            if not remaining[-1].val:
                                remaining.pop()
                        return cond, (self.parse_inline_actions(remaining, line) if remaining else [])
        if stripped and stripped[-1].kind == "text" and re.search(r",?\s*\bthen$", stripped[-1].val, flags=re.I):
            pre_text = re.sub(r",?\s*\bthen$", "", stripped[-1].val, flags=re.I).strip()
            cond = stripped[:-1] + ([Tok("text", pre_text)] if pre_text else [])
            return cond, []
        return stripped, []

    def _parse_foreach_header(self, tokens: list[Tok], line: int) -> tuple[list[str], list[Tok]]:
        out = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
        if out and out[0].kind == "ref" and (out[0].lt or out[0].val).lower() in ("for each", "iterate"):
            out.pop(0)
        elif out and out[0].kind == "text":
            out[0].val = re.sub(r"^for\s+each(?:\s+(?:byte|code\s+point|item|entry))?(?:\s+|$)", "", out[0].val, flags=re.I).strip()
            if not out[0].val:
                out.pop(0)
        if out and out[0].kind == "text" and out[0].val.lower() in ("byte", "code point", "item", "entry"):
            out.pop(0)
        if out and out[0].kind == "ref" and len(out) >= 2 and out[1].kind == "var":
            out.pop(0)
        if not out or out[0].kind != "var":
            raise CompileError(f"Expected loop `<var>` in For each: {tokens_to_str(tokens)}", source=self.source, line=line)
        var1 = out[0].val
        rest = out[1:]
        vars_ = [var1]
        # Map iteration: `For each <var>k</var> → <var>v</var> of <map>`
        if len(rest) >= 2 and rest[0].kind == "text" and "→" in rest[0].val and rest[1].kind == "var":
            vars_.append(rest[1].val)
            rest = rest[2:]
        if rest and rest[0].kind == "text":
            rest[0] = Tok("text", re.sub(r"^(?:of|in)(?:\s+|$)", "", rest[0].val, flags=re.I).strip())
            if not rest[0].val:
                rest.pop(0)
        if rest and rest[-1].kind == "text":
            rest[-1] = Tok("text", re.sub(r":\s*$", "", rest[-1].val).strip())
            if not rest[-1].val:
                rest.pop()
        return vars_, rest

    def _parse_flat_tokens(self, tokens: list[Tok], line: int) -> list[Stmt]:
        if not tokens:
            return []
        # Strip trailing editorial parenthetical sentence after a period (e.g. `. (Do nothing with those bytes.)`)
        if tokens[-1].kind == "text" and re.search(r"\.\s*\([^()]*\)\s*$", tokens[-1].val):
            cleaned_tail = re.sub(r"\.\s*\([^()]*\)\s*$", ".", tokens[-1].val).strip()
            tokens = tokens[:-1] + ([Tok("text", cleaned_tail)] if cleaned_tail else [])
            if not tokens:
                return []
        if tokens[0].kind == "ref" and (tokens[0].lt or tokens[0].val).lower() == "assert":
            body = tokens[1:]
            if body and body[0].kind == "text":
                first_token = re.sub(r"^:\s*", "", body[0].val).strip()
                body = ([Tok("text", first_token)] if first_token else []) + body[1:]
            if body and body[-1].kind == "text":
                last_token = re.sub(r"\.\s*$", "", body[-1].val).strip()
                body = body[:-1] + ([Tok("text", last_token)] if last_token else [])
            return [Stmt("assert", {"toks": body}, line)]
        s = self._leading_text(tokens).lower()
        if s.startswith("assert:"):
            body = self._strip_prefix_suffix(tokens, r"^assert:\s*", r"\.\s*$")
            return [Stmt("assert", {"toks": body}, line)]

        # Inline `For each <v> of <seq>: <action>` or `For each <v> of <seq>, <action>`
        flat = " ".join(token.val.lower() for token in tokens[:3] if token.kind in ("text", "ref"))
        if flat.startswith("for each"):
            # Split at `:` or `, <action>`
            for idx, token in enumerate(tokens):
                if token.kind == "text" and ":" in token.val:
                    pre, post = token.val.split(":", 1)
                    header = tokens[:idx] + ([Tok("text", pre.strip())] if pre.strip() else [])
                    action = ([Tok("text", post.strip())] if post.strip() else []) + tokens[idx + 1 :]
                    vars_, seq_tokens = self._parse_foreach_header(header, line)
                    body = self._parse_flat_tokens(action, line)
                    if len(vars_) == 2:
                        return [Stmt("foreach_map", {"key_var": vars_[0], "val_var": vars_[1], "seq": seq_tokens, "body": body, "termination": None}, line)]
                    return [Stmt("foreach", {"var": vars_[0], "seq": seq_tokens, "body": body, "termination": None}, line)]
            for idx, token in enumerate(tokens):
                if token.kind == "text" and "," in token.val and idx >= 1:
                    match = re.search(r",\s*", token.val)
                    assert match is not None
                    pre = token.val[: match.start()].strip()
                    post = token.val[match.end() :].strip()
                    if post or (idx + 1 < len(tokens) and self._is_action_ref(tokens[idx + 1])):
                        header = tokens[:idx] + ([Tok("text", pre)] if pre else [])
                        action = ([Tok("text", post)] if post else []) + tokens[idx + 1 :]
                        vars_, seq_tokens = self._parse_foreach_header(header, line)
                        body = self._parse_flat_tokens(action, line)
                        if len(vars_) == 2:
                            return [Stmt("foreach_map", {"key_var": vars_[0], "val_var": vars_[1], "seq": seq_tokens, "body": body, "termination": None}, line)]
                        return [Stmt("foreach", {"var": vars_[0], "seq": seq_tokens, "body": body, "termination": None}, line)]

        # Reversed conditional: `Return <expr> if <cond>[; otherwise <expr2>].`
        if self._has_keyword_prefix(s, "return"):
            rev = self._try_parse_return_if(tokens, line)
            if rev is not None:
                return rev

        if re.match(r"^otherwise,?\s+if(?:\s|$)", s):
            cond_tokens, actions_tokens = self._split_inline_cond(tokens, True, line)
            return [Stmt("elif", {"cond": ("raw", cond_tokens), "then": self.parse_inline_actions(actions_tokens, line), "else": []}, line)]
        if self._has_keyword_prefix(s, "otherwise"):
            body_tokens = self._strip_prefix_suffix(tokens, r"^otherwise,?(?:\s+|$)", r"\.\s*$")
            return [Stmt("else", {"body": self.parse_inline_actions(body_tokens, line)}, line)]
        if self._has_keyword_prefix(s, "if"):
            cond_tokens, actions_tokens = self._split_inline_cond(tokens, False, line)
            return [Stmt("if", {"cond": ("raw", cond_tokens), "then": self.parse_inline_actions(actions_tokens, line), "else": []}, line)]
        return self.parse_inline_actions(tokens, line)

    def _try_parse_return_if(self, tokens: list[Tok], line: int) -> list[Stmt] | None:
        """Handle `Return <e1> if <cond>[; otherwise <e2>].`"""
        rest = self._strip_prefix_suffix(tokens, r"^return(?:\s+|$)", r"\.\s*$")
        # Look for `if` after the return value (not inside `if given`)
        for idx, token in enumerate(rest):
            if token.kind != "text":
                continue
            match = re.search(r"(?:^|\s+)\bif(?:\s+|$)", token.val, flags=re.I)
            if not match:
                continue
            pre_text = token.val[: match.start()].strip()
            post_text = token.val[match.end() :].strip()
            val_tokens = rest[:idx] + ([Tok("text", pre_text)] if pre_text else [])
            cond_and_else = ([Tok("text", post_text)] if post_text else []) + rest[idx + 1 :]
            if not val_tokens or not cond_and_else:
                continue
            # Check for `; otherwise <e2>`
            else_stmts: list[Stmt] = []
            cond_tokens = cond_and_else
            for j, cond_text in enumerate(cond_and_else):
                if cond_text.kind == "text":
                    otherwise_match = re.search(r";\s*otherwise,?(?:\s+|$)", cond_text.val, flags=re.I)
                    if otherwise_match:
                        cond_prefix = cond_text.val[: otherwise_match.start()].strip()
                        epost = cond_text.val[otherwise_match.end() :].strip()
                        cond_tokens = cond_and_else[:j] + ([Tok("text", cond_prefix)] if cond_prefix else [])
                        expr_tokens = ([Tok("text", epost)] if epost else []) + cond_and_else[j + 1 :]
                        if expr_tokens and expr_tokens[0].kind == "text" and re.match(r"^return\b", expr_tokens[0].val, flags=re.I):
                            else_stmts = self.parse_inline_actions(expr_tokens, line)
                        else:
                            else_stmts = [Stmt("return", {"expr": expr_tokens}, line)]
                        break
            then_stmt = Stmt("return_failure", {}, line) if (len(val_tokens) == 1 and val_tokens[0].val.lower() == "failure") else Stmt("return", {"expr": val_tokens}, line)
            return [Stmt("if", {"cond": ("raw", cond_tokens), "then": [then_stmt], "else": else_stmts}, line)]
        return None

    def _split_inline_cond(self, tokens: list[Tok], is_otherwise_if: bool, line: int) -> tuple[list[Tok], list[Tok]]:
        stripped = self._strip_prefix_suffix(
            tokens,
            r"^otherwise,?\s+if(?:\s+|$)" if is_otherwise_if else r"^if(?:\s+|$)",
            r"\.\s*$",
        )
        for idx, token in enumerate(stripped):
            if token.kind == "text":
                then_match = re.search(r",\s*then,?(?:\s+|$)", token.val, flags=re.I)
                if then_match:
                    pre = token.val[: then_match.start()].strip()
                    post = token.val[then_match.end() :].strip()
                    cond = stripped[:idx] + ([Tok("text", pre)] if pre else [])
                    action = ([Tok("text", post)] if post else []) + stripped[idx + 1 :]
                    return cond, action

        cond_act_re = re.compile(
            r"^(?:set|let|append|prepend|increase|decrease|increment|advance|remove|empty|clear|return|continue|break|start\s+over|skip|replace|swap|throw|run|do\s+nothing)\b",
            re.I,
        )
        for idx, token in enumerate(stripped):
            if token.kind == "text" and "," in token.val:
                for match in re.finditer(r",\s*", token.val):
                    after = token.val[match.end() :].lstrip()
                    is_action = bool(cond_act_re.match(after))
                    if not after and idx + 1 < len(stripped) and self._is_action_ref(stripped[idx + 1]):
                        is_action = True
                    if not is_action:
                        continue
                    pre = token.val[: match.start()].strip()
                    cond = stripped[:idx] + ([Tok("text", pre)] if pre else [])
                    action = ([Tok("text", after)] if after else []) + stripped[idx + 1 :]
                    return cond, action
        raise CompileError(f"Could not split condition/action in: {tokens_to_str(tokens)}", source=self.source, line=line)

    def parse_inline_actions(self, tokens: list[Tok], line: int) -> list[Stmt]:
        stmts: list[Stmt] = []
        for chunk in self._split_action_chunks(tokens):
            stmts.extend(self._parse_single_action(chunk, line))
        return stmts

    def _split_action_chunks(self, tokens: list[Tok]) -> list[list[Tok]]:
        tokens = [Tok(token.kind, token.val, dict(token.meta)) for token in tokens]
        if tokens and tokens[-1].kind == "text":
            tokens[-1].val = tokens[-1].val.rstrip(".").strip()
            if not tokens[-1].val:
                tokens.pop()
        if not tokens:
            return []

        action_start_re = re.compile(
            r"^(?:set|let|append|prepend|increase|decrease|increment|advance|remove|empty|clear|return|continue|break|start\s+over|skip|replace|swap|throw|run|do\s+nothing)\b",
            re.I,
        )
        chunks: list[list[Tok]] = []
        cur: list[Tok] = []
        for idx, token in enumerate(tokens):
            if token.kind != "text":
                cur.append(token)
                continue
            pos = 0
            chunk_start = 0
            text = token.val
            sep_pat = r",\s*(?:and\s+then,?(?:\s+|$)|and(?:\s+|$))?|\s+and\s+then,?(?:\s+|$)|\s+and(?:\s+|$)"
            if idx > 0 and tokens[idx - 1].kind != "text":
                sep_pat += r"|^and\s+then,?(?:\s+|$)|^and(?:\s+|$)"
            while pos < len(text):
                match = re.search(
                    sep_pat if pos == 0 else r",\s*(?:and\s+then,?(?:\s+|$)|and(?:\s+|$))?|\s+and\s+then,?(?:\s+|$)|\s+and(?:\s+|$)",
                    text[pos:],
                    flags=re.I,
                )
                if not match:
                    break
                abs_start = pos + match.start()
                abs_end = pos + match.end()
                before = text[chunk_start:abs_start].strip()
                after = text[abs_end:].strip()
                is_sep = False
                if action_start_re.match(after):
                    is_sep = True
                elif not after and idx + 1 < len(tokens) and self._is_action_ref(tokens[idx + 1]):
                    is_sep = True
                if is_sep and not after and idx + 1 < len(tokens) and tokens[idx + 1].kind == "ref":
                    # Do NOT split at `, <participial-modifier-ref>` (e.g. `, lowercased`, `, decoded`, `, serialized`)
                    sep_text = text[abs_start:abs_end].strip().lower()
                    ref_val = tokens[idx + 1].val.strip().lower()
                    if sep_text == "," and ref_val.endswith(("ed", "ing")):
                        is_sep = False
                if ";" in text[chunk_start:abs_start] or ";" in after:
                    is_sep = False
                if is_sep and re.match(r"^then\b", after, flags=re.I):
                    after_no_then = re.sub(r"^then(?:\s+|$)", "", after, flags=re.I)
                    is_sep = bool(action_start_re.match(after_no_then))
                if re.match(r"^append\s+the\s+result\s+to\b", after, flags=re.I):
                    is_sep = False
                if re.search(r"\b(?:let|increase|decrease|advance|append|prepend|set)\b", before, flags=re.I) and not re.search(
                    r"\b(?:be|by|to)\b", before, flags=re.I
                ):
                    is_sep = False
                cur_lead_text = ""
                if cur:
                    if cur[0].kind == "text":
                        cur_lead_text = cur[0].val.strip().lower()
                    elif cur[0].kind == "ref":
                        cur_lead_text = (cur[0].lt or cur[0].val).strip().lower()
                if cur_lead_text and re.match(r"^(?:let|increase|decrease|advance|append|prepend|set)\b", cur_lead_text):
                    flat_cur = " ".join(x.val.lower() for x in cur if x.kind in ("text", "ref")) + " " + before.lower()
                    if (
                        (re.match(r"^let\b", cur_lead_text) and not re.search(r"\bbe\b", flat_cur))
                        or (re.match(r"^(?:increase|decrease|advance)\b", cur_lead_text) and not re.search(r"\bby\b", flat_cur))
                        or (re.match(r"^(?:append|prepend|set)\b", cur_lead_text) and not re.search(r"\bto\b", flat_cur))
                    ):
                        is_sep = False
                if re.match(r"^followed\s+by\b", after, flags=re.I):
                    is_sep = False
                if cur_lead_text.startswith("append"):
                    flat_cur = " ".join(x.val.lower() for x in cur if x.kind == "text") + " " + before.lower()
                    if "followed by" in flat_cur and not re.search(r"\bto\b", after.lower()):
                        is_sep = False

                if is_sep:
                    if before:
                        cur.append(Tok("text", before))
                    if cur:
                        chunks.append(cur)
                        cur = []
                    chunk_start = abs_end
                pos = abs_end
            remaining = text[chunk_start:].strip()
            if remaining:
                cur.append(Tok("text", remaining))
        if cur:
            chunks.append(cur)
        return [char for char in chunks if char]

    def _parse_single_action(self, tokens: list[Tok], line: int) -> list[Stmt]:
        if not tokens:
            return []
        if tokens[0].kind == "ref":
            err_symbol = self._is_error_ref(tokens[0])
            if err_symbol is not None:
                return [Stmt("record_error", {"ctor": err_symbol.ctor, "sym": err_symbol}, line)]
            resolved_label = (tokens[0].lt or tokens[0].val).lower()
            if resolved_label == "continue":
                return [Stmt("continue", {}, line)]
            if resolved_label == "break":
                return [Stmt("break", {}, line)]
            if resolved_label == "throw":
                return [Stmt("throw", {"toks": tokens[1:]}, line)]
            if resolved_label in ("append", "appending"):
                resolved_symbol = self.registry.resolve_token(tokens[0], line, required=False)
                return [self._parse_append_stmt(tokens[1:], line, symbol=resolved_symbol)]
            if resolved_label in ("prepend", "prepending"):
                resolved_symbol = self.registry.resolve_token(tokens[0], line, required=False)
                return [self._parse_prepend_stmt(tokens[1:], line, symbol=resolved_symbol)]
            if resolved_label == "remove":
                resolved_symbol = self.registry.resolve_token(tokens[0], line, required=False)
                return [self._parse_remove_stmt(tokens[1:], line, symbol=resolved_symbol)]
            if resolved_label in ("empty", "clear"):
                return [Stmt("empty_list", {"target": tokens[1:]}, line)]
            if resolved_label == "set":
                return self._parse_set_stmt(tokens[1:], line, already_stripped=True)
            ref_symbol = self.registry.resolve_token(tokens[0], line, required=False)
            if ref_symbol is not None and ref_symbol.kind in ("algorithm", "state-machine"):
                # Check `<call> and append the result to <target>`
                for idx, token in enumerate(tokens):
                    if token.kind == "text":
                        match = re.search(r",?\s*\band\s+append\s+the\s+result\s+to\b", token.val, flags=re.I)
                        if match:
                            pre = token.val[: match.start()].strip()
                            post = token.val[match.end() :].strip()
                            call_tokens = tokens[:idx] + ([Tok("text", pre)] if pre else [])
                            target_tokens = ([Tok("text", post)] if post else []) + tokens[idx + 1 :]
                            return [Stmt("append", {"expr": call_tokens, "target": target_tokens}, line)]
                return [Stmt("call_stmt", {"sym": ref_symbol, "toks": tokens}, line)]

        head = self._leading_text(tokens).lower()
        if head in ("do nothing", "nothing"):
            return []
        if head == "break":
            return [Stmt("break", {}, line)]
        if head == "continue":
            return [Stmt("continue", {}, line)]
        if self._has_keyword_prefix(head, "let"):
            return [self._parse_let_stmt(tokens, line)]
        if self._has_keyword_prefix(head, "set"):
            return self._parse_set_stmt(tokens, line)
        if self._has_keyword_prefix(head, "append"):
            return [self._parse_append_stmt(self._strip_prefix_suffix(tokens, r"^append(?:\s+|$)", r"$"), line)]
        if self._has_keyword_prefix(head, "prepend"):
            return [self._parse_prepend_stmt(self._strip_prefix_suffix(tokens, r"^prepend(?:\s+|$)", r"$"), line)]
        if self._has_keyword_prefix(head, "increase") or self._has_keyword_prefix(head, "increment") or self._has_keyword_prefix(head, "advance"):
            return self._parse_inc_dec_stmt(tokens, True, line)
        if self._has_keyword_prefix(head, "decrease") or self._has_keyword_prefix(head, "decrement"):
            return self._parse_inc_dec_stmt(tokens, False, line)
        if self._has_keyword_prefix(head, "remove"):
            return [self._parse_remove_stmt(self._strip_prefix_suffix(tokens, r"^remove(?:\s+|$)", r"$"), line)]
        if self._has_keyword_prefix(head, "empty") or self._has_keyword_prefix(head, "clear"):
            return [Stmt("empty_list", {"target": self._strip_prefix_suffix(tokens, r"^(?:empty|clear)(?:\s+|$)", r"$")}, line)]
        if self._has_keyword_prefix(head, "swap"):
            return [self._parse_swap_stmt(tokens, line)]
        replace_ord_match = re.match(r"^replace\s+the\s+(first|second|third|fourth|fifth)\s+(?:code\s+point|byte|item)\s+in\b", head)
        if replace_ord_match:
            idx_val = _ORDINAL_IDX[replace_ord_match.group(1)]
            rest = self._strip_prefix_suffix(
                tokens,
                r"^replace\s+the\s+(?:first|second|third|fourth|fifth)\s+(?:code\s+point|byte|item)\s+in(?:\s+|$)",
                r"$",
            )
            target_part, val_part = self._split_keyword_pair(rest, "with", line)
            var_target = [token.val for token in target_part if token.kind == "var"]
            if not var_target:
                raise CompileError(f"Expected `<var>` in ordinal Replace: {tokens_to_str(rest)}", source=self.source, line=line)
            return [Stmt("replace_at", {"target": var_target[0], "index": idx_val, "val": val_part}, line)]
        if head.startswith("skip the next"):
            num_match = re.search(r"skip\s+the\s+next\s+(one|two|three|four|\d+)\s+(?:bytes?|code\s+points?|items?)", head)
            raw_n = num_match.group(1) if num_match else "1"
            n = _WORD_NUMS[raw_n] if raw_n in _WORD_NUMS else int(raw_n)
            return [Stmt("skip_items", {"n": n}, line)]
        if head.startswith("start over"):
            return [Stmt("start_over", {}, line)]
        if head.startswith("return failure"):
            return [Stmt("return_failure", {}, line)]
        if head == "return" and len(tokens) == 1:
            return [Stmt("return", {"expr": None}, line)]
        if self._has_keyword_prefix(head, "return"):
            expr_tokens = self._strip_prefix_suffix(tokens, r"^return(?:\s+|$)", r"$")
            if len(expr_tokens) == 1 and expr_tokens[0].kind == "ref" and (expr_tokens[0].lt or expr_tokens[0].val).lower() == "failure":
                return [Stmt("return_failure", {}, line)]
            return [Stmt("return", {"expr": expr_tokens or None}, line)]
        if self._has_keyword_prefix(head, "throw"):
            return [Stmt("throw", {"toks": tokens[1:]}, line)]
        if self._has_keyword_prefix(head, "then"):
            return self.parse_inline_actions(self._strip_prefix_suffix(tokens, r"^then(?:\s+|$)", r"$"), line)
        if self._has_keyword_prefix(head, "run"):
            # `Run <algo-ref> with ...`
            rest = self._strip_prefix_suffix(tokens, r"^run(?:\s+the)?(?:\s+|$)", r"$")
            for token in rest:
                if token.kind == "ref":
                    ref_symbol = self.registry.resolve_token(token, line, required=False)
                    if ref_symbol is not None and ref_symbol.kind in ("algorithm", "state-machine"):
                        return [Stmt("call_stmt", {"sym": ref_symbol, "toks": rest}, line)]

        # Check for an embedded error constructor ref (e.g. `<a>bad-token</a> <a>error</a>`)
        for token in tokens:
            err_symbol = self._is_error_ref(token)
            if err_symbol is not None:
                return [Stmt("record_error", {"ctor": err_symbol.ctor, "sym": err_symbol}, line)]

        raise CompileError(f"Unrecognized imperative statement: {tokens_to_str(tokens)}", source=self.source, line=line)

    def _split_keyword_pair(self, tokens: list[Tok], keyword: str, line: int, *, reverse: bool = False) -> tuple[list[Tok], list[Tok]]:
        indices = range(len(tokens) - 1, -1, -1) if reverse else range(len(tokens))
        pat = re.compile(rf"\b{re.escape(keyword)}\b", re.I)
        for idx in indices:
            token = tokens[idx]
            if token.kind == "text":
                matches = list(pat.finditer(token.val))
                if matches:
                    match = matches[-1] if reverse else matches[0]
                    lhs_tail = token.val[: match.start()].strip()
                    rhs_head = token.val[match.end() :].strip()
                    lhs = tokens[:idx] + ([Tok("text", lhs_tail)] if lhs_tail else [])
                    rhs = ([Tok("text", rhs_head)] if rhs_head else []) + tokens[idx + 1 :]
                    return lhs, rhs
        raise CompileError(f"Missing keyword '{keyword}' in: {tokens_to_str(tokens)}", source=self.source, line=line)

    def _parse_let_stmt(self, tokens: list[Tok], line: int) -> Stmt:
        rest = self._strip_prefix_suffix(tokens, r"^let(?:\s+|$)", r"$")
        lhs, rhs = self._split_keyword_pair(rest, "be", line)
        vars_ = [(token.val, token.meta.get("data-lean-type")) for token in lhs if token.kind == "var"]
        if not vars_:
            raise CompileError(f"No `<var>` on LHS of Let: {tokens_to_str(tokens)}", source=self.source, line=line)
        return Stmt("let", {"vars": [v for v, _ in vars_], "var_types": {v: lean_type for v, lean_type in vars_ if lean_type}, "expr": rhs}, line)

    def _parse_set_stmt(self, tokens: list[Tok], line: int, *, already_stripped: bool = False) -> list[Stmt]:
        rest = tokens if already_stripped else self._strip_prefix_suffix(tokens, r"^set(?:\s+|$)", r"$")
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        for idx, token in enumerate(rest):
            if token.kind == "text" and ";" not in token.val:
                match = re.search(r"(?:,\s*(?:and(?:\s+|$))?|(?:\s+|^)and(?:\s+|$))$", token.val, flags=re.I)
                cur_has_to = any(x.kind == "text" and re.search(r"\bto\b", x.val, flags=re.I) for x in cur) or bool(
                    match and re.search(r"\bto\b", token.val[: match.start()], flags=re.I)
                )
                if match and cur_has_to and idx + 1 < len(rest) and rest[idx + 1].kind in ("var", "ref"):
                    has_to = False
                    for j in range(idx + 2, len(rest)):
                        if rest[j].kind == "text":
                            if re.search(r"\bto\b", rest[j].val, flags=re.I) and not re.match(r"^\s*if\b", rest[j].val, flags=re.I):
                                has_to = True
                                break
                            if "," in rest[j].val or ";" in rest[j].val:
                                break
                    if has_to:
                        pre = token.val[: match.start()].strip()
                        if pre:
                            cur.append(Tok("text", pre))
                        if cur:
                            parts.append(cur)
                            cur = []
                        continue
            cur.append(token)
        if cur:
            parts.append(cur)

        stmts: list[Stmt] = []
        for part in parts:
            lhs, rhs = self._split_keyword_pair(part, "to", line)
            lhs_text = " ".join(token.val for token in lhs if token.kind == "text")
            if "'s" not in lhs_text and "[" not in lhs_text:
                targets = [token for token in lhs if token.kind in ("var", "ref")]
                non_sep_tokens = [token for token in lhs if token.kind == "text" and not re.match(r"^(?:[\s,]|and|the)*$", token.val, flags=re.I)]
                if len(targets) > 1 and not non_sep_tokens:
                    for target in targets:
                        stmts.append(Stmt("set", {"target": [target], "expr": rhs}, line))
                    continue
            stmts.append(Stmt("set", {"target": lhs, "expr": rhs}, line))
        return stmts

    def _parse_append_stmt(self, rest: list[Tok], line: int, *, symbol: Symbol | None = None) -> Stmt:
        # Handle `Append to <var> <val_expr>` as well as `Append <val_expr> to <target>`
        if rest and rest[0].kind == "text" and re.match(r"^to(?:\s+the)?(?:\s+|$)", rest[0].val.strip(), flags=re.I):
            after_to_text = re.sub(r"^to(?:\s+the)?(?:\s+|$)", "", rest[0].val.strip(), flags=re.I).strip()
            after_to = ([Tok("text", after_to_text)] if after_to_text else []) + rest[1:]
            if after_to and after_to[0].kind == "var" and len(after_to) >= 2:
                return Stmt("append", {"expr": after_to[1:], "target": [after_to[0]], "sym": symbol}, line)
        val_tokens, target_tokens = self._split_keyword_pair(rest, "to", line, reverse=True)
        if val_tokens and val_tokens[-1].kind == "text":
            v = val_tokens[-1].val.rstrip(",").strip()
            if v:
                val_tokens[-1] = Tok("text", v)
            else:
                val_tokens.pop()
        return Stmt("append", {"expr": val_tokens, "target": target_tokens, "sym": symbol}, line)

    def _parse_prepend_stmt(self, rest: list[Tok], line: int, *, symbol: Symbol | None = None) -> Stmt:
        val_tokens, target_tokens = self._split_keyword_pair(rest, "to", line)
        return Stmt("prepend", {"expr": val_tokens, "target": target_tokens, "sym": symbol}, line)

    def _parse_inc_dec_stmt(self, tokens: list[Tok], is_inc: bool, line: int) -> list[Stmt]:
        rest = self._strip_prefix_suffix(tokens, r"^(?:increase|increment|advance|decrease|decrement)(?:\s+|$)", r"$")
        rest_text = " ".join(token.val.lower() for token in rest if token.kind == "text")
        if is_inc and "to the next" in rest_text and "by" not in rest_text:
            vars_ = [token for token in rest if token.kind == "var"]
            if not vars_:
                raise CompileError(f"Expected `<var>` in Advance: {tokens_to_str(rest)}", source=self.source, line=line)
            return [Stmt("inc", {"target": [vars_[0]], "expr": [Tok("text", "1")]}, line)]
        lhs, rhs = self._split_keyword_pair(rest, "by", line)
        vars_ = [token for token in lhs if token.kind == "var"]
        kind = "inc" if is_inc else "dec"
        if len(vars_) > 1:
            return [Stmt(kind, {"target": [v], "expr": rhs}, line) for v in vars_]
        return [Stmt(kind, {"target": lhs, "expr": rhs}, line)]

    def _parse_remove_stmt(self, rest: list[Tok], line: int, *, symbol: Symbol | None = None) -> Stmt:
        text = " ".join(token.val.lower() for token in rest if token.kind in ("text", "ref"))
        vars_ = [token.val for token in rest if token.kind == "var"]
        refs = [token for token in rest if token.kind == "ref"]
        if not vars_:
            raise CompileError(f"Expected target `<var>` in Remove: {tokens_to_str(rest)}", source=self.source, line=line)
        first_n_match = re.search(r"\bfirst\s+(\d+)\b", text)
        if first_n_match:
            return Stmt("remove_first", {"n": int(first_n_match.group(1)), "target": vars_[-1]}, line)
        if "first two" in text:
            return Stmt("remove_first", {"n": 2, "target": vars_[-1]}, line)
        if "first three" in text:
            return Stmt("remove_first", {"n": 3, "target": vars_[-1]}, line)
        if "first" in text and ("code point" in text or "item" in text or "byte" in text):
            return Stmt("remove_first", {"n": 1, "target": vars_[-1]}, line)
        if "last" in text:
            return Stmt("remove_last", {"target": vars_[-1], "if_any": "if any" in text, "sym": symbol}, line)
        if "leading and trailing" in text and "from" in text:
            return Stmt("remove_trim", {"target": vars_[-1], "refs": refs}, line)
        if "all" in text and "from" in text:
            # `Remove all items from <list> that match <condition>` or `Remove all <ref> from <list>`
            after_from = self._strip_prefix_suffix(rest, r"^.*?\bfrom(?:\s+|$)", r"$")
            from_vars = [token.val for token in after_from if token.kind == "var"]
            target_var = from_vars[0] if from_vars else vars_[0]
            pred_var: str | None = None
            if len(from_vars) >= 2 and ("match" in text or "satisfy" in text or "satisfies" in text):
                pred_var = from_vars[1]
            return Stmt("remove_all", {"target": target_var, "refs": refs, "pred_var": pred_var, "sym": symbol}, line)
        raise CompileError(f"Unrecognized Remove statement: {tokens_to_str(rest)}", source=self.source, line=line)

    def _parse_swap_stmt(self, tokens: list[Tok], line: int) -> Stmt:
        rest = self._strip_prefix_suffix(tokens, r"^swap(?:\s+|$)", r"$")
        a_tokens, b_tokens = self._split_keyword_pair(rest, "with", line)
        return Stmt("swap", {"a": a_tokens, "b": b_tokens}, line)
