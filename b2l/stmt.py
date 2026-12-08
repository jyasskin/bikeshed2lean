"""Spec-agnostic imperative prose parser (`<ol>`, `<ul>`, `<dl class=switch>`, termination notes -> `Stmt` AST)."""

from __future__ import annotations

from dataclasses import dataclass, field
import re
from typing import Any

from bikeshed.h.tree import Element

from .dom import (
    CompileError,
    Tok,
    clean_ws,
    direct_children,
    el_attr,
    el_classes,
    el_line,
    el_raw_text,
    el_text,
    is_ignored,
    tok_str,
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


def parse_termination_note_el(p: Element, line: int, source: str) -> dict[str, Any]:
    """Parse a visible `<p class=note>Termination: ...</p>` or `Note: Termination: ...` element into a measure AST."""
    raw_txt = clean_ws(el_raw_text(p))
    if not _TERMINATION_PREFIX_RE.match(raw_txt):
        raise CompileError(f"Expected 'Termination:' note, got: {raw_txt}", source=source, line=line)
    body_txt = _TERMINATION_PREFIX_RE.sub("", raw_txt, count=1).strip()
    vars_in_p = [clean_ws(el_raw_text(v)) for v in p.iterElements("var")]

    # 1. Lexicographic state-machine measure with explicit state ranks
    m_lex = re.search(
        r"strictly decreases the lexicographic pair\s*\(state rank,\s*remaining (?:code points|bytes|items) in\s+([A-Za-z0-9_]+)\),\s*where the state ranks are:\s*(.+?)\.?\s*$",
        body_txt,
        flags=re.I,
    )
    if m_lex:
        seq_var = m_lex.group(1)
        ranks: dict[str, int] = {}
        for entry in m_lex.group(2).split(","):
            entry = entry.strip().rstrip(".")
            if not entry:
                continue
            m_r = re.match(r"^(.+?)\s*=\s*(\d+)$", entry)
            if not m_r:
                raise CompileError(f"Malformed state rank entry {entry!r} in Termination note", source=source, line=line)
            ranks[" ".join(m_r.group(1).lower().split())] = int(m_r.group(2))
        if not ranks:
            raise CompileError("Empty state rank map in Termination note", source=source, line=line)
        return {"kind": "state_machine_lex", "seq": seq_var, "ranks": ranks}

    # 2. Remaining bytes / code points / items / code units in <var>seq</var>
    m_rem = re.search(
        r"strictly decreases (?:the number of )?remaining (bytes|code points|code units|items) in\s+([A-Za-z0-9_]+)\b",
        body_txt,
        flags=re.I,
    )
    if m_rem:
        unit = m_rem.group(1).lower()
        kind = {
            "bytes": "remaining_bytes",
            "code points": "remaining_cps",
            "code units": "remaining_cus",
            "items": "remaining_items",
        }[unit]
        return {"kind": kind, "seq": m_rem.group(2)}

    # 3. Bounded subtraction `N - <var>` (Unicode minus U+2212 or ASCII '-')
    m_sub = re.search(r"strictly decreases\s+(\d+)\s*[\u2212\-]\s*([A-Za-z0-9_]+)\b", body_txt, flags=re.I)
    if m_sub:
        return {"kind": "sub", "bound": int(m_sub.group(1)), "var": m_sub.group(2)}

    # 4. Consumer queue length + optional error (`the length of <q> plus 1 if <opt> is non-null`)
    m_qe = re.search(
        r"strictly decreases the length of\s+([A-Za-z0-9_]+)\s+plus\s+1\s+if\s+([A-Za-z0-9_]+)\s+is\s+non-null\b",
        body_txt,
        flags=re.I,
    )
    if m_qe:
        return {"kind": "consumer", "queue": m_qe.group(1), "opt": m_qe.group(2)}

    # 5. Difference `length of <seq> - <var>` (or `<seq>'s [code point] length [+ N] - <var>`)
    m_len_sub = re.search(
        r"strictly decreases\s+(?:the\s+(?:code\s+point\s+)?length\s+of\s+([A-Za-z0-9_]+)|([A-Za-z0-9_]+)[\'\u2019]s\s+(?:code\s+point\s+)?length)(?:\s*\+\s*(\d+))?\s*[\u2212\-]\s*([A-Za-z0-9_]+)\b",
        body_txt,
        flags=re.I,
    )
    if m_len_sub:
        seq = m_len_sub.group(1) or m_len_sub.group(2)
        extra = int(m_len_sub.group(3)) if m_len_sub.group(3) else 0
        len_ref: Tok | None = None
        toks = tokenize_inline(p, frozenset())
        for ti, tk in enumerate(toks):
            if tk.kind == "ref" and re.fullmatch(r"(?:code\s+point\s+)?length", tk.val.strip(), flags=re.I):
                if (
                    ti >= 2
                    and toks[ti - 2].kind == "var"
                    and toks[ti - 2].val == seq
                    and toks[ti - 1].kind == "text"
                    and toks[ti - 1].val.strip() in ("'s", "\u2019s")
                ):
                    len_ref = tk
                    break
                if (
                    ti + 2 < len(toks)
                    and toks[ti + 1].kind == "text"
                    and toks[ti + 1].val.strip().lower() == "of"
                    and toks[ti + 2].kind == "var"
                    and toks[ti + 2].val == seq
                ):
                    len_ref = tk
                    break
        res: dict[str, Any] = {"kind": "len_sub", "seq": seq, "extra": extra, "var": m_len_sub.group(4)}
        if len_ref is not None:
            res["len_ref"] = len_ref
        return res

    # 6. Direct decreasing variable
    m_var = re.search(r"strictly decreases\s+([A-Za-z0-9_]+)\b", body_txt, flags=re.I)
    if m_var and (not vars_in_p or m_var.group(1) in vars_in_p):
        return {"kind": "var", "var": m_var.group(1)}

    raise CompileError(f"Unrecognized Termination note: {raw_txt}", source=source, line=line)


class ImperativeParser:
    """Parses Bikeshed `<ol>` / `<ul>` / `<dl class=switch>` steps into `Stmt` AST."""

    def __init__(
        self,
        reg: SymbolRegistry,
        ignored_classes: frozenset[str],
        source: str,
        *,
        active_error_type: str | None = None,
        active_state_type: str | None = None,
        infer_error_enum: bool = False,
    ) -> None:
        self.reg = reg
        self.ignored = ignored_classes
        self.source = source
        self.active_error_type = active_error_type
        self.active_state_type = active_state_type
        self.infer_error_enum = infer_error_enum

    def _is_error_ref(self, tok: Tok) -> Symbol | None:
        if tok.kind != "ref":
            return None
        sym = self.reg.resolve_tok(tok, 0, required=False)
        if sym is None or not sym.ctor or not sym.member_of:
            return None
        if self.active_error_type:
            if sym.member_of in (self.active_error_type, self.active_error_type.split(".")[-1]):
                return sym
            return None
        if self.infer_error_enum and sym.kind == "enum":
            if self.active_state_type and sym.member_of in (
                self.active_state_type,
                self.active_state_type.split(".")[-1],
            ):
                return None
            parent = self.reg.find_by_type_name(sym.member_of)
            if parent is not None and parent.id.startswith("sm-enum-"):
                return None
            return sym
        return None

    def _is_action_ref(self, tok: Tok) -> bool:
        if tok.kind != "ref":
            return False
        if self._is_error_ref(tok) is not None:
            return True
        rl = (tok.lt or tok.val).lower()
        if rl in ("continue", "break", "append", "appending", "prepend", "prepending", "remove", "empty", "clear", "throw", "assert", "extend", "set", "setting", "push", "pop", "enqueue", "dequeue"):
            return True
        sym = self.reg.resolve_tok(tok, 0, required=False)
        if sym is not None and sym.kind in ("algorithm", "state-machine"):
            return True
        return False

    def parse_ol(self, ol: Element) -> list[Stmt]:
        stmts: list[Stmt] = []
        for li in direct_children(ol, "li", self.ignored):
            for st in self.parse_li(li):
                if st.kind == "elif":
                    if not stmts or stmts[-1].kind != "if":
                        raise CompileError(f"Orphan Otherwise-if statement: {st}", source=self.source, line=el_line(li))
                    self._attach_else(stmts[-1], [Stmt("if", st.data, st.line)])
                elif st.kind == "else":
                    if not stmts or stmts[-1].kind != "if":
                        raise CompileError(f"Orphan Otherwise statement: {st}", source=self.source, line=el_line(li))
                    self._attach_else(stmts[-1], st.data["body"])
                else:
                    stmts.append(st)
        return stmts

    def _attach_else(self, if_stmt: Stmt, else_body: list[Stmt]) -> None:
        cur = if_stmt
        while cur.data["else"] and len(cur.data["else"]) == 1 and cur.data["else"][0].kind == "if":
            cur = cur.data["else"][0]
        if cur.data["else"]:
            raise CompileError("Duplicate Otherwise branch attached.", source=self.source, line=if_stmt.line)
        cur.data["else"] = else_body

    def _extract_termination(self, container: Element, line: int) -> dict[str, Any] | None:
        for ch in container.children:
            if isinstance(ch, Element) and ch.tag == "p" and "note" in el_classes(ch):
                txt = clean_ws(el_raw_text(ch))
                if _TERMINATION_PREFIX_RE.match(txt):
                    return parse_termination_note_el(ch, el_line(ch) or line, self.source)
        return None

    def _split_li_parts(
        self, li: Element
    ) -> tuple[list[Tok], Element | None, Element | None, Element | None, Element | None]:
        ps = direct_children(li, "p", self.ignored)
        uls = direct_children(li, "ul", self.ignored)
        ols = direct_children(li, "ol", self.ignored)
        dls = direct_children(li, "dl", self.ignored)
        if ps:
            lead_toks = tokenize_inline(ps[0], self.ignored)
            post_p = ps[1] if len(ps) > 1 else None
        else:
            lead_toks = tokenize_inline(li, self.ignored)
            post_p = None
        return lead_toks, (uls[0] if uls else None), post_p, (ols[0] if ols else None), (dls[0] if dls else None)

    def parse_li(self, li: Element) -> list[Stmt]:
        line = el_line(li)
        lead_toks, ul, post_p, ol, dl = self._split_li_parts(li)

        # `<dl class=switch>` inside `<li>` (state-machine OR imperative/value-producing switch)
        if dl is not None:
            term = self._extract_termination(li, line) or self._extract_termination(dl, line)
            lead_txt = " ".join(t.val.lower() for t in lead_toks if t.kind == "text")
            if "state machine" in lead_txt or "switching on" in lead_txt:
                return [self._parse_state_machine_dl(lead_toks, dl, term, line)]
            after_dl_stmts: list[Stmt] = []
            seen_dl = False
            for ch in li.children:
                if not isinstance(ch, Element):
                    continue
                if ch is dl:
                    seen_dl = True
                    continue
                if seen_dl and ch.tag == "p" and not is_ignored(ch, self.ignored):
                    after_dl_stmts.extend(self._parse_flat_toks(tokenize_inline(ch, self.ignored), el_line(ch) or line))
            return self._parse_general_switch_dl(lead_toks, dl, after_dl_stmts, line)

        post_stmts: list[Stmt] = []
        if post_p is not None:
            sub_toks = tokenize_inline(post_p, self.ignored)
            if sub_toks and sub_toks[0].kind == "text":
                cleaned = re.sub(r"^then[:,]?(?:\s+|$)", "", sub_toks[0].val, flags=re.I).strip()
                if cleaned:
                    sub_toks[0] = Tok("text", cleaned)
                else:
                    sub_toks.pop(0)
            if sub_toks and sub_toks[-1].kind == "text":
                cleaned_end = re.sub(r"(?:,\s*)?\band:\s*$", "", sub_toks[-1].val, flags=re.I).strip()
                if cleaned_end:
                    sub_toks[-1] = Tok("text", cleaned_end)
                else:
                    sub_toks.pop()
            if sub_toks:
                post_stmts = self.parse_inline_actions(sub_toks, el_line(post_p) or line)

        if ul is not None:
            lead_txt = " ".join(t.val.lower() for t in lead_toks if t.kind == "text")
            is_elif = lead_txt.startswith("otherwise")
            is_all = "all of the following" in lead_txt
            cond_toks_list: list[list[Tok]] = []
            for uli in direct_children(ul, "li", self.ignored):
                c_toks = tokenize_inline(
                    (direct_children(uli, "p", self.ignored)[0] if direct_children(uli, "p", self.ignored) else uli),
                    self.ignored,
                )
                # Strip trailing list punctuation/connectors (`; or`, `, or`, `; and`, `;`, `,`, `.`)
                while c_toks and c_toks[-1].kind == "text":
                    cleaned = re.sub(r"(?:[;,]\s*(?:or|and)\s*$|[;,.]\s*$)", "", c_toks[-1].val, flags=re.I).strip()
                    if cleaned != c_toks[-1].val:
                        if cleaned:
                            c_toks[-1] = Tok("text", cleaned)
                            break
                        c_toks.pop()
                    else:
                        break
                if c_toks:
                    cond_toks_list.append(c_toks)
            cond: Any = ("and" if is_all else "or", [("raw", c) for c in cond_toks_list])
            # Handle leading condition before `and one of the following is true` / `and all of the following are true`
            m_lead_and = re.search(r"\band\s+(?:one|all)\s+of\s+the\s+following\b", lead_txt, flags=re.I)
            if m_lead_and:
                pre_cond = self._strip_prefix_suffix(
                    lead_toks,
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
            return [self._parse_block_header(lead_toks, body, line, termination=term)]

        return self._parse_flat_toks(lead_toks, line)

    @staticmethod
    def _parse_switch_dt_spec(dt_toks: list[Tok]) -> dict[str, Any]:
        """Classify a `<dt>` in a general `<dl class=switch>` as `otherwise`, `range`, or `val`."""
        txt = " ".join(t.val.lower() for t in dt_toks if t.kind == "text").strip(" .:")
        if txt in ("otherwise", "anything else") and not any(t.kind in ("var", "code", "cp", "byte", "ref") for t in dt_toks):
            return {"kind": "otherwise"}
        # Range: `<lo> to <hi>[, inclusive]`
        if re.search(r"\bto\b", txt):
            lo_toks: list[Tok] = []
            hi_toks: list[Tok] = []
            found_to = False
            for t in dt_toks:
                if not found_to and t.kind == "text":
                    m = re.search(r"\bto\b", t.val, flags=re.I)
                    if m:
                        pre = t.val[: m.start()].strip()
                        post = t.val[m.end() :].strip()
                        if pre:
                            lo_toks.append(Tok("text", pre))
                        if post:
                            hi_toks.append(Tok("text", post))
                        found_to = True
                        continue
                if found_to:
                    hi_toks.append(t)
                else:
                    lo_toks.append(t)
            if hi_toks and hi_toks[-1].kind == "text":
                cl = re.sub(r",?\s*\binclusive\b\.?$", "", hi_toks[-1].val, flags=re.I).strip()
                hi_toks = hi_toks[:-1] + ([Tok("text", cl)] if cl else [])
            if lo_toks and hi_toks:
                return {"kind": "range", "lo": lo_toks, "hi": hi_toks}
        return {"kind": "val", "toks": dt_toks}

    @staticmethod
    def _split_assign_dd_vals(dd_toks: list[Tok], n_vars: int) -> list[list[Tok]]:
        """Split a `<dd>` value expression like `1 and 0xC0` into `n_vars` token lists."""
        if n_vars <= 1:
            return [dd_toks]
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        pat = re.compile(r"(?:,\s*(?:and(?:\s+|$))?|(?:\s+|^)\band\b(?:\s+|$))", re.I)
        for t in dd_toks:
            if t.kind != "text":
                cur.append(t)
                continue
            pos = 0
            for m in pat.finditer(t.val):
                pre = t.val[pos : m.start()].strip()
                if pre:
                    cur.append(Tok("text", pre))
                if cur:
                    parts.append(cur)
                    cur = []
                pos = m.end()
            rem = t.val[pos:].strip()
            if rem:
                cur.append(Tok("text", rem))
        if cur:
            parts.append(cur)
        return parts

    def _parse_general_switch_dl(
        self,
        lead_toks: list[Tok],
        dl: Element,
        after_dl_stmts: list[Stmt],
        line: int,
    ) -> list[Stmt]:
        """Parse imperative or value-producing `<dl class=switch>` inside an algorithm `<li>`."""
        lead_txt = " ".join(t.val.lower() for t in lead_toks if t.kind == "text").strip()
        # 1. Value-producing assignment switch:
        #    `Set <v1> [and <v2>...] based on [the range] <target> [is in]:`
        #    OR `Let <v> be the result of:`
        if (re.match(r"^set\b", lead_txt) and "based on" in lead_txt) or (
            re.match(r"^let\b", lead_txt) and "result of" in lead_txt
        ):
            if "based on" in lead_txt:
                lhs_toks, rhs_toks = self._split_keyword_pair(lead_toks, "based", line)
                target_toks = self._strip_prefix_suffix(
                    rhs_toks,
                    r"^on(?:\s+the\s+range)?(?:\s+|$)",
                    r"(?:(?:\s+|^)is\s+in)?\s*:?\.?$",
                )
            else:
                lhs_toks, _ = self._split_keyword_pair(lead_toks, "be", line)
                target_toks = []
            assign_vars = [t.val for t in lhs_toks if t.kind == "var"]
            if not assign_vars:
                raise CompileError(f"Expected `<var>`(s) in assignment `<dl class=switch>`: {tok_str(lead_toks)}", source=self.source, line=line)
            arms: list[dict[str, Any]] = []
            pending_dts: list[dict[str, Any]] = []
            for ch in dl.children:
                if not isinstance(ch, Element) or is_ignored(ch, self.ignored):
                    continue
                if ch.tag == "dt":
                    pending_dts.append(self._parse_switch_dt_spec(tokenize_inline(ch, self.ignored)))
                elif ch.tag == "dd":
                    if not pending_dts:
                        raise CompileError("`<dd>` without `<dt>` in assignment `<dl>`.", source=self.source, line=el_line(ch) or line)
                    dd_ps = direct_children(ch, "p", self.ignored)
                    dd_toks = tokenize_inline(dd_ps[0] if dd_ps else ch, self.ignored)
                    vals = self._split_assign_dd_vals(dd_toks, len(assign_vars))
                    if len(vals) != len(assign_vars):
                        raise CompileError(
                            f"Expected {len(assign_vars)} value(s) in `<dd>`, got {len(vals)}: {tok_str(dd_toks)}",
                            source=self.source,
                            line=el_line(ch) or line,
                        )
                    arms.append({"dts": list(pending_dts), "vals": vals, "line": el_line(ch) or line})
                    pending_dts.clear()
            if not arms:
                raise CompileError("Empty assignment `<dl class=switch>`.", source=self.source, line=line)
            return [
                Stmt(
                    "switch_assign",
                    {"vars": assign_vars, "target": target_toks or None, "arms": arms},
                    line,
                )
            ] + after_dl_stmts

        # 2. Imperative switch: `[Otherwise,] [if <cond>,] (switch on | based on) <target> ...:`
        m_sw = re.search(r"\b(?:switch\s+on|based\s+on)\b", lead_txt)
        if not m_sw:
            raise CompileError(f"Unrecognized `<dl>` inside algorithm step: {tok_str(lead_toks)}", source=self.source, line=line)

        is_elif = bool(re.match(r"^otherwise\b", lead_txt))
        guard_toks: list[Tok] = []
        sw_target_toks: list[Tok] = []
        found_sw = False
        sw_pat = re.compile(r",?\s*\b(?:switch\s+on|based\s+on)\b\s*", re.I)
        for t in lead_toks:
            if not found_sw and t.kind == "text":
                m = sw_pat.search(t.val)
                if m:
                    pre = t.val[: m.start()].strip().rstrip(",").strip()
                    post = t.val[m.end() :].strip()
                    if pre:
                        guard_toks.append(Tok("text", pre))
                    if post:
                        sw_target_toks.append(Tok("text", post))
                    found_sw = True
                    continue
            if found_sw:
                sw_target_toks.append(t)
            else:
                guard_toks.append(t)

        # Strip trailing `and run the associated steps:` / `:` from `sw_target_toks`
        if sw_target_toks and sw_target_toks[-1].kind == "text":
            cl = re.sub(r"(?:,?\s*\band\s+run\b.*)?\s*:?\.?$", "", sw_target_toks[-1].val, flags=re.I).strip()
            sw_target_toks = sw_target_toks[:-1] + ([Tok("text", cl)] if cl else [])

        arms = []
        pending_dts = []
        for ch in dl.children:
            if not isinstance(ch, Element) or is_ignored(ch, self.ignored):
                continue
            if ch.tag == "dt":
                pending_dts.append(self._parse_switch_dt_spec(tokenize_inline(ch, self.ignored)))
            elif ch.tag == "dd":
                if not pending_dts:
                    raise CompileError("`<dd>` without `<dt>` in `<dl class=switch>`.", source=self.source, line=el_line(ch) or line)
                dd_ol = direct_children(ch, "ol", self.ignored)
                if dd_ol:
                    body = self.parse_ol(dd_ol[0])
                else:
                    dd_ps = direct_children(ch, "p", self.ignored)
                    body = []
                    for p in dd_ps:
                        body.extend(self._parse_flat_toks(tokenize_inline(p, self.ignored), el_line(p) or line))
                    if not body:
                        body = self._parse_flat_toks(tokenize_inline(ch, self.ignored), el_line(ch) or line)
                arms.append({"dts": list(pending_dts), "body": body, "line": el_line(ch) or line})
                pending_dts.clear()
        if not arms:
            raise CompileError("Empty `<dl class=switch>`.", source=self.source, line=line)

        sw_stmt = Stmt("switch", {"target": sw_target_toks, "arms": arms}, line)
        # Check optional leading `If <cond>` / `Otherwise, if <cond>` guard
        guard_txt = " ".join(t.val.lower() for t in guard_toks if t.kind == "text").strip()
        if re.match(r"^(?:otherwise,?\s+)?if\b", guard_txt):
            cond_toks = self._strip_prefix_suffix(guard_toks, r"^(?:otherwise,?\s+)?if(?:\s+|$)", r",?$")
            return [Stmt("elif" if is_elif else "if", {"cond": ("raw", cond_toks), "then": [sw_stmt] + after_dl_stmts, "else": []}, line)]
        if is_elif:
            return [Stmt("else", {"body": [sw_stmt] + after_dl_stmts}, line)]
        return [sw_stmt] + after_dl_stmts

    def _parse_state_machine_dl(
        self,
        lead_toks: list[Tok],
        dl: Element,
        termination: dict[str, Any] | None,
        line: int,
    ) -> Stmt:
        """Parse `<dl class=switch>` state-machine transitions, supporting multiple `<dt>`s sharing a `<dd>`."""
        # Extract state variable name from `switching on <var>state</var>`
        vars_in_lead = [t.val for t in lead_toks if t.kind == "var"]
        state_var = vars_in_lead[0] if vars_in_lead else "state"

        cases: list[dict[str, Any]] = []
        pending_dts: list[Element] = []
        for ch in dl.children:
            if not isinstance(ch, Element) or is_ignored(ch, self.ignored):
                continue
            if ch.tag == "dt":
                pending_dts.append(ch)
            elif ch.tag == "dd":
                if not pending_dts:
                    raise CompileError("`<dd>` without preceding `<dt>` in state-machine `<dl>`.", source=self.source, line=el_line(ch) or line)
                dd_ol = direct_children(ch, "ol", self.ignored)
                if dd_ol:
                    body = self.parse_ol(dd_ol[0])
                else:
                    dd_ps = direct_children(ch, "p", self.ignored)
                    body = []
                    for p in dd_ps:
                        body.extend(self._parse_flat_toks(tokenize_inline(p, self.ignored), el_line(p) or line))
                    if not body:
                        body = self._parse_flat_toks(tokenize_inline(ch, self.ignored), el_line(ch) or line)
                cases.append({"dts": list(pending_dts), "body": body, "line": el_line(ch) or line})
                pending_dts.clear()
        if not cases:
            raise CompileError("Empty state-machine `<dl>`.", source=self.source, line=line)
        return Stmt(
            "state_machine",
            {
                "lead_toks": lead_toks,
                "state_var": state_var,
                "cases": cases,
                "termination": termination,
                "dl_el": dl,
            },
            line,
        )

    @staticmethod
    def _has_kw_prefix(s: str, kw: str) -> bool:
        return bool(re.match(rf"^{re.escape(kw)}(?:\b|$)", s))

    @staticmethod
    def _leading_text(toks: list[Tok]) -> str:
        return toks[0].val.strip() if toks and toks[0].kind == "text" else ""

    @staticmethod
    def _strip_prefix_suffix(toks: list[Tok], pre_re: str, suf_re: str) -> list[Tok]:
        out = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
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
        toks: list[Tok],
        body: list[Stmt],
        line: int,
        termination: dict[str, Any] | None = None,
    ) -> Stmt:
        s = self._leading_text(toks).lower()
        if re.match(r"^otherwise,?\s+if(?:\s|$)", s):
            cond_toks, pre = self._split_header_cond(toks, True, line)
            return Stmt("elif", {"cond": ("raw", cond_toks), "then": pre + body, "else": []}, line)
        if self._has_kw_prefix(s, "otherwise"):
            return Stmt("else", {"body": body}, line)
        if self._has_kw_prefix(s, "if"):
            cond_toks, pre = self._split_header_cond(toks, False, line)
            return Stmt("if", {"cond": ("raw", cond_toks), "then": pre + body, "else": []}, line)
        if self._has_kw_prefix(s, "while") or (toks and toks[0].kind == "ref" and (toks[0].lt or toks[0].val).lower() == "while"):
            if toks[0].kind == "ref":
                cond_toks = self._strip_prefix_suffix(toks[1:], r"^", r":\s*$")
            else:
                cond_toks = self._strip_prefix_suffix(toks, r"^while(?:\s+|$)", r":\s*$")
            return Stmt("while", {"cond": ("raw", cond_toks), "body": body, "termination": termination}, line)
        flat = " ".join(t.val.lower() for t in toks[:3] if t.kind in ("text", "ref"))
        if flat.startswith("for each"):
            vars_, seq_toks = self._parse_foreach_header(toks, line)
            if len(vars_) == 2:
                return Stmt("foreach_map", {"key_var": vars_[0], "val_var": vars_[1], "seq": seq_toks, "body": body, "termination": termination}, line)
            return Stmt("foreach", {"var": vars_[0], "seq": seq_toks, "body": body, "termination": termination}, line)
        raise CompileError(f"Unrecognized block header: {tok_str(toks)}", source=self.source, line=line)

    def _split_header_cond(self, toks: list[Tok], is_otherwise_if: bool, line: int) -> tuple[list[Tok], list[Stmt]]:
        stripped = self._strip_prefix_suffix(
            toks,
            r"^otherwise,?\s+if(?:\s+|$)" if is_otherwise_if else r"^if(?:\s+|$)",
            r":\s*$",
        )
        if stripped and stripped[-1].kind == "text" and re.search(r"\band\s+then$", stripped[-1].val, flags=re.I):
            for idx, t in enumerate(stripped):
                if t.kind == "text":
                    m = re.search(r",\s*then\b", t.val, flags=re.I)
                    if m:
                        pre = t.val[: m.start()].strip()
                        after = t.val[m.end() :].strip()
                        cond = stripped[:idx] + ([Tok("text", pre)] if pre else [])
                        rem = ([Tok("text", after)] if after else []) + stripped[idx + 1 :]
                        if rem and rem[-1].kind == "text":
                            rem[-1] = Tok("text", re.sub(r"\band\s+then$", "", rem[-1].val, flags=re.I).strip())
                            if not rem[-1].val:
                                rem.pop()
                        return cond, (self.parse_inline_actions(rem, line) if rem else [])
        if stripped and stripped[-1].kind == "text" and re.search(r",?\s*\bthen$", stripped[-1].val, flags=re.I):
            pre_txt = re.sub(r",?\s*\bthen$", "", stripped[-1].val, flags=re.I).strip()
            cond = stripped[:-1] + ([Tok("text", pre_txt)] if pre_txt else [])
            return cond, []
        return stripped, []

    def _parse_foreach_header(self, toks: list[Tok], line: int) -> tuple[list[str], list[Tok]]:
        out = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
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
            raise CompileError(f"Expected loop `<var>` in For each: {tok_str(toks)}", source=self.source, line=line)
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

    def _parse_flat_toks(self, toks: list[Tok], line: int) -> list[Stmt]:
        if not toks:
            return []
        # Strip trailing editorial parenthetical sentence after a period (e.g. `. (Do nothing with those bytes.)`)
        if toks[-1].kind == "text" and re.search(r"\.\s*\([^()]*\)\s*$", toks[-1].val):
            cleaned_tail = re.sub(r"\.\s*\([^()]*\)\s*$", ".", toks[-1].val).strip()
            toks = toks[:-1] + ([Tok("text", cleaned_tail)] if cleaned_tail else [])
            if not toks:
                return []
        if toks[0].kind == "ref" and (toks[0].lt or toks[0].val).lower() == "assert":
            body = toks[1:]
            if body and body[0].kind == "text":
                t0 = re.sub(r"^:\s*", "", body[0].val).strip()
                body = ([Tok("text", t0)] if t0 else []) + body[1:]
            if body and body[-1].kind == "text":
                tl = re.sub(r"\.\s*$", "", body[-1].val).strip()
                body = body[:-1] + ([Tok("text", tl)] if tl else [])
            return [Stmt("assert", {"toks": body}, line)]
        s = self._leading_text(toks).lower()
        if s.startswith("assert:"):
            body = self._strip_prefix_suffix(toks, r"^assert:\s*", r"\.\s*$")
            return [Stmt("assert", {"toks": body}, line)]

        # Inline `For each <v> of <seq>: <action>` or `For each <v> of <seq>, <action>`
        flat = " ".join(t.val.lower() for t in toks[:3] if t.kind in ("text", "ref"))
        if flat.startswith("for each"):
            # Split at `:` or `, <action>`
            for idx, t in enumerate(toks):
                if t.kind == "text" and ":" in t.val:
                    pre, post = t.val.split(":", 1)
                    hdr = toks[:idx] + ([Tok("text", pre.strip())] if pre.strip() else [])
                    act = ([Tok("text", post.strip())] if post.strip() else []) + toks[idx + 1 :]
                    vars_, seq_toks = self._parse_foreach_header(hdr, line)
                    body = self._parse_flat_toks(act, line)
                    if len(vars_) == 2:
                        return [Stmt("foreach_map", {"key_var": vars_[0], "val_var": vars_[1], "seq": seq_toks, "body": body, "termination": None}, line)]
                    return [Stmt("foreach", {"var": vars_[0], "seq": seq_toks, "body": body, "termination": None}, line)]
            for idx, t in enumerate(toks):
                if t.kind == "text" and "," in t.val and idx >= 1:
                    m = re.search(r",\s*", t.val)
                    assert m is not None
                    pre = t.val[: m.start()].strip()
                    post = t.val[m.end() :].strip()
                    if post or (idx + 1 < len(toks) and self._is_action_ref(toks[idx + 1])):
                        hdr = toks[:idx] + ([Tok("text", pre)] if pre else [])
                        act = ([Tok("text", post)] if post else []) + toks[idx + 1 :]
                        vars_, seq_toks = self._parse_foreach_header(hdr, line)
                        body = self._parse_flat_toks(act, line)
                        if len(vars_) == 2:
                            return [Stmt("foreach_map", {"key_var": vars_[0], "val_var": vars_[1], "seq": seq_toks, "body": body, "termination": None}, line)]
                        return [Stmt("foreach", {"var": vars_[0], "seq": seq_toks, "body": body, "termination": None}, line)]

        # Reversed conditional: `Return <expr> if <cond>[; otherwise <expr2>].`
        if self._has_kw_prefix(s, "return"):
            rev = self._try_parse_return_if(toks, line)
            if rev is not None:
                return rev

        if re.match(r"^otherwise,?\s+if(?:\s|$)", s):
            cond_toks, actions_toks = self._split_inline_cond(toks, True, line)
            return [Stmt("elif", {"cond": ("raw", cond_toks), "then": self.parse_inline_actions(actions_toks, line), "else": []}, line)]
        if self._has_kw_prefix(s, "otherwise"):
            body_toks = self._strip_prefix_suffix(toks, r"^otherwise,?(?:\s+|$)", r"\.\s*$")
            return [Stmt("else", {"body": self.parse_inline_actions(body_toks, line)}, line)]
        if self._has_kw_prefix(s, "if"):
            cond_toks, actions_toks = self._split_inline_cond(toks, False, line)
            return [Stmt("if", {"cond": ("raw", cond_toks), "then": self.parse_inline_actions(actions_toks, line), "else": []}, line)]
        return self.parse_inline_actions(toks, line)

    def _try_parse_return_if(self, toks: list[Tok], line: int) -> list[Stmt] | None:
        """Handle `Return <e1> if <cond>[; otherwise <e2>].`"""
        rest = self._strip_prefix_suffix(toks, r"^return(?:\s+|$)", r"\.\s*$")
        # Look for `if` after the return value (not inside `if given`)
        for idx, t in enumerate(rest):
            if t.kind != "text":
                continue
            m = re.search(r"(?:^|\s+)\bif(?:\s+|$)", t.val, flags=re.I)
            if not m:
                continue
            pre_txt = t.val[: m.start()].strip()
            post_txt = t.val[m.end() :].strip()
            val_toks = rest[:idx] + ([Tok("text", pre_txt)] if pre_txt else [])
            cond_and_else = ([Tok("text", post_txt)] if post_txt else []) + rest[idx + 1 :]
            if not val_toks or not cond_and_else:
                continue
            # Check for `; otherwise <e2>`
            else_stmts: list[Stmt] = []
            cond_toks = cond_and_else
            for j, ct in enumerate(cond_and_else):
                if ct.kind == "text":
                    mo = re.search(r";\s*otherwise,?(?:\s+|$)", ct.val, flags=re.I)
                    if mo:
                        cpre = ct.val[: mo.start()].strip()
                        epost = ct.val[mo.end() :].strip()
                        cond_toks = cond_and_else[:j] + ([Tok("text", cpre)] if cpre else [])
                        e_toks = ([Tok("text", epost)] if epost else []) + cond_and_else[j + 1 :]
                        if e_toks and e_toks[0].kind == "text" and re.match(r"^return\b", e_toks[0].val, flags=re.I):
                            else_stmts = self.parse_inline_actions(e_toks, line)
                        else:
                            else_stmts = [Stmt("return", {"expr": e_toks}, line)]
                        break
            then_stmt = Stmt("return_failure", {}, line) if (len(val_toks) == 1 and val_toks[0].val.lower() == "failure") else Stmt("return", {"expr": val_toks}, line)
            return [Stmt("if", {"cond": ("raw", cond_toks), "then": [then_stmt], "else": else_stmts}, line)]
        return None

    def _split_inline_cond(self, toks: list[Tok], is_otherwise_if: bool, line: int) -> tuple[list[Tok], list[Tok]]:
        stripped = self._strip_prefix_suffix(
            toks,
            r"^otherwise,?\s+if(?:\s+|$)" if is_otherwise_if else r"^if(?:\s+|$)",
            r"\.\s*$",
        )
        for idx, t in enumerate(stripped):
            if t.kind == "text":
                m_then = re.search(r",\s*then,?(?:\s+|$)", t.val, flags=re.I)
                if m_then:
                    pre = t.val[: m_then.start()].strip()
                    post = t.val[m_then.end() :].strip()
                    cond = stripped[:idx] + ([Tok("text", pre)] if pre else [])
                    act = ([Tok("text", post)] if post else []) + stripped[idx + 1 :]
                    return cond, act

        cond_act_re = re.compile(
            r"^(?:set|let|append|prepend|increase|decrease|increment|advance|remove|empty|clear|return|continue|break|start\s+over|skip|replace|swap|throw|run|do\s+nothing)\b",
            re.I,
        )
        for idx, t in enumerate(stripped):
            if t.kind == "text" and "," in t.val:
                for m in re.finditer(r",\s*", t.val):
                    after = t.val[m.end() :].lstrip()
                    is_action = bool(cond_act_re.match(after))
                    if not after and idx + 1 < len(stripped) and self._is_action_ref(stripped[idx + 1]):
                        is_action = True
                    if not is_action:
                        continue
                    pre = t.val[: m.start()].strip()
                    cond = stripped[:idx] + ([Tok("text", pre)] if pre else [])
                    act = ([Tok("text", after)] if after else []) + stripped[idx + 1 :]
                    return cond, act
        raise CompileError(f"Could not split condition/action in: {tok_str(toks)}", source=self.source, line=line)

    def parse_inline_actions(self, toks: list[Tok], line: int) -> list[Stmt]:
        stmts: list[Stmt] = []
        for ch in self._split_action_chunks(toks):
            stmts.extend(self._parse_single_action(ch, line))
        return stmts

    def _split_action_chunks(self, toks: list[Tok]) -> list[list[Tok]]:
        toks = [Tok(t.kind, t.val, dict(t.meta)) for t in toks]
        if toks and toks[-1].kind == "text":
            toks[-1].val = toks[-1].val.rstrip(".").strip()
            if not toks[-1].val:
                toks.pop()
        if not toks:
            return []

        action_start_re = re.compile(
            r"^(?:set|let|append|prepend|increase|decrease|increment|advance|remove|empty|clear|return|continue|break|start\s+over|skip|replace|swap|throw|run|do\s+nothing)\b",
            re.I,
        )
        chunks: list[list[Tok]] = []
        cur: list[Tok] = []
        for idx, t in enumerate(toks):
            if t.kind != "text":
                cur.append(t)
                continue
            pos = 0
            chunk_start = 0
            txt = t.val
            sep_pat = r",\s*(?:and\s+then,?(?:\s+|$)|and(?:\s+|$))?|\s+and\s+then,?(?:\s+|$)|\s+and(?:\s+|$)"
            if idx > 0 and toks[idx - 1].kind != "text":
                sep_pat += r"|^and\s+then,?(?:\s+|$)|^and(?:\s+|$)"
            while pos < len(txt):
                m = re.search(
                    sep_pat if pos == 0 else r",\s*(?:and\s+then,?(?:\s+|$)|and(?:\s+|$))?|\s+and\s+then,?(?:\s+|$)|\s+and(?:\s+|$)",
                    txt[pos:],
                    flags=re.I,
                )
                if not m:
                    break
                abs_start = pos + m.start()
                abs_end = pos + m.end()
                before = txt[chunk_start:abs_start].strip()
                after = txt[abs_end:].strip()
                is_sep = False
                if action_start_re.match(after):
                    is_sep = True
                elif not after and idx + 1 < len(toks) and self._is_action_ref(toks[idx + 1]):
                    is_sep = True
                if is_sep and not after and idx + 1 < len(toks) and toks[idx + 1].kind == "ref":
                    # Do NOT split at `, <participial-modifier-ref>` (e.g. `, lowercased`, `, decoded`, `, serialized`)
                    sep_txt = txt[abs_start:abs_end].strip().lower()
                    ref_val = toks[idx + 1].val.strip().lower()
                    if sep_txt == "," and ref_val.endswith(("ed", "ing")):
                        is_sep = False
                if ";" in txt[chunk_start:abs_start] or ";" in after:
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
                cur_lead_txt = ""
                if cur:
                    if cur[0].kind == "text":
                        cur_lead_txt = cur[0].val.strip().lower()
                    elif cur[0].kind == "ref":
                        cur_lead_txt = (cur[0].lt or cur[0].val).strip().lower()
                if cur_lead_txt and re.match(r"^(?:let|increase|decrease|advance|append|prepend|set)\b", cur_lead_txt):
                    flat_cur = " ".join(x.val.lower() for x in cur if x.kind in ("text", "ref")) + " " + before.lower()
                    if (
                        (re.match(r"^let\b", cur_lead_txt) and not re.search(r"\bbe\b", flat_cur))
                        or (re.match(r"^(?:increase|decrease|advance)\b", cur_lead_txt) and not re.search(r"\bby\b", flat_cur))
                        or (re.match(r"^(?:append|prepend|set)\b", cur_lead_txt) and not re.search(r"\bto\b", flat_cur))
                    ):
                        is_sep = False
                if re.match(r"^followed\s+by\b", after, flags=re.I):
                    is_sep = False
                if cur_lead_txt.startswith("append"):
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
            rem = txt[chunk_start:].strip()
            if rem:
                cur.append(Tok("text", rem))
        if cur:
            chunks.append(cur)
        return [c for c in chunks if c]

    def _parse_single_action(self, toks: list[Tok], line: int) -> list[Stmt]:
        if not toks:
            return []
        if toks[0].kind == "ref":
            err_sym = self._is_error_ref(toks[0])
            if err_sym is not None:
                return [Stmt("record_error", {"ctor": err_sym.ctor, "sym": err_sym}, line)]
            rl = (toks[0].lt or toks[0].val).lower()
            if rl == "continue":
                return [Stmt("continue", {}, line)]
            if rl == "break":
                return [Stmt("break", {}, line)]
            if rl == "throw":
                return [Stmt("throw", {"toks": toks[1:]}, line)]
            if rl in ("append", "appending"):
                rs = self.reg.resolve_tok(toks[0], line, required=False)
                return [self._parse_append_stmt(toks[1:], line, sym=rs)]
            if rl in ("prepend", "prepending"):
                rs = self.reg.resolve_tok(toks[0], line, required=False)
                return [self._parse_prepend_stmt(toks[1:], line, sym=rs)]
            if rl == "remove":
                rs = self.reg.resolve_tok(toks[0], line, required=False)
                return [self._parse_remove_stmt(toks[1:], line, sym=rs)]
            if rl in ("empty", "clear"):
                return [Stmt("empty_list", {"target": toks[1:]}, line)]
            if rl == "set":
                return self._parse_set_stmt(toks[1:], line, already_stripped=True)
            rsym = self.reg.resolve_tok(toks[0], line, required=False)
            if rsym is not None and rsym.kind in ("algorithm", "state-machine"):
                # Check `<call> and append the result to <target>`
                for idx, t in enumerate(toks):
                    if t.kind == "text":
                        m = re.search(r",?\s*\band\s+append\s+the\s+result\s+to\b", t.val, flags=re.I)
                        if m:
                            pre = t.val[: m.start()].strip()
                            post = t.val[m.end() :].strip()
                            call_toks = toks[:idx] + ([Tok("text", pre)] if pre else [])
                            tgt_toks = ([Tok("text", post)] if post else []) + toks[idx + 1 :]
                            return [Stmt("append", {"expr": call_toks, "target": tgt_toks}, line)]
                return [Stmt("call_stmt", {"sym": rsym, "toks": toks}, line)]

        head = self._leading_text(toks).lower()
        if head in ("do nothing", "nothing"):
            return []
        if head == "break":
            return [Stmt("break", {}, line)]
        if head == "continue":
            return [Stmt("continue", {}, line)]
        if self._has_kw_prefix(head, "let"):
            return [self._parse_let_stmt(toks, line)]
        if self._has_kw_prefix(head, "set"):
            return self._parse_set_stmt(toks, line)
        if self._has_kw_prefix(head, "append"):
            return [self._parse_append_stmt(self._strip_prefix_suffix(toks, r"^append(?:\s+|$)", r"$"), line)]
        if self._has_kw_prefix(head, "prepend"):
            return [self._parse_prepend_stmt(self._strip_prefix_suffix(toks, r"^prepend(?:\s+|$)", r"$"), line)]
        if self._has_kw_prefix(head, "increase") or self._has_kw_prefix(head, "increment") or self._has_kw_prefix(head, "advance"):
            return self._parse_inc_dec_stmt(toks, True, line)
        if self._has_kw_prefix(head, "decrease") or self._has_kw_prefix(head, "decrement"):
            return self._parse_inc_dec_stmt(toks, False, line)
        if self._has_kw_prefix(head, "remove"):
            return [self._parse_remove_stmt(self._strip_prefix_suffix(toks, r"^remove(?:\s+|$)", r"$"), line)]
        if self._has_kw_prefix(head, "empty") or self._has_kw_prefix(head, "clear"):
            return [Stmt("empty_list", {"target": self._strip_prefix_suffix(toks, r"^(?:empty|clear)(?:\s+|$)", r"$")}, line)]
        if self._has_kw_prefix(head, "swap"):
            return [self._parse_swap_stmt(toks, line)]
        m_rep_ord = re.match(r"^replace\s+the\s+(first|second|third|fourth|fifth)\s+(?:code\s+point|byte|item)\s+in\b", head)
        if m_rep_ord:
            idx_val = _ORDINAL_IDX[m_rep_ord.group(1)]
            rest = self._strip_prefix_suffix(
                toks,
                r"^replace\s+the\s+(?:first|second|third|fourth|fifth)\s+(?:code\s+point|byte|item)\s+in(?:\s+|$)",
                r"$",
            )
            tgt_part, val_part = self._split_keyword_pair(rest, "with", line)
            vs_tgt = [t.val for t in tgt_part if t.kind == "var"]
            if not vs_tgt:
                raise CompileError(f"Expected `<var>` in ordinal Replace: {tok_str(rest)}", source=self.source, line=line)
            return [Stmt("replace_at", {"target": vs_tgt[0], "index": idx_val, "val": val_part}, line)]
        if head.startswith("skip the next"):
            m_n = re.search(r"skip\s+the\s+next\s+(one|two|three|four|\d+)\s+(?:bytes?|code\s+points?|items?)", head)
            raw_n = m_n.group(1) if m_n else "1"
            n = _WORD_NUMS[raw_n] if raw_n in _WORD_NUMS else int(raw_n)
            return [Stmt("skip_items", {"n": n}, line)]
        if head.startswith("start over"):
            return [Stmt("start_over", {}, line)]
        if head.startswith("return failure"):
            return [Stmt("return_failure", {}, line)]
        if head == "return" and len(toks) == 1:
            return [Stmt("return", {"expr": None}, line)]
        if self._has_kw_prefix(head, "return"):
            expr_toks = self._strip_prefix_suffix(toks, r"^return(?:\s+|$)", r"$")
            if len(expr_toks) == 1 and expr_toks[0].kind == "ref" and (expr_toks[0].lt or expr_toks[0].val).lower() == "failure":
                return [Stmt("return_failure", {}, line)]
            return [Stmt("return", {"expr": expr_toks or None}, line)]
        if self._has_kw_prefix(head, "throw"):
            return [Stmt("throw", {"toks": toks[1:]}, line)]
        if self._has_kw_prefix(head, "then"):
            return self.parse_inline_actions(self._strip_prefix_suffix(toks, r"^then(?:\s+|$)", r"$"), line)
        if self._has_kw_prefix(head, "run"):
            # `Run <algo-ref> with ...`
            rest = self._strip_prefix_suffix(toks, r"^run(?:\s+the)?(?:\s+|$)", r"$")
            for t in rest:
                if t.kind == "ref":
                    rsym = self.reg.resolve_tok(t, line, required=False)
                    if rsym is not None and rsym.kind in ("algorithm", "state-machine"):
                        return [Stmt("call_stmt", {"sym": rsym, "toks": rest}, line)]

        # Check for an embedded error constructor ref (e.g. `<a>bad-token</a> <a>error</a>`)
        for t in toks:
            err_sym = self._is_error_ref(t)
            if err_sym is not None:
                return [Stmt("record_error", {"ctor": err_sym.ctor, "sym": err_sym}, line)]

        raise CompileError(f"Unrecognized imperative statement: {tok_str(toks)}", source=self.source, line=line)

    def _split_keyword_pair(self, toks: list[Tok], kw: str, line: int, *, reverse: bool = False) -> tuple[list[Tok], list[Tok]]:
        indices = range(len(toks) - 1, -1, -1) if reverse else range(len(toks))
        pat = re.compile(rf"\b{re.escape(kw)}\b", re.I)
        for idx in indices:
            t = toks[idx]
            if t.kind == "text":
                matches = list(pat.finditer(t.val))
                if matches:
                    m = matches[-1] if reverse else matches[0]
                    lhs_tail = t.val[: m.start()].strip()
                    rhs_head = t.val[m.end() :].strip()
                    lhs = toks[:idx] + ([Tok("text", lhs_tail)] if lhs_tail else [])
                    rhs = ([Tok("text", rhs_head)] if rhs_head else []) + toks[idx + 1 :]
                    return lhs, rhs
        raise CompileError(f"Missing keyword '{kw}' in: {tok_str(toks)}", source=self.source, line=line)

    def _parse_let_stmt(self, toks: list[Tok], line: int) -> Stmt:
        rest = self._strip_prefix_suffix(toks, r"^let(?:\s+|$)", r"$")
        lhs, rhs = self._split_keyword_pair(rest, "be", line)
        vars_ = [(t.val, t.meta.get("data-lean-type")) for t in lhs if t.kind == "var"]
        if not vars_:
            raise CompileError(f"No `<var>` on LHS of Let: {tok_str(toks)}", source=self.source, line=line)
        return Stmt("let", {"vars": [v for v, _ in vars_], "var_types": {v: ty for v, ty in vars_ if ty}, "expr": rhs}, line)

    def _parse_set_stmt(self, toks: list[Tok], line: int, *, already_stripped: bool = False) -> list[Stmt]:
        rest = toks if already_stripped else self._strip_prefix_suffix(toks, r"^set(?:\s+|$)", r"$")
        parts: list[list[Tok]] = []
        cur: list[Tok] = []
        for idx, t in enumerate(rest):
            if t.kind == "text" and ";" not in t.val:
                m = re.search(r"(?:,\s*(?:and(?:\s+|$))?|(?:\s+|^)and(?:\s+|$))$", t.val, flags=re.I)
                cur_has_to = any(x.kind == "text" and re.search(r"\bto\b", x.val, flags=re.I) for x in cur) or bool(
                    m and re.search(r"\bto\b", t.val[: m.start()], flags=re.I)
                )
                if m and cur_has_to and idx + 1 < len(rest) and rest[idx + 1].kind in ("var", "ref"):
                    has_to = False
                    for j in range(idx + 2, len(rest)):
                        if rest[j].kind == "text":
                            if re.search(r"\bto\b", rest[j].val, flags=re.I) and not re.match(r"^\s*if\b", rest[j].val, flags=re.I):
                                has_to = True
                                break
                            if "," in rest[j].val or ";" in rest[j].val:
                                break
                    if has_to:
                        pre = t.val[: m.start()].strip()
                        if pre:
                            cur.append(Tok("text", pre))
                        if cur:
                            parts.append(cur)
                            cur = []
                        continue
            cur.append(t)
        if cur:
            parts.append(cur)

        stmts: list[Stmt] = []
        for p in parts:
            lhs, rhs = self._split_keyword_pair(p, "to", line)
            lhs_txt = " ".join(t.val for t in lhs if t.kind == "text")
            if "'s" not in lhs_txt and "[" not in lhs_txt:
                targets = [t for t in lhs if t.kind in ("var", "ref")]
                non_sep = [t for t in lhs if t.kind == "text" and not re.match(r"^(?:[\s,]|and|the)*$", t.val, flags=re.I)]
                if len(targets) > 1 and not non_sep:
                    for tg in targets:
                        stmts.append(Stmt("set", {"target": [tg], "expr": rhs}, line))
                    continue
            stmts.append(Stmt("set", {"target": lhs, "expr": rhs}, line))
        return stmts

    def _parse_append_stmt(self, rest: list[Tok], line: int, *, sym: Symbol | None = None) -> Stmt:
        # Handle `Append to <var> <val_expr>` as well as `Append <val_expr> to <target>`
        if rest and rest[0].kind == "text" and re.match(r"^to(?:\s+the)?(?:\s+|$)", rest[0].val.strip(), flags=re.I):
            after_to_txt = re.sub(r"^to(?:\s+the)?(?:\s+|$)", "", rest[0].val.strip(), flags=re.I).strip()
            after_to = ([Tok("text", after_to_txt)] if after_to_txt else []) + rest[1:]
            if after_to and after_to[0].kind == "var" and len(after_to) >= 2:
                return Stmt("append", {"expr": after_to[1:], "target": [after_to[0]], "sym": sym}, line)
        val_toks, tgt_toks = self._split_keyword_pair(rest, "to", line, reverse=True)
        if val_toks and val_toks[-1].kind == "text":
            v = val_toks[-1].val.rstrip(",").strip()
            if v:
                val_toks[-1] = Tok("text", v)
            else:
                val_toks.pop()
        return Stmt("append", {"expr": val_toks, "target": tgt_toks, "sym": sym}, line)

    def _parse_prepend_stmt(self, rest: list[Tok], line: int, *, sym: Symbol | None = None) -> Stmt:
        val_toks, tgt_toks = self._split_keyword_pair(rest, "to", line)
        return Stmt("prepend", {"expr": val_toks, "target": tgt_toks, "sym": sym}, line)

    def _parse_inc_dec_stmt(self, toks: list[Tok], is_inc: bool, line: int) -> list[Stmt]:
        rest = self._strip_prefix_suffix(toks, r"^(?:increase|increment|advance|decrease|decrement)(?:\s+|$)", r"$")
        rest_txt = " ".join(t.val.lower() for t in rest if t.kind == "text")
        if is_inc and "to the next" in rest_txt and "by" not in rest_txt:
            vars_ = [t for t in rest if t.kind == "var"]
            if not vars_:
                raise CompileError(f"Expected `<var>` in Advance: {tok_str(rest)}", source=self.source, line=line)
            return [Stmt("inc", {"target": [vars_[0]], "expr": [Tok("text", "1")]}, line)]
        lhs, rhs = self._split_keyword_pair(rest, "by", line)
        vars_ = [t for t in lhs if t.kind == "var"]
        kind = "inc" if is_inc else "dec"
        if len(vars_) > 1:
            return [Stmt(kind, {"target": [v], "expr": rhs}, line) for v in vars_]
        return [Stmt(kind, {"target": lhs, "expr": rhs}, line)]

    def _parse_remove_stmt(self, rest: list[Tok], line: int, *, sym: Symbol | None = None) -> Stmt:
        txt = " ".join(t.val.lower() for t in rest if t.kind in ("text", "ref"))
        vars_ = [t.val for t in rest if t.kind == "var"]
        refs = [t for t in rest if t.kind == "ref"]
        if not vars_:
            raise CompileError(f"Expected target `<var>` in Remove: {tok_str(rest)}", source=self.source, line=line)
        m_first_n = re.search(r"\bfirst\s+(\d+)\b", txt)
        if m_first_n:
            return Stmt("remove_first", {"n": int(m_first_n.group(1)), "target": vars_[-1]}, line)
        if "first two" in txt:
            return Stmt("remove_first", {"n": 2, "target": vars_[-1]}, line)
        if "first three" in txt:
            return Stmt("remove_first", {"n": 3, "target": vars_[-1]}, line)
        if "first" in txt and ("code point" in txt or "item" in txt or "byte" in txt):
            return Stmt("remove_first", {"n": 1, "target": vars_[-1]}, line)
        if "last" in txt:
            return Stmt("remove_last", {"target": vars_[-1], "if_any": "if any" in txt, "sym": sym}, line)
        if "leading and trailing" in txt and "from" in txt:
            return Stmt("remove_trim", {"target": vars_[-1], "refs": refs}, line)
        if "all" in txt and "from" in txt:
            # `Remove all items from <list> that match <condition>` or `Remove all <ref> from <list>`
            after_from = self._strip_prefix_suffix(rest, r"^.*?\bfrom(?:\s+|$)", r"$")
            from_vars = [t.val for t in after_from if t.kind == "var"]
            tgt_var = from_vars[0] if from_vars else vars_[0]
            pred_var: str | None = None
            if len(from_vars) >= 2 and ("match" in txt or "satisfy" in txt or "satisfies" in txt):
                pred_var = from_vars[1]
            return Stmt("remove_all", {"target": tgt_var, "refs": refs, "pred_var": pred_var, "sym": sym}, line)
        raise CompileError(f"Unrecognized Remove statement: {tok_str(rest)}", source=self.source, line=line)

    def _parse_swap_stmt(self, toks: list[Tok], line: int) -> Stmt:
        rest = self._strip_prefix_suffix(toks, r"^swap(?:\s+|$)", r"$")
        a_toks, b_toks = self._split_keyword_pair(rest, "with", line)
        return Stmt("swap", {"a": a_toks, "b": b_toks}, line)
