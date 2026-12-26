"""Native Bikeshed DOM (`bikeshed.h.tree.Element`) loader, scope tracker, and inline tokenizer."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from html.parser import HTMLParser
from pathlib import Path
import re
from typing import Any

import bikeshed
import bikeshed.InputSource as BSInputSource
from bikeshed import h as bs_h
from bikeshed import lean as bs_lean
from bikeshed import messages as bs_messages
from bikeshed import retrieve as bs_retrieve
from bikeshed.h.tree import Element


class CompileError(Exception):
    """Fail-closed compiler diagnostic citing source file and line number."""

    def __init__(self, message: str, *, source: str = "", line: int = 0) -> None:
        self.source = source
        self.line = line
        self.raw_message = message
        prefix = ""
        if source and line:
            prefix = f"{source}:{line}: "
        elif source:
            prefix = f"{source}: "
        elif line:
            prefix = f"line {line}: "
        super().__init__(f"{prefix}{message}")


IGNORED_CLASSES: frozenset[str] = frozenset(
    {"note", "warning", "xxx", "example", "metadata", "non-normative", "informative", "domintro", "theorem"}
)
NON_INLINE_CONTAINER_TAGS: frozenset[str] = frozenset({"ol", "ul", "dl", "table", "hr", "div", "pre", "section"})
HEX_CHARS: frozenset[str] = frozenset("0123456789abcdefABCDEF")
HEADING_LEVELS: dict[str, int] = {"h2": 2, "h3": 3, "h4": 4, "h5": 5, "h6": 6}
WORD_NUMS: dict[str, int] = {
    "zero": 0,
    "one": 1,
    "two": 2,
    "three": 3,
    "four": 4,
    "five": 5,
    "six": 6,
    "seven": 7,
    "eight": 8,
    "nine": 9,
    "ten": 10,
}

# Lean 4.36 reserved keywords (including `let rec` and notation keywords) that cannot be used as bare binder names.
LEAN_KEYWORDS: frozenset[str] = frozenset(
    {
        "abbrev", "axiom", "by", "class", "continue", "def", "deriving", "do", "else", "end",
        "example", "extends", "for", "from", "fun", "have", "if", "import", "in",
        "inductive", "infix", "infixl", "infixr", "instance", "lemma", "let", "match",
        "mut", "namespace", "nomatch", "opaque", "open", "partial", "postfix", "prefix",
        "private", "protected", "rec", "return", "section", "set", "show", "sorry",
        "structure", "then", "theorem", "type", "universe", "variable", "where", "with",
    }
)


def sanitize_ident(name: str, *, upper_first: bool = False) -> str:
    """Convert a spec variable/identifier into a safe Lean 4 identifier, escaping keywords."""
    raw = name.strip()
    if not raw:
        return "x"
    # Preserve simple already-valid camelCase / snake_case identifiers while escaping keywords.
    if re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", raw):
        ident = (raw[0].upper() + raw[1:]) if upper_first else raw
        if ident in LEAN_KEYWORDS:
            return ident + "_"
        return ident
    parts = [part for part in re.split(r"[^A-Za-z0-9_]+", raw) if part]
    if not parts:
        return "x"
    res: list[str] = []
    for idx, part in enumerate(parts):
        if idx == 0 and not upper_first:
            if part.isupper():
                res.append(part.lower())
            else:
                res.append(part[0].lower() + part[1:])
        else:
            res.append(part if part[0].isupper() else part[0].upper() + part[1:])
    ident = "".join(res)
    if ident[0].isdigit():
        ident = "v_" + ident
    if ident in LEAN_KEYWORDS:
        ident += "_"
    return ident


def el_line(el: Element | None) -> int:
    if el is None:
        return 0
    raw = el.lineNumber or ""
    if not raw:
        cur = el.parent
        while cur is not None and not raw:
            raw = cur.lineNumber or ""
            cur = cur.parent
    head = raw.split(":", 1)[0].strip()
    return int(head) if head.isdigit() else 0


def el_classes(el: Element) -> set[str]:
    if not el.classes:
        return set()
    return {cls_name.lower() for cls_name in el.classes}


def _lean_attr_pair(key: str) -> tuple[str, str] | None:
    """Return `(data-lean*, bs-lean*)` pair when `key` names a Lean attribute, else `None`."""
    if key in ("data-lean", "bs-lean"):
        return ("data-lean", "bs-lean")
    if key.startswith("data-lean-"):
        return (key, "bs-lean-" + key[10:])
    if key.startswith("bs-lean-"):
        return ("data-lean-" + key[8:], key)
    return None


def el_attr(el: Element, key: str, default: str | None = None) -> str | None:
    pair = _lean_attr_pair(key)
    if pair is not None:
        data_key, bs_key = pair
        val = el.get(data_key)
        if val is not None:
            return val
        val = el.get(bs_key)
        return default if val is None else val
    val = el.get(key)
    return default if val is None else val


def el_has_attr(el: Element, key: str) -> bool:
    pair = _lean_attr_pair(key)
    if pair is not None:
        data_key, bs_key = pair
        return el.hasAttr(data_key) or el.hasAttr(bs_key)
    return el.hasAttr(key)


def el_has_lean_attr(el: Element) -> bool:
    """Return True if `el` carries any Lean opt-in attribute in `rareBs` or `attrs`, excluding ignore."""
    return bs_lean.elHasLeanOptInAttr(el)


def is_ignored(el: Element, ignored_classes: frozenset[str] = IGNORED_CLASSES) -> bool:
    if el.tag in ("script", "style", "pre"):
        return True
    if el.tag == "a" and el_attr(el, "data-link-type") == "biblio":
        return True
    if el_has_attr(el, "data-lean-ignore"):
        return True
    return bool(el_classes(el) & ignored_classes)


def is_note_ignored(el: Element, ignored_classes: frozenset[str] = IGNORED_CLASSES) -> bool:
    """Like `is_ignored`, used for skipping non-normative subtrees (not `data-lean-ignore`)."""
    if el.tag in ("script", "style", "pre"):
        return True
    if el.tag == "a" and el_attr(el, "data-link-type") == "biblio":
        return True
    return bool(el_classes(el) & ignored_classes)


def el_text(el: Element, ignored_classes: frozenset[str] = IGNORED_CLASSES) -> str:
    """Extract visible text from a Bikeshed native `Element`, skipping ignored subtrees."""
    parts: list[str] = []

    def walk(node: Element) -> None:
        for child in node.children:
            if isinstance(child, str):
                parts.append(child)
            elif not is_ignored(child, ignored_classes):
                walk(child)

    walk(el)
    return "".join(parts)


def el_raw_text(el: Element) -> str:
    """Extract all text from `el` without skipping note/example classes."""
    return el.textContent()


def direct_children(
    el: Element,
    tag: str,
    ignored_classes: frozenset[str] = IGNORED_CLASSES,
    *,
    include_lean_ignored: bool = False,
) -> list[Element]:
    out: list[Element] = []
    for child in el.children:
        if not isinstance(child, Element) or child.tag != tag:
            continue
        if include_lean_ignored:
            if is_note_ignored(child, ignored_classes):
                continue
        else:
            if is_ignored(child, ignored_classes):
                continue
        out.append(child)
    return out


def find_all(
    el: Element,
    tag: str,
    ignored_classes: frozenset[str] = IGNORED_CLASSES,
    *,
    stop_tags: frozenset[str] = frozenset(),
) -> list[Element]:
    out: list[Element] = []
    for child in el.children:
        if not isinstance(child, Element) or is_ignored(child, ignored_classes):
            continue
        if child.tag == tag:
            out.append(child)
        if child.tag not in stop_tags:
            out.extend(find_all(child, tag, ignored_classes, stop_tags=stop_tags))
    return out


def normalize_prose_quotes(s: str) -> str:
    """Normalize Bikeshed curly quotes/apostrophes and Unicode minus/dashes in prose."""
    return (
        s.replace("\u2019", "'")
        .replace("\u2018", "'")
        .replace("\u201c", '"')
        .replace("\u201d", '"')
        .replace("\u202f", " ")
        .replace("\u00a0", " ")
    )


def clean_whitespace(s: str) -> str:
    return re.sub(r"\s+", " ", normalize_prose_quotes(s)).strip()


def clean_whitespace_keep_edges(s: str) -> str:
    return re.sub(r"\s+", " ", normalize_prose_quotes(s))


def dfn_names(dfn: Element, ignored_classes: frozenset[str] = IGNORED_CLASSES) -> list[str]:
    """Return ordered deduplicated linking texts for a Bikeshed `<dfn>` element."""
    seen: set[str] = set()
    out: list[str] = []

    def add(raw: str) -> None:
        cleaned = clean_whitespace(raw)
        if cleaned and cleaned.lower() not in seen:
            seen.add(cleaned.lower())
            out.append(cleaned)

    primary = clean_whitespace(el_text(dfn, ignored_classes))
    if primary:
        add(primary)
    for attr in ("data-lt", "data-local-lt"):
        raw = el_attr(dfn, attr) or ""
        for item in raw.split("|"):
            add(item)
    return out


def dfn_old_ids(dfn: Element) -> list[str]:
    raw = dfn.get("bs-oldids") or ""
    return [part.strip() for part in raw.split(",") if part.strip()]


def lean_char(code_point: int) -> str:
    special = {
        0x00: "'\\x00'",
        0x09: "'\\t'",
        0x0A: "'\\n'",
        0x0D: "'\\r'",
        0x27: "'\\''",
        0x5C: "'\\\\'",
    }
    if code_point in special:
        return special[code_point]
    if 0x20 <= code_point <= 0x7E:
        return f"'{chr(code_point)}'"
    return f"Char.ofNat 0x{code_point:04X}"


def lean_str(s: str) -> str:
    out = ['"']
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif ord(ch) < 0x20 or ord(ch) == 0x7F:
            out.append(f"\\x{ord(ch):02x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


@dataclass
class LoadedSpec:
    spec: bikeshed.Spec
    root: Element
    ignored_classes: frozenset[str]
    source_name: str
    shortname: str
    base_urls: list[str]
    href_to_spec: dict[str, str]
    invariant_class: str = "invariant"
    theorem_class: str = "theorem"


def load_spec(
    source_path: Path | None = None,
    *,
    content: str | None = None,
    source_name: str = "<string>",
    extra_text_macros: list[tuple[str, str]] | None = None,
) -> LoadedSpec:
    """Parse Bikeshed input using `bikeshed.Spec` and return native DOM + resolved link metadata."""
    if not hasattr(bikeshed, "Spec"):
        raise CompileError(
            "Imported `bikeshed` lacks `Spec`; verify `--bikeshed-dir` points to the Bikeshed checkout."
        )
    if (source_path is None) == (content is None):
        raise ValueError("Provide exactly one of `source_path` or `content`.")

    import io as _io

    buffer = _io.StringIO()
    msg_state = bs_messages.MessagesState(
        silent=False,
        dieOn="nothing",
        printMode="plain",
        fh=buffer,
    )
    with bs_messages.usingMessageState(msg_state):
        if source_path is not None:
            spec = bikeshed.Spec(
                inputFilename=str(source_path),
                fileRequester=bs_retrieve.defaultRequester,
            )
            sname = source_path.name
        else:
            src = BSInputSource.StringInputSource(content or "", source_name)
            spec = bikeshed.Spec(
                inputSource=src,
                fileRequester=bs_retrieve.defaultRequester,
            )
            sname = source_name

        if not spec.valid:
            raise CompileError(f"Bikeshed failed to initialize spec:\n{buffer.getvalue()}", source=sname)

        assert spec.mdCommandLine is not None
        for k, v in (extra_text_macros or []):
            spec.mdCommandLine.addData("Text Macro", f"{k} {v}")

        spec.assembleDocument()
        spec.processDocument()

        fatal_count = msg_state.categoryCounts.get("fatal", 0)
        if fatal_count:
            fatal_lines = [
                lean_name
                for lean_name in buffer.getvalue().splitlines()
                if "FATAL" in lean_name
                or "Unknown Lean attribute" in lean_name
                or "Invalid lean-" in lean_name
                or "Invalid Lean-" in lean_name
                or "Lean-Import expects" in lean_name
                or 'lean-aliasing="both"' in lean_name
                or "Attribute 'data-lean-" in lean_name
                or "Attribute 'lean-" in lean_name
                or "Scoped '" in lean_name
                or "Opted-in theorem element" in lean_name
                or "Invariant element" in lean_name
                or "Lean opt-in attributes are not allowed on descendants of" in lean_name
                or "Element cannot have both" in lean_name
            ]
            if fatal_lines:
                raise CompileError(
                    "Bikeshed reported fatal errors:\n" + "\n".join(fatal_lines),
                    source=sname,
                )

        if spec.body is None:
            raise CompileError("Bikeshed produced an empty document body.", source=sname)

        main_el = bs_h.findFirstByTag(spec.body, "main")
        root = main_el if main_el is not None else spec.body
        informative_classes = frozenset(getattr(spec, "informativeClassSet", ()))
        shortname = (spec.md.shortname or spec.md.displayShortname or Path(sname).stem).lower()

        base_urls: list[str] = []
        for candidate in (spec.md.canonicalURL, spec.md.ED, spec.md.TR):
            if candidate and candidate.strip():
                base_url = candidate.strip().split("#", 1)[0]
                if base_url not in base_urls:
                    base_urls.append(base_url)
        if shortname in spec.refs.specs:
            spec_meta = spec.refs.specs[shortname]
            for key in ("current_url", "snapshot_url"):
                base_url = (spec_meta.get(key) or "").strip().split("#", 1)[0]
                if base_url and base_url not in base_urls:
                    base_urls.append(base_url)

        href_to_spec: dict[str, str] = {}
        ref_hints_script = spec.extraJC.scripts.get("ref-hints")
        ref_hints = getattr(getattr(ref_hints_script, "data", None), "refs", None)
        if isinstance(ref_hints, dict):
            for href_key, ref_obj in ref_hints.items():
                ref_url = getattr(ref_obj, "url", None) or href_key
                ref_spec = getattr(ref_obj, "spec", None) or getattr(ref_obj, "shortname", None) or ""
                if ref_url and ref_spec:
                    href_to_spec[ref_url] = str(ref_spec).lower()

        theorem_class = (getattr(spec.md, "theoremClass", None) or "theorem").lower()
        return LoadedSpec(
            spec=spec,
            root=root,
            ignored_classes=IGNORED_CLASSES | informative_classes | {theorem_class},
            source_name=sname,
            shortname=shortname,
            base_urls=base_urls,
            href_to_spec=href_to_spec,
            invariant_class=(getattr(spec.md, "invariantClass", None) or "invariant").lower(),
            theorem_class=theorem_class,
        )


@dataclass
class Tok:
    kind: str  # var, dfn, ref, code, cp, byte, text
    val: str
    meta: dict[str, str] = field(default_factory=dict)

    @property
    def lt(self) -> str:
        return normalize_prose_quotes(self.meta.get("bs-lt") or self.meta.get("data-lt") or "").strip()

    @property
    def href(self) -> str:
        return (self.meta.get("href") or "").strip()


# Match U+HHHH optionally followed by (c) or uppercase ASCII character name(s).
_UNICODE_CP_RE = re.compile(
    r"U\+([0-9A-Fa-f]{4,6})(?:\s+\(([^)]*)\)|(?:\s+(?:[A-Z][A-Z0-9-]{1,}|[A-Z](?=\s+[A-Z]))){1,5})?"
)
_BYTE_RE = re.compile(r"0x([0-9A-Fa-f]{2})(?:\s+\([^)]*\))?")


def _element_meta(el: Element) -> dict[str, str]:
    meta: dict[str, str] = {}
    if el.attrs:
        for k, v in el.attrs.items():
            meta[k] = v
    if el.bsLt is not None:
        meta["bs-lt"] = el.bsLt
    if el.bsLinkFor is not None:
        meta["bs-link-for"] = el.bsLinkFor
    if el.lineNumber is not None:
        meta["bs-line-number"] = el.lineNumber
    if el.rareBs:
        for k, v in el.rareBs.items():
            meta[k] = v
            if k == "bs-lean" and "data-lean" not in meta:
                meta["data-lean"] = v
            elif k.startswith("bs-lean-"):
                data_k = "data-lean-" + k[8:]
                if data_k not in meta:
                    meta[data_k] = v
    return meta


def _has_semantic_child(el: Element) -> bool:
    for child in el.children:
        if isinstance(child, Element):
            if child.tag in ("a", "dfn", "var", "code"):
                return True
            if _has_semantic_child(child):
                return True
    return False


def tokenize_inline(
    node: Element,
    ignored_classes: frozenset[str] = IGNORED_CLASSES,
) -> list[Tok]:
    """Flatten inline Bikeshed markup inside `<p>`, `<dt>`, `<li>`, etc. into typed `Tok`s."""
    raw: list[Tok] = []

    def walk_children(n: Element) -> None:
        for child in n.children:
            if isinstance(child, str):
                raw.append(Tok("text", child))
            else:
                walk_node(child)

    def walk_node(n: Element) -> None:
        child_tag = n.tag
        if child_tag in NON_INLINE_CONTAINER_TAGS or is_ignored(n, ignored_classes):
            return
        if child_tag == "span" and n.classes and "marker" in n.classes:
            return
        if child_tag == "var":
            raw.append(Tok("var", clean_whitespace(el_text(n, ignored_classes)), _element_meta(n)))
        elif child_tag == "dfn":
            # A `<dfn><var>x</var></dfn>` parameter definition acts as a `<var>` token in inline prose.
            only = n.hasOnlyChild()
            if only is not None and only.tag == "var" and not el_has_lean_attr(n):
                meta = _element_meta(only)
                meta["dfn-param"] = "1"
                raw.append(Tok("var", clean_whitespace(el_text(only, ignored_classes)), meta))
            else:
                raw.append(Tok("dfn", clean_whitespace(el_text(n, ignored_classes)), _element_meta(n)))
        elif child_tag == "a":
            if n.classes and "self-link" in n.classes:
                return
            raw.append(Tok("ref", clean_whitespace(el_text(n, ignored_classes)), _element_meta(n)))
        elif child_tag == "code":
            if _has_semantic_child(n):
                walk_children(n)
            else:
                raw.append(Tok("code", el_text(n, ignored_classes), _element_meta(n)))
        elif child_tag == "sup":
            raw.append(Tok("text", "^("))
            walk_children(n)
            raw.append(Tok("text", ")"))
        else:
            walk_children(n)

    walk_children(node)

    # Coalesce adjacent text tokens
    coalesced: list[Tok] = []
    for token in raw:
        if token.kind == "text" and coalesced and coalesced[-1].kind == "text":
            coalesced[-1].val += token.val
        else:
            coalesced.append(token)

    # Split out U+XXXX code point literals and 0xHH byte literals
    out: list[Tok] = []
    for token in coalesced:
        if token.kind != "text":
            out.append(token)
            continue
        text = clean_whitespace_keep_edges(token.val)
        pos = 0
        while pos < len(text):
            unicode_match = _UNICODE_CP_RE.search(text, pos)
            byte_match = _BYTE_RE.search(text, pos)
            match = None
            kind = ""
            if unicode_match and (not byte_match or unicode_match.start() <= byte_match.start()):
                match = unicode_match
                kind = "cp"
            elif byte_match:
                match = byte_match
                kind = "byte"
            if match is None:
                remaining = text[pos:].strip()
                if remaining:
                    out.append(Tok("text", text[pos:]))
                break
            if match.start() > pos:
                segment = text[pos:match.start()]
                if segment.strip():
                    out.append(Tok("text", segment))
            if kind == "cp":
                code_point_val = int(match.group(1), 16)
                out.append(Tok("cp", f"0x{code_point_val:04X}", {"int": str(code_point_val)}))
                pos = match.end()
            else:
                hex_part = match.group(1)
                after_hex = match.start() + 2 + len(hex_part)
                if after_hex < len(text) and text[after_hex] in HEX_CHARS:
                    while after_hex < len(text) and text[after_hex] in HEX_CHARS:
                        after_hex += 1
                    out.append(Tok("text", text[match.start():after_hex]))
                    pos = after_hex
                    continue
                byte_val = int(hex_part, 16)
                out.append(Tok("byte", f"0x{byte_val:02X}", {"int": str(byte_val)}))
                pos = match.end()

    # Unwrap literal quotes (`"<code>...</code>"`, `"<a>...</a>"`) and backtick byte strings (`` `<code>...</code>` ``)
    final: list[Tok] = []
    i = 0
    while i < len(out):
        token = out[i]
        if (
            token.kind == "text"
            and i + 1 < len(out)
            and out[i + 1].kind in ("code", "ref")
            and (token.val.rstrip().endswith('"') or (out[i + 1].kind == "code" and token.val.rstrip().endswith("`")))
        ):
            quote_char = token.val.rstrip()[-1]
            pre = token.val.rstrip()[:-1].strip()
            if pre:
                final.append(Tok("text", pre))
            next_tok = out[i + 1]
            if next_tok.kind == "code":
                code_meta = dict(next_tok.meta)
                code_meta["quoted"] = "backtick" if quote_char == "`" else "1"
                final.append(Tok("code", next_tok.val, code_meta))
            else:
                final.append(next_tok)
            if i + 2 < len(out) and out[i + 2].kind == "text" and out[i + 2].val.lstrip().startswith(quote_char):
                post = out[i + 2].val.lstrip()[1:]
                out[i + 2] = Tok("text", post)
                i += 2
                if post.strip():
                    continue
                i += 1
                continue
            i += 2
            continue
        if token.kind == "text":
            s = token.val.strip()
            if s:
                if (s.startswith('"') or s.startswith("`")) and final and final[-1].kind in ("code", "ref"):
                    s = s[1:].strip()
                if s:
                    final.append(Tok("text", s))
        else:
            final.append(token)
        i += 1
    return final


def tokens_to_str(tokens: list[Tok]) -> str:
    parts: list[str] = []
    for token in tokens:
        if token.kind == "var":
            parts.append(f"<{token.val}>")
        elif token.kind == "code":
            parts.append(f'"{token.val}"')
        elif token.kind == "cp":
            parts.append(f"cp({token.val})")
        elif token.kind == "byte":
            parts.append(f"byte({token.val})")
        elif token.kind == "ref":
            parts.append(f"[{token.val}->{token.href}]")
        elif token.kind == "dfn":
            parts.append(f"@{token.val}@")
        else:
            parts.append(token.val)
    return " ".join(parts)


@dataclass
class ActiveScope:
    opted_in: bool = False
    ignored: bool = False
    kind: str | None = None
    effect: str | None = None
    aliasing: str | None = None
    context_params: str | None = None
    elem_type: str | None = None
    params: str | None = None
    needs_equality: str | None = None
    needs_inhabited: str | None = None

    def child_from(self, el: Element) -> ActiveScope:
        if el_has_attr(el, "data-lean-ignore"):
            return ActiveScope(opted_in=False, ignored=True)
        has_lean = el_has_lean_attr(el)
        kind_attr = el_attr(el, "data-lean-kind")
        new_kind = kind_attr if kind_attr is not None else self.kind
        new_params = el_attr(el, "data-lean-params")
        if new_params is None and new_kind == self.kind:
            new_params = self.params
        eff_attr = el_attr(el, "data-lean-effect")
        alias_attr = el_attr(el, "data-lean-aliasing")
        context_attr = el_attr(el, "data-lean-context-params")
        ty_attr = el_attr(el, "data-lean-type")
        eq_attr = el_attr(el, "data-lean-needs-equality")
        inh_attr = el_attr(el, "data-lean-needs-inhabited")
        return ActiveScope(
            opted_in=self.opted_in or has_lean,
            ignored=self.ignored and not has_lean,
            kind=new_kind,
            effect=eff_attr if eff_attr is not None else self.effect,
            aliasing=alias_attr if alias_attr is not None else self.aliasing,
            context_params=context_attr if context_attr is not None else self.context_params,
            elem_type=ty_attr if ty_attr is not None else self.elem_type,
            params=new_params,
            needs_equality=eq_attr if eq_attr is not None else self.needs_equality,
            needs_inhabited=inh_attr if inh_attr is not None else self.needs_inhabited,
        )


@dataclass
class ScopedUnit:
    """A top-level DOM node inside an opted-in scope paired with its active Lean scope and following siblings."""

    el: Element
    scope: ActiveScope
    section_id: str
    following: list[Element] = field(default_factory=list)


def collect_opted_in_units(
    root: Element,
    ignored_classes: frozenset[str],
    *,
    invariant_class: str = "invariant",
) -> list[ScopedUnit]:
    """Walk `root` respecting `<section>` and flat `<h2>`..`<h6>` scopes and collect opted-in top-level units."""
    units: list[ScopedUnit] = []
    invariant_class_name = invariant_class.lower()

    def walk_container(container: Element, base_scope: ActiveScope, cur_sec: str) -> None:
        heading_stack: list[tuple[int, ActiveScope, str]] = []
        children = [child for child in container.children if isinstance(child, Element)]

        def cur_state() -> tuple[ActiveScope, str]:
            if heading_stack:
                _, scope, section_id = heading_stack[-1]
                return scope, section_id
            return base_scope, cur_sec

        for idx, ch in enumerate(children):
            tag = ch.tag
            if tag in HEADING_LEVELS:
                level = HEADING_LEVELS[tag]
                while heading_stack and heading_stack[-1][0] >= level:
                    heading_stack.pop()
                scope, _ = cur_state()
                section_id = el_attr(ch, "id") or cur_sec
                if el_has_attr(ch, "data-lean-ignore"):
                    heading_stack.append((level, ActiveScope(opted_in=False, ignored=True), section_id))
                elif el_has_attr(ch, "data-dfn-type"):
                    # Heading-hosted `<hN dfn>` / `<hN dfn algorithm>`: emit the heading itself
                    # as an opted-in unit without leaking its dfn attrs into section scope.
                    heading_stack.append((level, scope, section_id))
                    if scope.opted_in or el_has_lean_attr(ch) or el_attr(ch, "data-dfn-type") == "lean-invariant":
                        heading_following: list[Element] = []
                        if el_has_attr(ch, "data-algorithm") or el_attr(ch, "data-dfn-type") == "lean-invariant":
                            for next_el in children[idx + 1:]:
                                if next_el.tag in HEADING_LEVELS or next_el.tag in ("hr", "section"):
                                    break
                                if is_note_ignored(next_el, ignored_classes):
                                    continue
                                if el_has_attr(next_el, "data-lean-ignore"):
                                    continue
                                heading_following.append(next_el)
                        units.append(ScopedUnit(el=ch, scope=scope.child_from(ch), section_id=section_id, following=heading_following))
                elif el_has_lean_attr(ch):
                    heading_stack.append((level, scope.child_from(ch), section_id))
                else:
                    heading_stack.append((level, scope, section_id))
                continue

            if is_ignored(ch, ignored_classes):
                continue
            if tag in ("hr", "br", "figure", "figcaption", "details", "summary"):
                continue

            scope, section_id = cur_state()
            if tag == "section":
                walk_container(ch, scope.child_from(ch), el_attr(ch, "id") or section_id)
                continue
            if tag == "div" and not el_has_attr(ch, "data-algorithm") and invariant_class_name not in el_classes(ch):
                walk_container(ch, scope.child_from(ch), el_attr(ch, "id") or section_id)
                continue

            el_scope = scope.child_from(ch)
            is_invariant = (invariant_class_name in el_classes(ch)) and not scope.ignored
            # Check whether this element itself OR any descendant dfn is opted in.
            has_opted_dfn = any(
                el_has_lean_attr(dfn)
                or (el_attr(dfn, "data-dfn-type") == "lean-invariant" and not el_has_attr(dfn, "data-lean-ignore"))
                for dfn in find_all(ch, "dfn", ignored_classes, stop_tags=frozenset({"ol", "ul", "dl", "table"}))
            )
            if not (el_scope.opted_in or has_opted_dfn or is_invariant):
                continue

            # Collect following non-ignored sibling elements up to next heading/hr/div/section
            following: list[Element] = []
            for next_el in children[idx + 1:]:
                if next_el.tag in HEADING_LEVELS or next_el.tag in ("hr", "section"):
                    break
                if is_note_ignored(next_el, ignored_classes):
                    continue
                if el_has_attr(next_el, "data-lean-ignore"):
                    break
                following.append(next_el)

            units.append(ScopedUnit(el=ch, scope=el_scope, section_id=section_id, following=following))

    walk_container(root, ActiveScope(), "_top")
    return units


def collect_opted_in_theorems(
    root: Element,
    ignored_classes: frozenset[str],
    *,
    theorem_class: str = "theorem",
) -> list[Element]:
    """Collect explicitly opted-in `.theorem` elements in document order, respecting `lean-ignore` scopes."""
    theorem_classes = frozenset({"theorem", theorem_class.lower()})
    non_theorem_ignored = ignored_classes - theorem_classes
    out: list[Element] = []

    def walk(container: Element, suppressed: bool) -> None:
        heading_stack: list[tuple[int, bool]] = []
        for child in container.children:
            if not isinstance(child, Element):
                continue
            tag = child.tag
            if tag in HEADING_LEVELS:
                level = HEADING_LEVELS[tag]
                while heading_stack and heading_stack[-1][0] >= level:
                    heading_stack.pop()
                base_sup = heading_stack[-1][1] if heading_stack else suppressed
                if el_has_attr(child, "data-lean-ignore"):
                    heading_stack.append((level, True))
                elif el_has_lean_attr(child) and not el_has_attr(child, "data-dfn-type"):
                    heading_stack.append((level, False))
                else:
                    heading_stack.append((level, base_sup))
                continue

            cur_sup = heading_stack[-1][1] if heading_stack else suppressed
            if el_has_attr(child, "data-lean-ignore") or is_ignored(child, non_theorem_ignored):
                continue
            if cur_sup:
                continue

            if el_classes(child) & theorem_classes:
                if el_has_lean_attr(child):
                    out.append(child)
                continue

            walk(child, False)

    walk(root, False)
    return out


def collect_all_invariants(
    root: Element,
    ignored_classes: frozenset[str],
    *,
    invariant_class: str = "invariant",
) -> list[Element]:
    """Collect all non-ignored `.invariant` elements (standalone and inside lists) in document order."""
    invariant_classes = frozenset({"invariant", invariant_class.lower()})
    out: list[Element] = []

    def walk(container: Element, suppressed: bool) -> None:
        heading_stack: list[tuple[int, bool]] = []
        for child in container.children:
            if not isinstance(child, Element):
                continue
            tag = child.tag
            if tag in HEADING_LEVELS:
                level = HEADING_LEVELS[tag]
                while heading_stack and heading_stack[-1][0] >= level:
                    heading_stack.pop()
                base_sup = heading_stack[-1][1] if heading_stack else suppressed
                if el_has_attr(child, "data-lean-ignore"):
                    heading_stack.append((level, True))
                elif el_has_lean_attr(child) and not el_has_attr(child, "data-dfn-type"):
                    heading_stack.append((level, False))
                else:
                    heading_stack.append((level, base_sup))
                continue

            cur_sup = heading_stack[-1][1] if heading_stack else suppressed
            if el_has_attr(child, "data-lean-ignore") or is_ignored(child, ignored_classes):
                continue
            if cur_sup:
                continue

            if el_classes(child) & invariant_classes:
                out.append(child)
                continue

            walk(child, False)

    walk(root, False)
    return out


_HTML_VOID_TAGS = frozenset(
    {
        "area",
        "base",
        "br",
        "col",
        "embed",
        "hr",
        "img",
        "input",
        "link",
        "meta",
        "param",
        "source",
        "track",
        "wbr",
    }
)
_HTML_P_CLOSING_TAGS = frozenset(
    {
        "address",
        "article",
        "aside",
        "blockquote",
        "details",
        "div",
        "dl",
        "fieldset",
        "figcaption",
        "figure",
        "footer",
        "form",
        "h1",
        "h2",
        "h3",
        "h4",
        "h5",
        "h6",
        "header",
        "hgroup",
        "hr",
        "main",
        "menu",
        "nav",
        "ol",
        "p",
        "pre",
        "section",
        "table",
        "ul",
    }
)


def check_html_reflection_parity(
    html: str,
    manifest: Mapping[str, Any],
    *,
    source_name: str = "<string>",
    theorem_class: str = "theorem",
) -> None:
    """Verify serialized HTML reflects only public `data-lean-*` attrs on valid hosts and matches `manifest` 1-to-1."""
    theorem_classes = frozenset({"theorem", theorem_class.lower()})
    pub_attrs = bs_lean.PUBLIC_DATA_LEAN_ATTRS

    leaks: list[str] = []
    html_dfn_ids: set[str] = set()
    html_lean_dfns: dict[str, dict[str, str]] = {}
    html_anon_divs: dict[str, dict[str, str]] = {}

    class _ParityScanner(HTMLParser):
        def __init__(self) -> None:
            super().__init__(convert_charrefs=True)
            self._stack: list[tuple[str, bool]] = []

        def _in_theorem(self) -> bool:
            return any(is_theorem for _, is_theorem in self._stack)

        def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
            tag_lower = tag.lower()
            if tag_lower in _HTML_P_CLOSING_TAGS and self._stack and self._stack[-1][0] == "p":
                self._stack.pop()

            attr_dict = {k.lower(): ("" if v is None else v) for k, v in attrs}
            classes = {cls_name.lower() for cls_name in attr_dict.get("class", "").split() if cls_name}
            is_thm_here = bool(classes & theorem_classes)
            in_theorem = is_thm_here or self._in_theorem()

            internal_leaks = [
                k
                for k in attr_dict
                if k in ("lean", "bs-lean") or k.startswith(("lean-", "bs-lean-"))
            ]
            for k in internal_leaks:
                leaks.append(f"leaked internal attr {k!r} on <{tag_lower} id={attr_dict.get('id')!r}>")

            data_lean = {
                k: attr_dict[k]
                for k in sorted(attr_dict)
                if k == "data-lean" or k.startswith("data-lean-")
            }
            is_dfn_host = tag_lower == "dfn" or (tag_lower in HEADING_LEVELS and "data-dfn-type" in attr_dict)
            is_anonymous_algo = tag_lower == "div" and "data-algorithm" in attr_dict
            el_id = attr_dict.get("id", "")

            if is_dfn_host and el_id and not in_theorem:
                html_dfn_ids.add(el_id)

            if data_lean:
                for k in data_lean:
                    if k not in pub_attrs:
                        leaks.append(f"non-public attr {k!r} on <{tag_lower} id={el_id!r}>")
                if in_theorem:
                    leaks.append(f"data-lean attrs inside theorem element on <{tag_lower} id={el_id!r}>: {sorted(data_lean)}")
                elif is_dfn_host:
                    if not el_id:
                        leaks.append(f"<{tag_lower}> carries data-lean-* without an `id`: {sorted(data_lean)}")
                    else:
                        html_lean_dfns[el_id] = data_lean
                elif is_anonymous_algo:
                    anon_name = data_lean.get("data-lean-name", "").strip()
                    if not anon_name:
                        leaks.append(f"anonymous <div data-algorithm id={el_id!r}> carries data-lean-* without `data-lean-name`")
                    elif anon_name in html_anon_divs:
                        leaks.append(f"duplicate anonymous <div data-algorithm> `data-lean-name` {anon_name!r}")
                    else:
                        html_anon_divs[anon_name] = data_lean
                else:
                    leaks.append(f"invalid host <{tag_lower} id={el_id!r}> carries data-lean-*: {sorted(data_lean)}")

            if tag_lower not in _HTML_VOID_TAGS:
                self._stack.append((tag_lower, is_thm_here))

        def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
            self.handle_starttag(tag, attrs)
            tag_lower = tag.lower()
            if tag_lower not in _HTML_VOID_TAGS and self._stack and self._stack[-1][0] == tag_lower:
                self._stack.pop()

        def handle_endtag(self, tag: str) -> None:
            tag_lower = tag.lower()
            for idx in range(len(self._stack) - 1, -1, -1):
                if self._stack[idx][0] == tag_lower:
                    del self._stack[idx:]
                    break

    _ParityScanner().feed(html)

    symbols_raw = manifest.get("symbols")
    symbols: Mapping[str, Any] = symbols_raw if isinstance(symbols_raw, Mapping) else {}

    # 1. Exact 1-to-1 parity for `<dfn>` and `<h2..h6 data-dfn-type>` hosts (keyed by `id`).
    for section_id, actual in sorted(html_lean_dfns.items()):
        symbol = symbols.get(section_id)
        if not isinstance(symbol, Mapping):
            leaks.append(f"HTML #{section_id} has data-lean-* ({actual!r}) but is absent from manifest['symbols']")
            continue
        expected_raw = symbol.get("data_lean_attrs")
        expected = dict(sorted(expected_raw.items())) if isinstance(expected_raw, Mapping) else {}
        if actual != expected:
            leaks.append(
                f"HTML vs manifest `data_lean_attrs` mismatch on #{section_id}: HTML={actual!r}, manifest={expected!r}"
            )

    manifest_anon_by_name: dict[str, dict[str, str]] = {}
    for section_id, symbol in symbols.items():
        if not isinstance(symbol, Mapping):
            continue
        expected_raw = symbol.get("data_lean_attrs")
        expected = dict(sorted(expected_raw.items())) if isinstance(expected_raw, Mapping) else {}
        if section_id in html_dfn_ids:
            if expected and section_id not in html_lean_dfns:
                leaks.append(f"manifest symbol #{section_id} expects data_lean_attrs={expected!r} missing in HTML")
        elif expected:
            lean_name = str(symbol.get("lean_name") or "").strip()
            if not lean_name:
                leaks.append(f"non-dfn manifest symbol #{section_id} has data_lean_attrs without `lean_name`")
            elif lean_name in manifest_anon_by_name:
                leaks.append(f"duplicate non-dfn manifest symbol `lean_name` {lean_name!r}")
            else:
                manifest_anon_by_name[lean_name] = expected

    # 2. Exact 1-to-1 parity for anonymous `<div data-algorithm>` hosts (keyed by `data-lean-name`).
    for name, actual in sorted(html_anon_divs.items()):
        if name not in manifest_anon_by_name:
            leaks.append(f"HTML anonymous <div data-algorithm data-lean-name={name!r}> is absent from manifest['symbols']")
        elif actual != manifest_anon_by_name[name]:
            leaks.append(
                f"HTML vs manifest mismatch on anonymous <div data-algorithm> {name!r}: "
                f"HTML={actual!r}, manifest={manifest_anon_by_name[name]!r}"
            )
    for name, expected in sorted(manifest_anon_by_name.items()):
        if name not in html_anon_divs:
            leaks.append(
                f"manifest non-dfn symbol {name!r} expects data_lean_attrs={expected!r} with no matching anonymous <div data-algorithm> in HTML"
            )

    if leaks:
        raise CompileError(
            "HTML reflection parity check failed:\n  - " + "\n  - ".join(leaks),
            source=source_name,
        )


def extract_data_lean_attrs(el: Element) -> dict[str, str]:
    """Single source of truth for normalized HTML `data-lean-*` attributes."""
    return bs_lean.extractDataLeanAttrs(el)
