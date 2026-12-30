"""Comprehensive synthetic tests for `bikeshed2lean`.

Uses only fictional domain specs (widgets, gadgets, tokens, runes, blocks) —
zero real-world specification terms — and verifies generated Lean 4 code with
`lake --dir lean env lean` so every emitted definition, proof, and state
machine is mechanically typechecked.
"""

from __future__ import annotations

from html.parser import HTMLParser
import importlib.machinery
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from typing import Any
import unittest
from unittest import mock

B2L_DIR = Path(__file__).resolve().parent.parent
BS_DIR = B2L_DIR.parent / "bikeshed"
LEAN_DIR = B2L_DIR / "lean"
CLI_SCRIPT = B2L_DIR / "bikeshed2lean.py"
LAKE_BIN = Path(shutil.which("lake") or (Path.home() / ".elan" / "bin" / "lake"))


def _env_has_patched_bikeshed() -> bool:
    spec = importlib.util.find_spec("bikeshed")
    return bool(
        spec is not None
        and spec.submodule_search_locations
        and any((Path(location) / "lean.py").is_file() for location in spec.submodule_search_locations)
    )


_NEEDS_BIKESHED_DIR_ARG = not _env_has_patched_bikeshed()
if _NEEDS_BIKESHED_DIR_ARG and str(BS_DIR) not in sys.path:
    sys.path.insert(0, str(BS_DIR))
if importlib.util.find_spec("b2l") is None and str(B2L_DIR) not in sys.path:
    sys.path.insert(0, str(B2L_DIR))

from bikeshed.h import parser as bs_parser  # noqa: E402
from bikeshed import lean as bs_lean  # noqa: E402

from b2l import cli as b2l_cli  # noqa: E402
from b2l.compiler import SpecCompiler, write_or_check  # noqa: E402
from b2l.dom import CompileError, check_html_reflection_parity, find_all  # noqa: E402
from b2l.lake import BEGIN_DEPS_MARKER, END_DEPS_MARKER  # noqa: E402
from b2l.symbols import ParamSpec  # noqa: E402
from b2l.theorems import compile_theorems  # noqa: E402


SYNTH_HEADER_BASE = """\
<pre class='metadata'>
Title: {title}
Shortname: {shortname}
Level: none
Status: LS
ED: https://example.test/{shortname}/
Editor: Test Author
Abstract: Synthetic test spec.
Boilerplate: omit conformance, omit copyright, omit feedback-header, omit header, omit footer, omit issues-index, omit index, omit idl-index, omit property-index, omit references, omit status, omit toc
{extra_meta}
</pre>
"""


def make_spec(
    body: str,
    *,
    shortname: str = "widget",
    title: str = "Widget Spec",
    extra_meta: str = "",
    aliasing: str | None = "no-aliasing",
    include_aliasing_note: bool | None = None,
) -> str:
    meta = extra_meta.strip()
    if aliasing is not None and not re.search(r"^\s*Lean-Aliasing\s*:", meta, flags=re.M | re.I):
        meta = f"{meta}\nLean-Aliasing: {aliasing}".strip()
    want_note = (aliasing == "no-aliasing") if include_aliasing_note is None else include_aliasing_note
    note_html = "<p lean-aliasing-note>Values in this synthetic spec do not alias.</p>\n" if want_note else ""
    return SYNTH_HEADER_BASE.format(
        title=title,
        shortname=shortname,
        extra_meta=meta,
    ) + "\n" + note_html + body


def compile_spec_text(
    text: str,
    *,
    import_manifests: list[Path] | None = None,
    source_name: str = "synthetic.bs",
    output_path: Path | None = None,
    include_prelude_module: bool | None = None,
    lakefile_path: Path | None = None,
    env: dict[str, str] | None = None,
) -> tuple[str, dict[str, Any], str]:
    compiler = SpecCompiler(
        content=text,
        source_name=source_name,
        import_manifests=import_manifests,
        output_path=output_path,
        include_prelude_module=include_prelude_module,
        lakefile_path=lakefile_path,
        env=env,
    )
    try:
        lean_code, manifest = compiler.compile()
        html = compiler.loaded.spec.serialize() or ""
    finally:
        compiler.close()
    return lean_code, manifest, html


def _strip_module_header(lean_code: str) -> str:
    """Strip leading `module` / `public import ...` lines when splicing multiple specs into one Lean test file."""
    lines = lean_code.splitlines()
    i = 0
    while i < len(lines) and (
        not lines[i].strip()
        or lines[i].strip() == "module"
        or lines[i].startswith("public import ")
        or lines[i].startswith("import ")
    ):
        i += 1
    return "\n".join(lines[i:]) + "\n"


_LEAN_ENV_CACHE: tuple[str, str] | None = None


def _get_lean_env() -> tuple[str, str]:
    global _LEAN_ENV_CACHE
    if _LEAN_ENV_CACHE is not None:
        return _LEAN_ENV_CACHE
    res = subprocess.run(
        [str(LAKE_BIN), "--dir", str(LEAN_DIR), "env", "sh", "-c", 'printf "%s\\n%s" "$(command -v lean)" "$LEAN_PATH"'],
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    )
    lines = res.stdout.splitlines()
    if len(lines) < 2 or not lines[0].strip():
        raise RuntimeError(f"Failed to query Lean environment from lake: {res.stdout!r}\n{res.stderr}")
    _LEAN_ENV_CACHE = (lines[0].strip(), lines[1].strip())
    return _LEAN_ENV_CACHE


def typecheck_lean(
    lean_code: str,
    *,
    extra_files: dict[str, str] | None = None,
    checks: str | None = None,
) -> None:
    """Typecheck Lean code against the `Bikeshed2Lean` Lake environment.

    When `checks` is provided, `lean_code` is compiled as a standalone `.olean`
    module and `checks` is verified in a separate non-`module` consumer file
    importing `TestGenerated` (exercising both `module` exports and `#guard` checks).
    """
    lean_bin, base_lean_path = _get_lean_env()
    with tempfile.TemporaryDirectory(prefix="b2l_lean_test_") as temp_dir:
        temp_path = Path(temp_dir)
        for name, content in (extra_files or {}).items():
            path = temp_path / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")
        target = temp_path / "TestGenerated.lean"
        target.write_text(lean_code, encoding="utf-8")
        env = dict(os.environ)
        env["LEAN_PATH"] = f"{temp_path}{os.pathsep}{base_lean_path}" if base_lean_path else str(temp_path)
        cmd = [lean_bin, "-DwarningAsError=true"]
        if checks is not None:
            cmd.extend(["-R", str(temp_path), "-o", str(temp_path / "TestGenerated.olean")])
        cmd.append(str(target))
        res = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            env=env,
            timeout=120,
        )
        if res.returncode != 0:
            raise AssertionError(
                f"Lean typecheck failed (exit {res.returncode}):\n"
                f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}\n"
                f"--- GENERATED LEAN ---\n{lean_code}"
            )
        if checks is not None:
            checks_file = temp_path / "TestChecks.lean"
            checks_code = "import Bikeshed2Lean\nimport TestGenerated\n\n" + checks
            checks_file.write_text(checks_code, encoding="utf-8")
            result2 = subprocess.run(
                [lean_bin, "-DwarningAsError=true", str(checks_file)],
                capture_output=True,
                text=True,
                env=env,
                timeout=120,
            )
            if result2.returncode != 0:
                raise AssertionError(
                    f"Lean checks failed (exit {result2.returncode}):\n"
                    f"STDOUT:\n{result2.stdout}\nSTDERR:\n{result2.stderr}\n"
                    f"--- CHECKS ---\n{checks_code}"
                )


class TestSetsTablesStructs(unittest.TestCase):
    """Test sets, set families, constants, enums, lookup tables, structs, units, aliases."""

    def test_sets_constants_tables_structs_typecheck(self) -> None:
        bs_source = make_spec(
            """
<section lean>
<h2>Core Tokens</h2>

<p>A <dfn lean-kind="const" lean-type="Char">dash</dfn> is U+002D (-).</p>
<p>A <dfn lean-kind="const" lean-type="UInt8">zero byte</dfn> is 0x00.</p>
<p>A <dfn lean-kind="const" lean-type="Nat">max depth</dfn> is 42.</p>

<p>A <dfn lean-kind="set" lean-type="Char">digit rune</dfn> is a code point in the range U+0030 (0) to U+0039 (9), inclusive.</p>

<p>A <dfn lean-kind="set" lean-type="Char">small rune</dfn> is U+0021 (!), U+0024 ($), or a [=digit rune=].</p>

<p>A <dfn lean-kind="set" lean-type="Char">nonzero digit rune</dfn> is a [=digit rune=], excluding U+0030 (0).</p>

<p>A <dfn lean-kind="set" lean-type="UInt8">low byte</dfn> is a byte in the range 0x00 to 0x1F, inclusive, or 0x7F.</p>

<p>A <dfn lean-kind="set-family" lean-name="TokenBand">token band</dfn> is a set of code points.</p>
<p>A <dfn lean-kind="set" lean-ctor="base" lean-type="Char">base band</dfn> is a [=token band=] consisting of a [=digit rune=] or U+002D (-).</p>
<p>A <dfn lean-kind="set" lean-ctor="extended" lean-type="Char">extended band</dfn> is a [=token band=] consisting of a [=base band=] or U+002B (+).</p>

<p>A <dfn lean-kind="unit" lean-name="escapeAtom">escaped pair</dfn> is U+0025 (%) followed by two [=digit rune=]s.</p>

<p>A <dfn lean-kind="unit" lean-name="tokenAtom">token atom</dfn> is a [=small rune=] or an [=escaped pair=].</p>

<p>A <dfn lean-kind="struct" lean-name="Gadget">gadget</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn for="gadget">label</dfn></dt>
  <dd>A string, initially the empty string.</dd>
  <dt><dfn for="gadget">count</dfn></dt>
  <dd>A nonnegative integer, initially 0.</dd>
  <dt><dfn for="gadget">tag</dfn></dt>
  <dd>Null or a string, initially null.</dd>
  <dt><dfn for="gadget" lean-type="List Char">items</dfn></dt>
  <dd>A list of code points, initially empty.</dd>
  <dt><dfn for="gadget" lean-ignore>scratch</dfn></dt>
  <dd>Ignored.</dd>
</dl>

<p>To <dfn lean-kind="alias">check digit</dfn> of a code point <var>c</var>, check if it is a [=digit rune=].</p>

<table lean-kind="enum" lean-name="Color" lean-spec-name-fn="colorName">
  <thead><tr><th>Color</th><th>Name</th></tr></thead>
  <tbody>
    <tr><td><dfn>red</dfn></td><td>"<code>red</code>"</td></tr>
    <tr><td><dfn>blue sky</dfn></td><td>"<code>blue-sky</code>"</td></tr>
  </tbody>
</table>

<table lean-kind="lookup-table" lean-name="colorCode">
  <thead><tr><th>Name</th><th>Code</th></tr></thead>
  <tbody>
    <tr><td>"<code>red</code>"</td><td>10</td></tr>
    <tr><td>"<code>green</code>"</td><td>20</td></tr>
    <tr><td>"<code>none</code>"</td><td>null</td></tr>
  </tbody>
</table>

</section>
            """,
            extra_meta="""
Lean-Namespace: Synthetic
""",
        )
        lean_code, manifest, html = compile_spec_text(bs_source)

        self.assertIn("def dash : Char :=", lean_code)
        self.assertIn("def zeroByte : UInt8 :=", lean_code)
        self.assertIn("def maxDepth : Nat :=", lean_code)
        self.assertIn("def isDigitRune", lean_code)
        self.assertIn("def isSmallRune", lean_code)
        self.assertIn("def isNonzeroDigitRune", lean_code)
        self.assertIn("char != '0'", lean_code)
        self.assertIn("def isLowByte", lean_code)
        self.assertIn("inductive TokenBand", lean_code)
        self.assertIn("def TokenBand.contains", lean_code)
        self.assertIn("structure Gadget where", lean_code)
        self.assertNotIn("scratch", lean_code)
        self.assertIn("inductive Color", lean_code)
        self.assertIn("def Color.colorName", lean_code)
        self.assertIn("def colorCode", lean_code)
        self.assertIn("def checkDigit", lean_code)

        # Verify manifest parity with HTML data-lean-* attributes
        self.assertEqual(manifest["spec"], "widget")
        self.assertEqual(manifest["module"], "Synthetic.Generated")
        self.assertEqual(manifest["namespace"], "Synthetic")
        self.assertIn("token-band", manifest["symbols"])
        self.assertEqual([ctor["ctor"] for ctor in manifest["symbols"]["token-band"]["ctors"]], ["base", "extended"])
        self.assertIn("gadget", manifest["symbols"])
        self.assertEqual(
            [field["name"] for field in manifest["symbols"]["gadget"]["fields"]],
            ["label", "count", "tag", "items"],
        )
        self.assertIn("color-red", manifest["symbols"]) if "color-red" in manifest["symbols"] else self.assertIn("red", manifest["symbols"])
        # Non-<dfn> enum container symbols emit empty `data_lean_attrs` matching stripped HTML.
        self.assertEqual(manifest["symbols"]["lean-enum-color"]["data_lean_attrs"], {})
        self.assertNotIn("data-lean-spec-name-fn", html)
        self.assertNotIn("data-lean-ignore", html)
        self.assertNotIn("data-lean-alias-of", html)

        # Verify every generated definition typechecks cleanly in Lean 4.36 with -DwarningAsError=true!
        typecheck_lean(lean_code)


class TestGrammars(unittest.TestCase):
    """Test declarative grammar compilation including weighted measures, context params, switches, negative prefixes."""

    def test_grammar_rules_typecheck(self) -> None:
        bs_source = make_spec(
            """
<section lean>
<h2>Token Grammar</h2>

<p>A <dfn lean-kind="set" lean-type="Char">letter</dfn> is a code point in the range U+0061 (a) to U+007A (z), inclusive.</p>
<p>A <dfn lean-kind="set" lean-type="Char">numeral</dfn> is a code point in the range U+0030 (0) to U+0039 (9), inclusive.</p>
<p>A <dfn lean-kind="const" lean-type="String">magic prefix</dfn> is "<code>zap</code>".</p>

<p>The mode limit for a mode string is listed in the following table; for any other string it is 0.</p>
<table lean-kind="lookup-table" lean-name="modeLimit">
  <thead><tr><th>Mode</th><th>Limit</th></tr></thead>
  <tbody>
    <tr><td>"<code>fast</code>"</td><td>1</td></tr>
    <tr><td>"<code>slow</code>"</td><td>2</td></tr>
  </tbody>
</table>

<p>A <dfn lean-kind="grammar" lean-name="isWord">word</dfn> is one or more [=letter=]s.</p>

<p>A <dfn lean-kind="grammar" lean-name="isNumber">number</dfn> is a [=numeral=] followed by zero or more [=numeral=]s.</p>

<p>A <dfn lean-kind="grammar" lean-name="isSimplePair">simple pair</dfn> is a [=word=], followed by U+003A (:), optionally followed by a [=number=].</p>

<p>A <dfn lean-kind="grammar" lean-name="isDottedWords">dotted words</dfn> is one or more [=word=]s separated from each other by U+002E (.).</p>

<p>A <dfn lean-kind="grammar" lean-name="isNonMagicWord">non-magic word</dfn> is a [=word=] that does not start with [=magic prefix=].</p>

<p>A <dfn lean-kind="grammar" lean-name="isTagged" lean-context-params="mode : String">tagged</dfn> is either:</p>
<dl class="switch">
  <dt>If <var>mode</var> is "<code>fast</code>"</dt>
  <dd>a [=word=]</dd>
  <dt>Otherwise</dt>
  <dd>a [=simple pair=]</dd>
</dl>

<p>A <dfn lean-kind="grammar" lean-name="isSmallRange">small range</dfn> is a decimal integer between 0 and 255, inclusive.</p>

</section>
            """,
            extra_meta="""
Lean-Namespace: Synthetic
""",
        )
        lean_code, manifest, _ = compile_spec_text(bs_source)
        self.assertIn("def isWord", lean_code)
        self.assertIn("def isSimplePair", lean_code)
        self.assertIn("def isDottedWords", lean_code)
        self.assertIn("def isNonMagicWord", lean_code)
        self.assertIn("def isTagged (mode : String)", lean_code)
        self.assertIn("def isSmallRange", lean_code)
        typecheck_lean(lean_code)


class TestImperativeAlgorithms(unittest.TestCase):
    """Test imperative algorithms: pure, option, except, mut-pos, mut-queue, while/for, lean-ignore, Lean keywords."""

    def test_pure_mutpos_mutqueue_keywords_and_ignore_typecheck(self) -> None:
        bs_source = make_spec(
            """
<section lean>
<h2>Algorithms</h2>

<p>A <dfn lean-kind="set" lean-type="Char">blank</dfn> is U+0020 SPACE or U+0009 TAB.</p>
<p>A <dfn lean-kind="set" lean-type="Char">digit</dfn> is a code point in the range U+0030 (0) to U+0039 (9), inclusive.</p>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="pure" lean-params="from : Nat, end : Nat" lean-ret="Nat">sum bounds</dfn> given <var>from</var> and <var>end</var>:</p>
<ol>
  <li lean-ignore>Assert: <var>from</var> is valid in prose.</li>
  <li>Let <var>total</var> be <var>from</var>.</li>
  <li>Increment <var>total</var> by <var>end</var>.</li>
  <li>Return <var>total</var>.</li>
</ol>
</div>

<p>A <dfn lean-kind="set" lean-type="Char">upper letter</dfn> is a code point in the range U+0041 (A) to U+005A (Z), inclusive.</p>
<p>A <dfn lean-kind="set" lean-type="Char">lower letter</dfn> is a code point in the range U+0061 (a) to U+007A (z), inclusive.</p>
<div algorithm lean-name="lowercaseString" lean-params="(input : String)" lean-ret="String">
<p>To <dfn>lowercase string</dfn> a string <var>input</var>:</p>
<ol>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="mut-pos" lean-params="input : List Char, position : Nat" lean-ret="List Char">collect blanks</dfn> given a string <var>input</var> and a position variable <var>position</var>:</p>
<ol>
  <li>Let <var>result</var> be the empty list.</li>
  <li>While <var>position</var> does not point past the end of <var>input</var> and the code point at <var>position</var> within <var>input</var> is a [=blank=]:
    <p class="note">Termination: each iteration strictly decreases the number of remaining code points in <var>input</var>.</p>
    <ol>
      <li>Append the code point at <var>position</var> within <var>input</var> to <var>result</var>.</li>
      <li>Advance <var>position</var> to the next code point.</li>
    </ol>
  </li>
  <li>Return <var>result</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="mut-pos" lean-params="input : List Char, position : Nat" lean-ret="Unit">skip blanks</dfn> given a string <var>input</var> and a position variable <var>position</var>:</p>
<ol>
  <li>[=Collect blanks=] from <var>input</var> given <var>position</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="pure" lean-params="queue : List Char" lean-ret="Option Char">pop non blank</dfn> given a queue <var>queue</var>:</p>
<ol>
  <li>If <var>queue</var> is empty, then return null.</li>
  <li>Let <var>item</var> be the result of dequeuing from <var>queue</var>.</li>
  <li>If <var>item</var> is a [=blank=], then return null.</li>
  <li>Return <var>item</var>.</li>
</ol>
</div>

<p>To <dfn lean-kind="algorithm" lean-effect="mut-queue" lean-manual="Bikeshed2Lean.QueueConsumer.run" lean-params="{α β E : Type} (c : Bikeshed2Lean.QueueConsumer α β E) (q : List α)" lean-ret="List β × Option E × List α">drive consumer</dfn> on a queue, run the consumer.</p>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="pure" lean-params="(queue : List Char) (consumer : Bikeshed2Lean.QueueConsumer Char Char Unit)" lean-ret="List Char">drain queue</dfn> given <var>queue</var> and <var>consumer</var>:</p>
<ol>
  <li>Let <var>output</var> be the empty list.</li>
  <li>While <var>queue</var> is not empty:
    <p class="note">Termination: Each iteration strictly decreases the length of <var>queue</var> plus 1 if <var>stepErr</var> is non-null.</p>
    <ol>
      <li>Let <var>stepErr</var> be the result of [=drive consumer=] on <var>queue</var> with <var>consumer</var> into <var>output</var>.</li>
      <li>If <var>stepErr</var> is null, then break.</li>
    </ol>
  </li>
  <li>Return <var>output</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="pure" lean-params="items : List Nat" lean-ret="Nat">count positives</dfn> given a list <var>items</var>:</p>
<ol>
  <li>Let <var>acc</var> be 0.</li>
  <li>For each <var>n</var> of <var>items</var>:
    <ol>
      <li>If <var>n</var> is greater than 0, then increment <var>acc</var> by 1.</li>
    </ol>
  </li>
  <li>Return <var>acc</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="pure" lean-params="n : Int" lean-ret="Nat">countdown</dfn> given <var>n</var>:</p>
<ol>
  <li>Let <var>steps</var> be 0.</li>
  <li>While true:
    <p class="note">Termination: each iteration strictly decreases <var>n</var>.</p>
    <ol>
      <li>If <var>n</var> is less than or equal to 0, then return <var>steps</var>.</li>
      <li>Increment <var>steps</var> by 1.</li>
      <li>Decrement <var>n</var> by 1.</li>
    </ol>
  </li>
</ol>
</div>

<div algorithm="inline getter" lean lean-kind="algorithm" lean-name="getStepsPlus" lean-effect="pure" lean-params="(n : Nat)" lean-ret="Nat">
<p>The inline getter steps are to return <var>n</var> plus 1.</p>
</div>

<div algorithm="inline decl" lean lean-kind="algorithm" lean-name="isAllBlanks" lean-params="(s : String)" lean-ret="Bool">
<p>An inline predicate whose code points are all [=blank=].</p>
</div>

<div algorithm="anon block" lean lean-kind="algorithm" lean-name="replaceThird" lean-effect="pure" lean-params="(s : String)" lean-ret="String">
<p>To transform <var>s</var>:</p>
<ol>
  <li>Replace the third code point in <var>s</var> with U+003A (:).</li>
  <li>Return <var>s</var>.</li>
</ol>
</div>

<hr>

<p>To <dfn id="base-add" lean-kind="algorithm" lean-effect="pure" lean-params="(x : Nat)" lean-ret="Nat">bump one</dfn> given <var>x</var>, return <var>x</var> + 1.</p>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="pure" lean-params="(x : Nat)" lean-ret="Nat">apply bump</dfn> given <var>x</var>:</p>
<ol>
  <li>Return the result of [=bump one=] with <var>x</var>.</li>
</ol>
</div>

<p>A <dfn lean-kind="algorithm" lean-manual="List.contains" lean-params="{α : Type} [BEq α] (xs : List α) (x : α)" lean-ret="Bool">contains</dfn> check.</p>
<p>A <dfn lean-kind="algorithm" lean-manual="List.length" lean-params="{α : Type} (xs : List α)" lean-ret="Nat">size</dfn> helper.</p>
<p>A <dfn lean-kind="algorithm" lean-manual="fun a b => List.range' a (b - a)" lean-params="(a : Nat) (b : Nat)" lean-ret="List Nat">the range</dfn> helper.</p>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="pure" lean-params="(a : List Char) (b : List Char)" lean-ret="Bool">starts same</dfn> given <var>a</var> and <var>b</var>:</p>
<ol>
  <li>If <var>a</var>'s [=size=] is zero, then return true.</li>
  <li>If <var>b</var> [=contains=] U+0020 SPACE, then return true.</li>
  <li>Return false.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="pure" lean-params="(a : List Char) (b : List Char)" lean-ret="Bool">check binary pred</dfn> given <var>a</var> and <var>b</var>:</p>
<ol>
  <li>If <var>b</var> is a [=starts same=] of <var>a</var>, then return true.</li>
  <li>Return false.</li>
</ol>
</div>

<p>To get <dfn lean-kind="algorithm" lean-name="listIndices" lean-params="{α : Type} (list : List α)" lean-ret="List Nat">the indices</dfn> of a list, return [=the range=] from 0 to the list's [=size=], exclusive.</p>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="pure" lean-params="(list : List String) (separator : Option String := none)" lean-ret="String">join strings</dfn> given <var>list</var> and <var>separator</var>:</p>
<ol>
  <li>Return the string whose contents are <var>list</var>'s items, in order, separated from each other by <var>separator</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="mut-pos" lean-params="(_cond : Char → Bool) (input : String) (position : Nat)" lean-ret="String">collect matching</dfn> given <var>cond</var>, <var>input</var>, and <var>position</var>:</p>
<ol>
  <li>Let <var>result</var> be the empty string.</li>
  <li>While <var>position</var> does not point past the end of <var>input</var> and the code point at <var>position</var> within <var>input</var> is a [=blank=]:
    <p class="note">Termination: Each iteration strictly decreases remaining code points in <var>input</var>.</p>
    <ol>
      <li>Append that code point to <var>result</var>.</li>
      <li>Advance <var>position</var> to the next code point.</li>
    </ol>
  </li>
  <li>Return <var>result</var>.</li>
</ol>
</div>

<p>To <dfn lean-kind="algorithm" lean-name="skipBlanksDecl" lean-effect="mut-pos" lean-params="(input : String) (position : Nat)" lean-ret="Unit">skip blanks decl</dfn> within a string <var>input</var> given a position variable <var>position</var>, [=collect matching=] that are [=blank=] from <var>input</var> given <var>position</var>. The collected items are discarded.</p>

<p>To <dfn lean-kind="algorithm" lean-name="bagCreate" lean-params="{α : Type} [BEq α] (input : List α)" lean-ret="List α">bag create</dfn> from <var>input</var>:</p>
<ol>
  <li>Let <var>result</var> be an empty list.</li>
  <li>For each <var>item</var> of <var>input</var>:
    <ol>
      <li>[=bag append=] <var>item</var> to <var>result</var>.</li>
    </ol>
  </li>
  <li>Return <var>result</var>.</li>
</ol>

<p>To <dfn lean-kind="algorithm" lean-name="bagAppend" lean-params="{α : Type} [BEq α] (bag : List α) (item : α)" lean-ret="List α">bag append</dfn> to a bag <var>bag</var>, updating <var>bag</var>:</p>
<ol>
  <li>If <var>bag</var> [=contains=] <var>item</var>, then return <var>bag</var>.</li>
  <li>Append <var>item</var> to <var>bag</var>.</li>
  <li>Return <var>bag</var>.</li>
</ol>

<p>To <dfn lean-kind="algorithm" lean-name="bagRemove" lean-params="{α : Type} (list : List α) (condition : α → Bool)" lean-ret="List α">bag remove</dfn> from <var>list</var>, updating <var>list</var>:</p>
<ol>
  <li>Remove all items from <var>list</var> that match <var>condition</var>, or do nothing if none do.</li>
  <li>Return <var>list</var>.</li>
</ol>

<div algorithm lean-name="bagSubset" lean-params="{α : Type} [BEq α] (sub : List α) (sup : List α)" lean-ret="Bool">
<p>A bag <var>sub</var> is a <dfn>bag subset</dfn> of <var>sup</var>:</p>
<ol>
  <li>For each <var>item</var> of <var>sub</var>:
    <ol>
      <li>If <var>sup</var> does not [=contains=] <var>item</var>, then return false.</li>
    </ol>
  </li>
  <li>Return true.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-name="pairLookup" lean-params="{κ ν : Type} [BEq κ] (entries : List (κ × ν)) (key : κ)" lean-ret="Option ν">pair lookup</dfn> in <var>entries</var> for <var>key</var>:</p>
<ol>
  <li>If <var>entries</var> does not [=contains=] <var>key</var>, then return null.</li>
  <li>Return the value of the entry in <var>entries</var> whose key equals <var>key</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-name="hasDupCheck" lean-params="{α : Type} [BEq α] (list : List α)" lean-ret="Bool">has dup check</dfn> on <var>list</var>:</p>
<ol>
  <li>Let <var>seen</var> be an empty list.</li>
  <li>For each <var>item</var> of <var>list</var>:
    <ol>
      <li>If <var>seen</var> [=contains=] <var>item</var>, then return true.</li>
      <li>Append <var>item</var> to <var>seen</var>.</li>
    </ol>
  </li>
  <li>Return false.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-name="unitSlice" lean-params="(start : Nat) (length : Nat) (s : String)" lean-ret="String">unit slice</dfn> from <var>start</var> with length <var>length</var> within <var>s</var>:</p>
<ol>
  <li>Let <var>result</var> be the empty string.</li>
  <li>For each <var>i</var> in [=the range=] from <var>start</var> to <var>start</var> + <var>length</var>, exclusive:
    <ol>
      <li>Append the <var>i</var>th code unit of <var>s</var> to <var>result</var>.</li>
    </ol>
  </li>
  <li>Return <var>result</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-name="joinOptSep" lean-params="(list : List String) (separator : Option String := none)" lean-ret="String">join opt sep</dfn> given <var>list</var> and <var>separator</var>:</p>
<ol>
  <li>If <var>separator</var> is not given, then set <var>separator</var> to the empty string.</li>
  <li>Return the string whose contents are <var>list</var>'s items, in order, separated from each other by <var>separator</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-name="subArithCheck" lean-params="(s : List Nat) (i : Int)" lean-ret="Int">sub arith check</dfn> given <var>s</var> and <var>i</var>:</p>
<ol>
  <li>Let <var>idx</var> be <var>s</var>'s [=size=] &minus; <var>i</var>.</li>
  <li>If <var>idx</var> is less than 0, then return 0.</li>
  <li>Return <var>idx</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="mut-pos" lean-params="(condition : Char → Bool) (input : String) (position : Nat)" lean-ret="String">collect pred</dfn> meeting <var>condition</var> from <var>input</var> given <var>position</var>:</p>
<ol>
  <li>Let <var>result</var> be the empty string.</li>
  <li>While <var>position</var> does not point past the end of <var>input</var> and the code point at <var>position</var> within <var>input</var> meets the condition <var>condition</var>:
    <p class="note">Termination: each iteration strictly decreases the number of remaining code points in <var>input</var>.</p>
    <ol>
      <li>Append that code point to <var>result</var>.</li>
      <li>Advance <var>position</var> by 1.</li>
    </ol>
  </li>
  <li>Return <var>result</var>.</li>
</ol>
</div>

<p>To <dfn lean-kind="algorithm" lean-name="skipBlankPred" lean-effect="mut-pos" lean-params="(input : String) (position : Nat)" lean-ret="Unit">skip blank pred</dfn> within <var>input</var> given <var>position</var>, [=collect pred=] that are [=blank=] from <var>input</var> given <var>position</var>.</p>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-name="splitStrictSynth" lean-params="(input : String) (delimiter : Char)" lean-ret="List String">split strict synth</dfn> <var>input</var> on <var>delimiter</var>:</p>
<ol>
  <li>Let <var>position</var> be a position variable for <var>input</var>.</li>
  <li>Let <var>tokens</var> be a list of strings, initially empty.</li>
  <li>Let <var>token</var> be the result of [=collect pred=] that are not equal to <var>delimiter</var> from <var>input</var>, given <var>position</var>.</li>
  <li>Append <var>token</var> to <var>tokens</var>.</li>
  <li>While <var>position</var> is not past the end of <var>input</var>:
    <p class="note">Termination: each iteration strictly decreases the number of remaining code points in <var>input</var>.</p>
    <ol>
      <li>Advance <var>position</var> by 1.</li>
      <li>Let <var>token</var> be the result of [=collect pred=] that are not equal to <var>delimiter</var> from <var>input</var>, given <var>position</var>.</li>
      <li>Append <var>token</var> to <var>tokens</var>.</li>
    </ol>
  </li>
  <li>Return <var>tokens</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-name="splitBlanksSynth" lean-params="(input : String)" lean-ret="List String">split blanks synth</dfn> <var>input</var>:</p>
<ol>
  <li>Let <var>position</var> be a position variable for <var>input</var>.</li>
  <li>Let <var>tokens</var> be a list of strings, initially empty.</li>
  <li>[=Skip blank pred=] within <var>input</var> given <var>position</var>.</li>
  <li>While <var>position</var> is not past the end of <var>input</var>:
    <p class="note">Termination: each iteration strictly decreases the number of remaining code points in <var>input</var>.</p>
    <ol>
      <li>Let <var>token</var> be the result of [=collect pred=] that are not [=blank=] from <var>input</var>, given <var>position</var>.</li>
      <li>Append <var>token</var> to <var>tokens</var>.</li>
      <li>[=Skip blank pred=] within <var>input</var> given <var>position</var>.</li>
    </ol>
  </li>
  <li>Return <var>tokens</var>.</li>
</ol>
</div>

<p>To <dfn lean-kind="algorithm" lean-name="sliceSub" lean-params="(_start : Nat) (_length : Nat) (s : String)" lean-ret="String">slice sub</dfn> from <var>start</var> with length <var>length</var> within <var>s</var>, return <var>s</var>.</p>

<p>The <dfn lean-kind="algorithm" lean-name="sliceByPos" lean-params="(start : Nat) (end_ : Nat) (s : String)" lean-ret="String">slice by pos</dfn> from <var>start</var> to <var>end</var> within <var>s</var> is the [=slice sub=] from <var>start</var> with length <var>end</var> &minus; <var>start</var> within <var>s</var>.</p>

</section>
            """,
            extra_meta="""
Lean-Namespace: Synthetic
""",
        )
        lean_code, manifest, _ = compile_spec_text(bs_source)
        # Lean keyword variables `from` and `end` must be sanitized
        self.assertIn("from_", lean_code)
        self.assertIn("end_", lean_code)
        self.assertIn("(sliceSub (_start := start) (_length := (end_ - start)) (s := s))", lean_code)
        self.assertIn("popNonBlank", lean_code)
        self.assertIn("def applyBump", lean_code)
        self.assertIn("Bikeshed2Lean.replaceAt", lean_code)
        self.assertIn("String.intercalate", lean_code)
        self.assertIn("def bagRemove", lean_code)
        self.assertIn("def bagSubset", lean_code)
        self.assertIn("def pairLookup", lean_code)
        self.assertIn("Bikeshed2Lean.fromUTF16CodeUnits", lean_code)
        self.assertIn("def splitStrictSynth", lean_code)
        self.assertIn("def splitBlanksSynth", lean_code)
        # Forward reference: bagAppend must be emitted BEFORE bagCreate!
        self.assertLess(lean_code.index("def bagAppend"), lean_code.index("def bagCreate"))
        self.assertIn("def sliceByPos", lean_code)
        self.assertIn("def skipBlanksDecl", lean_code)
        # Verify runtime semantics by definitional equality (`rfl`):
        # 1) linked negation `does not contain` in `bagDiff`
        # 2) unpaired 0xD800..0xDFFF UTF-16 code units decode to U+FFFD
        semantic_checks = (
            "\n"
            'example : Bikeshed2Lean.fromUTF16CodeUnits [0xD83D] = String.ofList [Char.ofNat 0xFFFD] := rfl\n'
            'example : Bikeshed2Lean.fromUTF16CodeUnits [0xD83D, 0xDC7D] = String.ofList [Char.ofNat 0x1F47D] := rfl\n'
        )
        typecheck_lean(lean_code, checks=semantic_checks)


class TestStateMachine(unittest.TestCase):
    """Test polymorphic `StepM` / `StateStepProgress` / `runStateMachine` compilation."""

    def test_state_machine_typechecks(self) -> None:
        bs_source = make_spec(
            """
<section lean>
<h2>Toy Machine</h2>

<table lean-kind="enum" lean-name="ToyErr">
  <thead><tr><th>Error</th></tr></thead>
  <tbody>
    <tr><td><dfn>bad token</dfn></td></tr>
  </tbody>
</table>

<p>A <dfn lean-kind="struct" lean-name="ToyOut">toy out</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn for="toy out">count</dfn></dt>
  <dd>A nonnegative integer, initially 0.</dd>
</dl>

<table lean-kind="enum" lean-name="ToyState">
  <thead><tr><th>State</th></tr></thead>
  <tbody>
    <tr><td><dfn>start state</dfn></td></tr>
    <tr><td><dfn>alt start state</dfn></td></tr>
    <tr><td><dfn>body state</dfn></td></tr>
  </tbody>
</table>

<p>A <dfn id="alpha-rune" lean-kind="set" lean-type="Char">alpha</dfn> is a code point in the range U+0061 (a) to U+007A (z), inclusive.</p>

<div algorithm lean-kind="state-machine" lean-state-type="ToyState" lean-params="input : List Char" lean-ret="Option ToyOut">
<p>To <dfn lean-name="runToy">run the toy machine</dfn> given <var>input</var>:</p>
<ol>
  <li>Let <var>out</var> be a new [=toy out=].</li>
  <li>Let <var>state</var> be [=start state=].</li>
  <li>Keep running the following state machine by switching on <var>state</var>:
    <p class="note">Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: start state = 1, alt start state = 1, body state = 0.</p>
    <dl class="switch">
      <dt>[=start state=]</dt>
      <dt>[=alt start state=]</dt>
      <dd>
        <ol>
          <li>If <var>c</var> is an [=alpha=], then set <var>state</var> to [=body state=] and decrease <var>pointer</var> by 1.</li>
          <li>Otherwise, [=bad token=] validation error and return failure.</li>
        </ol>
      </dd>
      <dt>[=body state=]</dt>
      <dd>
        <ol>
          <li>If <var>c</var> is the EOF code point, then return <var>out</var>.</li>
          <li>If <var>c</var> is an [=alpha=], then increment <var>out</var>'s [=toy out/count=] by 1.</li>
          <li>Otherwise, [=bad token=] validation error and return failure.</li>
        </ol>
      </dd>
    </dl>
  </li>
  <li>Return <var>out</var>.</li>
</ol>
</div>

</section>
            """,
            extra_meta="""
Lean-Namespace: Synthetic
""",
        )
        lean_code, manifest, _ = compile_spec_text(bs_source)
        self.assertIn("inductive ToyState", lean_code)
        self.assertIn("def ToyState.rank", lean_code)
        self.assertIn("Bikeshed2Lean.StepM", lean_code)
        self.assertIn("Bikeshed2Lean.runStateMachine", lean_code)
        self.assertIn("def runToy (input : List Char)", lean_code)
        typecheck_lean(lean_code)


class TestCrossSpecAndCLI(unittest.TestCase):
    """Test two-spec manifest export/import, HTML data-lean-* parity, --check, and fail-closed errors."""

    def test_cross_spec_manifest_import_and_html_parity(self) -> None:
        base_bs_source = make_spec(
            """
<section lean>
<h2>Base Primitives</h2>
<p>A <dfn lean-kind="set" lean-type="Char">rune digit</dfn> is a code point in the range U+0030 (0) to U+0039 (9), inclusive, or in the range U+0061 (a) to U+0066 (f), inclusive.</p>
<p>A <dfn lean-kind="struct" lean-name="PairBox">pair box</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn for="pair box">left</dfn></dt>
  <dd>A nonnegative integer, initially 0.</dd>
  <dt><dfn for="pair box">right</dfn></dt>
  <dd>A nonnegative integer, initially 0.</dd>
</dl>
<p>To <dfn lean-kind="algorithm" lean-manual="SyntheticBase.Prelude.doubleVal" lean-params="x : Nat" lean-ret="Nat">double value</dfn> given <var>x</var>, multiply by two.</p>
</section>
            """,
            shortname="base-spec",
            title="Base Spec",
            extra_meta="""
Lean-Namespace: SyntheticBase
""",
        )

        downstream_bs_source = make_spec(
            """
<pre class="anchors">
urlPrefix: https://example.test/base-spec/; spec: base-spec; type: dfn;
    text: rune digit; url: #rune-digit
    text: pair box; url: #pair-box
    text: left; for: pair box; url: #pair-box-left
    text: right; for: pair box; url: #pair-box-right
    text: double value; url: #double-value
</pre>
<section lean>
<h2>Downstream Consumers</h2>
<p>A <dfn lean-kind="set" lean-type="Char">rune or dot</dfn> is a [=rune digit=] or U+002E (.).</p>

<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="pure" lean-params="b : SyntheticBase.PairBox" lean-ret="Nat">sum doubled</dfn> given a [=pair box=] <var>b</var>:</p>
<ol>
  <li>Let <var>x</var> be the result of [=double value=] with <var>b</var>'s [=pair box/left=].</li>
  <li>Increment <var>x</var> by <var>b</var>'s [=pair box/right=].</li>
  <li>Return <var>x</var>.</li>
</ol>
</div>
</section>
            """,
            shortname="down-spec",
            title="Downstream Spec",
            extra_meta="""
Lean-Namespace: SyntheticDown
""",
        )

        with tempfile.TemporaryDirectory(prefix="b2l_xspec_") as temp_dir:
            temp_path = Path(temp_dir)
            base_bs_path = temp_path / "base.bs"
            base_lean_path = temp_path / "Base.lean"
            base_manifest_path = temp_path / "base.manifest.json"
            base_bs_path.write_text(base_bs_source, encoding="utf-8")

            extra_bs_args = ["--bikeshed-dir", str(BS_DIR)] if _NEEDS_BIKESHED_DIR_ARG else []

            # Run CLI on base spec
            result1 = subprocess.run(
                [
                    sys.executable,
                    str(CLI_SCRIPT),
                    "--input",
                    str(base_bs_path),
                    "--output",
                    str(base_lean_path),
                    "--manifest-out",
                    str(base_manifest_path),
                    *extra_bs_args,
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(result1.returncode, 0, f"Base CLI failed:\n{result1.stdout}\n{result1.stderr}")
            self.assertTrue(base_lean_path.is_file())
            self.assertTrue(base_manifest_path.is_file())

            # Verify --check passes when unchanged
            res_check_ok = subprocess.run(
                [
                    sys.executable,
                    str(CLI_SCRIPT),
                    "--input",
                    str(base_bs_path),
                    "--output",
                    str(base_lean_path),
                    "--manifest-out",
                    str(base_manifest_path),
                    "--check",
                    *extra_bs_args,
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(res_check_ok.returncode, 0, res_check_ok.stderr)

            # Verify --check fails when output drifts
            base_lean_path.write_text(base_lean_path.read_text(encoding="utf-8") + "\n-- drift\n", encoding="utf-8")
            res_check_drift = subprocess.run(
                [
                    sys.executable,
                    str(CLI_SCRIPT),
                    "--input",
                    str(base_bs_path),
                    "--output",
                    str(base_lean_path),
                    "--manifest-out",
                    str(base_manifest_path),
                    "--check",
                    *extra_bs_args,
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(res_check_drift.returncode, 1)

            # Verify HTML data-lean-* attributes match manifest 1-to-1 and contain ZERO internal/non-dfn leaks
            base_lean_code, base_manifest, base_html = compile_spec_text(base_bs_source)

            html_lean_by_id: dict[str, dict[str, str]] = {}
            html_leaks: list[str] = []

            class _HtmlAttrScanner(HTMLParser):
                def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
                    attr_dict = {k: ("" if v is None else v) for k, v in attrs}
                    lean_keys = [k for k in attr_dict if k == "data-lean" or k.startswith("data-lean-") or k.startswith("bs-lean")]
                    if not lean_keys:
                        return
                    is_anon_div = tag == "div" and "data-algorithm" in attr_dict and "data-lean-name" in attr_dict
                    if tag != "dfn" and not is_anon_div:
                        html_leaks.append(f"non-dfn <{tag} id={attr_dict.get('id')!r}>: {lean_keys}")
                    for k in lean_keys:
                        if k not in bs_lean.PUBLIC_DATA_LEAN_ATTRS:
                            html_leaks.append(f"non-public attr {k!r} on <{tag} id={attr_dict.get('id')!r}>")
                    if attr_dict.get("id"):
                        html_lean_by_id[attr_dict["id"]] = {k: attr_dict[k] for k in sorted(lean_keys)}

            _HtmlAttrScanner().feed(base_html)
            self.assertEqual(html_leaks, [], f"Leaked HTML data-lean attrs:\n" + "\n".join(html_leaks))
            for fragment_id, symbol_entry in base_manifest["symbols"].items():
                self.assertIn(f'id="{fragment_id}"', base_html)
                attrs = symbol_entry.get("data_lean_attrs", {})
                self.assertEqual(html_lean_by_id.get(fragment_id, {}), attrs)

            # Now compile downstream spec importing base.manifest.json
            down_bs_path = temp_path / "down.bs"
            down_lean_path = temp_path / "Down.lean"
            down_manifest_path = temp_path / "down.manifest.json"
            down_bs_path.write_text(downstream_bs_source, encoding="utf-8")

            result2 = subprocess.run(
                [
                    sys.executable,
                    str(CLI_SCRIPT),
                    "--input",
                    str(down_bs_path),
                    "--output",
                    str(down_lean_path),
                    "--manifest-out",
                    str(down_manifest_path),
                    "--import-manifest",
                    str(base_manifest_path),
                    *extra_bs_args,
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(result2.returncode, 0, f"Downstream CLI failed:\n{result2.stdout}\n{result2.stderr}")
            down_lean = down_lean_path.read_text(encoding="utf-8")
            self.assertIn("SyntheticBase.isRuneDigit", down_lean)
            self.assertIn("SyntheticBase.Prelude.doubleVal", down_lean)

            # Typecheck combined Base + Prelude stub + Downstream in one Lean module file
            combined = (
                "module\n\n"
                "public import Bikeshed2Lean\n\n"
                "@[expose] public section\n"
                "namespace SyntheticBase.Prelude\n"
                "def doubleVal (x : Nat) : Nat := x * 2\n"
                "end SyntheticBase.Prelude\n"
                "end\n\n"
                + _strip_module_header(base_lean_code)
                + "\n"
                + _strip_module_header(down_lean)
            )
            typecheck_lean(combined)

    def test_fail_closed_unrecognized_prose_reports_line_number(self) -> None:
        bs_source = make_spec(
            """
<section lean>
<h2>Broken Algorithm</h2>
<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="pure" lean-params="x : Nat" lean-ret="Nat">do mystery</dfn> given <var>x</var>:</p>
<ol>
  <li>Perform an incomprehensible magical ritual upon <var>x</var>.</li>
  <li>Return <var>x</var>.</li>
</ol>
</div>
</section>
            """,
            extra_meta="Lean-Namespace: Broken",
        )
        with self.assertRaises(CompileError) as error_context:
            compile_spec_text(bs_source, source_name="broken.bs")
        msg = str(error_context.exception)
        self.assertIn("broken.bs", msg)
        self.assertRegex(msg, r"broken\.bs:\d+:")

    def test_fail_closed_unresolved_link_and_missing_termination(self) -> None:
        bs_link = make_spec(
            """
<section lean>
<h2>Unresolved Link</h2>
<p>A <dfn lean-kind="set" lean-type="Char">bad set</dfn> is an <a href="https://unknown.example/#mystery-class">mystery class</a>.</p>
</section>
            """,
            extra_meta="Lean-Namespace: BrokenLink",
        )
        with self.assertRaises(CompileError) as error_context1:
            compile_spec_text(bs_link, source_name="badlink.bs")
        self.assertIn("badlink.bs", str(error_context1.exception))
        self.assertIn("Unresolved specification link", str(error_context1.exception))

        bs_loop = make_spec(
            """
<section lean>
<h2>Missing Termination</h2>
<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="pure" lean-params="(n : Nat)" lean-ret="Nat">spin</dfn> given <var>n</var>:</p>
<ol>
  <li>While <var>n</var> is greater than 0:
    <ol>
      <li>Decrement <var>n</var> by 1.</li>
    </ol>
  </li>
  <li>Return <var>n</var>.</li>
</ol>
</div>
</section>
            """,
            extra_meta="Lean-Namespace: BrokenLoop",
        )
        with self.assertRaises(CompileError) as error_context2:
            compile_spec_text(bs_loop, source_name="badloop.bs")
        self.assertIn("badloop.bs", str(error_context2.exception))
        self.assertIn("missing a termination measure", str(error_context2.exception))
        self.assertNotIn("lean-termination", str(error_context2.exception))

        bs_removed_attr = make_spec(
            """
<section lean>
<h2>Removed Termination Attribute</h2>
<div algorithm>
<p>To <dfn lean-kind="algorithm" lean-effect="pure" lean-params="(n : Nat)" lean-ret="Nat">spin2</dfn> given <var>n</var>:</p>
<ol>
  <li lean-termination="var(n)">While <var>n</var> is greater than 0:
    <ol>
      <li>Decrement <var>n</var> by 1.</li>
    </ol>
  </li>
  <li>Return <var>n</var>.</li>
</ol>
</div>
</section>
            """,
            extra_meta="Lean-Namespace: RemovedTermAttr",
        )
        with self.assertRaises(CompileError) as error_context3:
            compile_spec_text(bs_removed_attr, source_name="removedterm.bs")
        self.assertIn("Unknown Lean attribute 'lean-termination'", str(error_context3.exception))

    def test_opt_out_section_and_lean_ignore_skip_unrecognized_prose(self) -> None:
        bs_source = make_spec(
            """
<section>
<h2>Unopted Section</h2>
<p>Completely arbitrary prose that is NOT opted into Lean.</p>
</section>

<section lean>
<h2>Opted Section</h2>
<p>A <dfn lean-kind="const" lean-type="Nat">answer</dfn> is 7.</p>
<p lean-ignore>Completely arbitrary ignored note inside opted-in section.</p>
</section>
            """,
            extra_meta="Lean-Namespace: OptOut",
        )
        lean_code, _, _ = compile_spec_text(bs_source)
        self.assertIn("def answer : Nat :=", lean_code)
        self.assertIn("7", lean_code)
        typecheck_lean(lean_code)


class TestPhase2Capabilities(unittest.TestCase):
    """Test spec-agnostic extensions: prose sum types, skip-loops, ParseM while/bound,
    StepM env-params/forEachStepM/Option-String append, alias write-back, multi-dfn <p>, and WebIDL slots."""

    def test_sum_type_alias_and_setters(self) -> None:
        bs_source = make_spec(
            """
<section lean>
<h2>Sum Types, Aliases, and Setters</h2>

<p>A <dfn export lean-kind="sum" lean-name="Tag">tag</dfn> is one of the following:</p>
<ul>
  <li>a <dfn export for="tag">leaf tag</dfn> (a string)</li>
  <li>a list of zero or more strings</li>
</ul>

<p>A <dfn export lean-kind="struct" lean-name="Box">box</dfn> has an associated:</p>
<dl>
  <dt><dfn export for="box">label</dfn></dt>
  <dd>A string, initially the empty string.</dd>
  <dt><dfn export for="box">tag</dfn></dt>
  <dd>A [=/tag=], initially « ».</dd>
  <dt><dfn export for="box">note</dfn></dt>
  <dd>Null or a string, initially null.</dd>
</dl>

<p>A [=box=] <dfn export lean-kind="predicate" lean-name="Box.isOn">is on</dfn> if its [=box/label=] is "<code>on</code>". A [=box=] <dfn export lean-kind="alias" lean-name="Box.isOff">is off</dfn> if its [=box/label=] is not "<code>on</code>".</p>

<p>A [=box=] has a <dfn export for="box" lean-kind="predicate" lean-name="Box.hasLeaf">leaf value</dfn> if its [=box/tag=] is a [=leaf tag=].</p>

<p>A string <var>s</var> is a <dfn export lean-kind="predicate" lean-name="isPairToken">pair token</dfn> if <var>s</var> is "<code>a:</code>" or <var>s</var> is "<code>a|</code>".</p>

<p>A string <var>s</var> is a <dfn export lean-kind="predicate" lean-name="isColonPair">colon pair</dfn> if <var>s</var> is "<code>a:</code>".</p>

<div algorithm lean-name="parseLeaf" lean-effect="parse" lean-ret="Tag">
<p>To <dfn export>parse leaf</dfn> given a string <var>input</var>:</p>
<ol>
  <li>If <var>input</var> is the empty string, then [=bad-input=] validation error and return failure.</li>
  <li>Return <var>input</var> as a [=leaf tag=].</li>
</ol>
</div>

<div algorithm lean-name="Box.trimTag" lean-effect="mut-self" lean-params="(b : Box)">
<p>To <dfn export>trim tag</dfn> given a [=box=] <var>b</var>:</p>
<ol>
  <li>Assert: <var>b</var> does not have a [=box/leaf value=].</li>
  <li>Let <var>t</var> be <var>b</var>'s [=box/tag=].</li>
  <li>Remove <var>t</var>'s last item, if any.</li>
</ol>
</div>

<div algorithm lean-name="setLabel" lean-effect="mut-self" lean-params="(b : Box) (val : String)">
<p>To <dfn export>set label</dfn> given a <var>b</var> and <var>val</var>, set <var>b</var>'s [=box/label=] to <var>val</var>.</p>
</div>

<div algorithm lean-name="checkOff" lean-params="(b : Box)" lean-ret="Bool">
<p>To <dfn export>check off</dfn> given a [=box=] <var>b</var>:</p>
<ol>
  <li>If <var>b</var> [=is off=], then return true.</li>
  <li>Return false.</li>
</ol>
</div>

<div algorithm lean-name="decodeBang" lean-params="(input : List UInt8)" lean-ret="List UInt8">
<p>To <dfn export>decode bang</dfn> given a byte sequence <var>input</var>:</p>
<ol>
  <li>Let <var>output</var> be an empty list.</li>
  <li>For each byte <var>byte</var> in <var>input</var>:
    <ol>
      <li>Append <var>byte</var> to <var>output</var>.</li>
    </ol>
  </li>
  <li>Return <var>output</var>.</li>
</ol>
</div>

<table lean-kind="enum" lean-name="ToyErr">
  <tr><td><dfn id="err-bad">bad-input</dfn></td></tr>
</table>

<p>A <dfn export lean-kind="set" lean-type="Char">hex char</dfn> is a code point in the range U+0030 (0) to U+0039 (9), inclusive, or in the range U+0061 (a) to U+0066 (f), inclusive.</p>
<p>The <dfn export lean-kind="const" lean-manual="c">c</dfn> is the current code point, and <dfn export lean-kind="const" lean-manual="Bikeshed2Lean.remaining">remaining</dfn> is the remaining code points.</p>

<div algorithm="run-toy-sm" lean lean-kind="state-machine" lean-name="runToySM" lean-state-type="ToySMState">
<p>The <dfn export id="toy-sm">toy state machine</dfn> takes a string <var>input</var>, an optional [=box=] <var>b</var>, and an optional state override <var>state override</var>:</p>
<ol>
  <li>If <var>b</var> is not given:
    <ol>
      <li>Set <var>b</var> to a new [=box=].</li>
    </ol>
  </li>
  <li>Let <var>state</var> be <var>state override</var> if given, or [=scan state=] otherwise.</li>
  <li>Let <var>buffer</var> be the empty string.</li>
  <li>
    <p>Keep running the following state machine by switching on <var>state</var>:</p>
    <p class="note">Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: scan state = 2, scan alt state = 2, done state = 1.</p>
    <dl class="switch">
      <dt><dfn id="st-scan">scan state</dfn></dt>
      <dt><dfn id="st-scan-alt">scan alt state</dfn></dt>
      <dd>
        <ol>
          <li>If [=c=] is the EOF code point, then set <var>state</var> to [=done state=] and decrease <var>pointer</var> by 1.</li>
          <li>Otherwise, if [=c=] is U+0025 (%) and [=remaining=] does not start with two [=hex char=]s, then [=bad-input=] validation error.</li>
          <li>Otherwise, append [=c=] to <var>buffer</var>.</li>
        </ol>
      </dd>
      <dt><dfn id="st-done">done state</dfn></dt>
      <dd>
        <ol>
          <li>Set <var>b</var>'s [=box/note=] to the empty string.</li>
          <li>For each <var>ch</var> of <var>buffer</var>:
            <ol>
              <li>Append <var>ch</var> to <var>b</var>'s [=box/note=].</li>
            </ol>
          </li>
          <li>Return.</li>
        </ol>
      </dd>
    </dl>
  </li>
  <li>Return <var>b</var>.</li>
</ol>
</div>
</section>
            """,
            extra_meta="""
Lean-Namespace: Synthetic
""",
        )
        lean_code, manifest, html = compile_spec_text(bs_source)
        # Verify HTML/manifest data-lean-* parity for prose sum type and state-machine `<dt><dfn>` derivation
        self.assertIn('data-lean-kind="sum"', html)
        self.assertIn('data-lean-ctor="leaf"', html)
        self.assertIn('data-lean-name="Synthetic.Tag.leaf"', html)
        self.assertIn('data-lean-name="Synthetic.ToySMState.scan"', html)
        self.assertEqual(manifest["symbols"]["st-scan"]["lean_name"], "Synthetic.ToySMState.scan")
        self.assertEqual(manifest["symbols"]["st-scan"]["data_lean_attrs"]["data-lean-member-of"], "ToySMState")
        self.assertIn("!(Bikeshed2Lean.startsWithTwo isHexChar remainingChars)", lean_code)
        self.assertIn("if Box.isOff b then", lean_code)
        self.assertNotIn("!(Box.isOff", lean_code)
        self.assertIn("theorem Box.trimTag_preserves_hasLeaf", lean_code)

        semantic_checks = """
namespace Synthetic
example : Box.isOn { label := "on" } = true := rfl
example : Box.isOff { label := "on" } = false := rfl
example : checkOff { label := "off" } = true := rfl
example : checkOff { label := "on" } = false := rfl
example : Box.hasLeaf { tag := .leaf "x" } = true := rfl
example : Box.hasLeaf { tag := .list ["x"] } = false := rfl
example : (parseLeaf "hi").value = some (.leaf "hi") := rfl
example : (Box.trimTag { tag := .list ["a", "b"] } rfl).tag = .list ["a"] := rfl
example : (setLabel {} "abc").label = "abc" := rfl
example : isPairToken "a:" = true := rfl
example : isPairToken "a|" = true := rfl
example : isColonPair "a|" = false := rfl
example : isColonPair "a:" = true := rfl
example : decodeBang [0x41, 0x42] = [0x41, 0x42] := rfl
#guard (runToySM "ab%1f").errors == []
#guard (runToySM "ab%zz").errors == [.badInput]
#guard (runToySM "hi").env.b.note == some "hi"
end Synthetic
"""
        typecheck_lean(lean_code, checks=semantic_checks)


class TestPolymorphicTextAndValueType(unittest.TestCase):
    """End-to-end synthetic test for `CharLike`/`StringLike` polymorphism, custom UTF-16 sequences with unpaired halves, and `lean-value-type` cross-spec manifests."""

    def test_polymorphic_charlike_stringlike_and_value_type_manifest(self) -> None:
        base_spec = make_spec(
            """
<h2 id='prims' lean>Primitives</h2>
<p>A <dfn export id='t-unit' lean-kind='type' lean-manual='ToyBase.Unit16'>code unit</dfn> is a 16-bit unsigned integer.</p>
<p>A <dfn export id='t-point' lean-kind='type' lean-manual='ToyBase.ToyPoint'>code point</dfn> is a 21-bit code point.</p>
<p>A <dfn export id='t-seq' lean-kind='type' lean-manual='ToyBase.ToySeq'>string</dfn> is a sequence of <a>code units</a>.</p>
<p>A <a>string</a>'s <dfn export for='string' id='t-seq-len' lean-kind='algorithm' lean-manual='ToyBase.seqLen'>length</dfn> is its number of code units.</p>
<p>A <a>string</a>'s <dfn export for='string' id='t-seq-plen' lean-kind='algorithm' lean-manual='ToyBase.seqPointLen'>code point length</dfn> is its number of code points.</p>
<p>A <dfn export id='t-list' lean-kind='type' lean-manual='List'>list</dfn> has <dfn export for='list' id='t-list-append' lean-kind='algorithm' lean-manual='ToyBase.listPush'>append</dfn> and <dfn export for='list' id='t-list-empty' lean-kind='algorithm' lean-manual='List.isEmpty'>is empty</dfn>.</p>
<p>The <dfn export id='t-ex-range' lean-kind='algorithm' lean-manual='ToyBase.rangeEx'>exclusive range</dfn> from <var>n</var> to <var>m</var> is a range.</p>
<p>A <dfn export id='t-pos' lean-kind='type' lean-manual='Nat'>position variable</dfn> tracks an index.</p>
<p>A <dfn export id='t-bytes' lean-kind='type' lean-manual='List UInt8'>byte sequence</dfn> is bytes.</p>

<h2 id='atoms' lean lean-kind='set' lean-params='{C : Type} [CharLike C] (c : C)'>Atoms</h2>
<p>A <dfn export id='t-hi-half' lean-name='isHiHalf'>hi half</dfn> is a <a>code point</a> in the range U+D800 to U+DBFF, inclusive.</p>
<p>A <dfn export id='t-lo-half' lean-name='isLoHalf'>lo half</dfn> is a <a>code point</a> in the range U+DC00 to U+DFFF, inclusive.</p>
<p>A <dfn export id='t-half' lean-name='isHalf'>half unit</dfn> is a <a>hi half</a> or a <a>lo half</a>.</p>
<p>A <dfn export id='t-safe-atom' lean-name='isSafeAtom' lean-value-type='Char'>safe atom</dfn> is a <a>code point</a> that is not a <a>half unit</a>.</p>
<p>A <dfn export id='t-hi-letter' lean-name='isHiLetter'>hi letter</dfn> is a <a>code point</a> in the range U+0041 to U+005A, inclusive.</p>
<p>A <dfn export id='t-lo-letter' lean-name='isLoLetter'>lo letter</dfn> is a <a>code point</a> in the range U+0061 to U+007A, inclusive.</p>
<p>A <dfn export id='t-blank' lean-name='isBlank'>blank atom</dfn> is U+0009, U+000A, U+000C, U+000D, or U+0020.</p>

<h2 id='seqs' lean>Sequences</h2>
<p>A <dfn export id='t-basic-seq' lean-kind='predicate' lean-name='isBasicSeq' lean-params='{S C : Type} [StringLike S C] [CharLike C] (s : S)' lean-ret='Bool'>basic seq</dfn> is a <a>string</a> whose <a>code points</a> are all in the range U+0000 to U+007F, inclusive.</p>
<p>A <dfn export id='t-safe-seq' lean-kind='predicate' lean-name='isSafeSeq' lean-params='(s : ToySeq)' lean-ret='Bool' lean-value-type='String'>safe seq</dfn> is a <a>string</a> whose <a>code points</a> are all <a>safe atoms</a>.</p>

<p>A <a>string</a> <var>potentialPrefix</var> is a <dfn export id='t-unit-prefix' lean-kind='algorithm' lean-name='isUnitPrefix' lean-params='(potentialPrefix : ToySeq) (input : ToySeq)' lean-ret='Bool'>unit prefix</dfn> of a <a>string</a> <var>input</var> if the following steps return true:</p>
<ol>
  <li><p>Let <var>i</var> be 0.</p></li>
  <li>
    <p>While true:</p>
    <p class='note'>Termination: each continuing iteration strictly decreases <var>potentialPrefix</var>'s <a for='string'>length</a> &minus; <var>i</var>.</p>
    <ol>
      <li><p>If <var>i</var> is greater than or equal to <var>potentialPrefix</var>'s <a for='string'>length</a>, then return true.</p></li>
      <li><p>If <var>i</var> is greater than or equal to <var>input</var>'s <a for='string'>length</a>, then return false.</p></li>
      <li><p>Let <var>a</var> be the <var>i</var>th <a>code unit</a> of <var>potentialPrefix</var>.</p></li>
      <li><p>Let <var>b</var> be the <var>i</var>th <a>code unit</a> of <var>input</var>.</p></li>
      <li><p>If <var>a</var> is not <var>b</var>, then return false.</p></li>
      <li><p>Set <var>i</var> to <var>i</var> + 1.</p></li>
    </ol>
  </li>
</ol>
<p>"<var>input</var> <dfn export id='t-starts-with' lean-kind='alias' lean-name='seqStartsWith'>starts with</dfn> <var>potentialPrefix</var>" can be used as a synonym for "<var>potentialPrefix</var> is a [=unit prefix=] of <var>input</var>".</p>

<p>The <dfn export id='t-unit-slice' lean-kind='algorithm' lean-name='unitSlice' lean-params='(start : Nat) (length : Nat) (string : ToySeq)' lean-ret='ToySeq'>unit slice</dfn> from <var>start</var> with length <var>length</var> within a <a>string</a> <var>string</var>:</p>
<ol>
  <li><p>Let <var>result</var> be the empty string.</p></li>
  <li><p>For each <var>i</var> of the <a>exclusive range</a> from <var>start</var> to <var>start</var> + <var>length</var>, exclusive:</p>
    <ol>
      <li><p>Append the <var>i</var>th <a>code unit</a> of <var>string</var> to <var>result</var>.</p></li>
    </ol>
  </li>
  <li><p>Return <var>result</var>.</p></li>
</ol>

<p>The <dfn export id='t-point-slice' lean-kind='algorithm' lean-name='pointSlice' lean-params='{S C : Type} [StringLike S C] [CharLike C] (string : S) (start : Nat) (length : Nat)' lean-ret='S'>point slice</dfn> within a <a>string</a> <var>string</var> from <var>start</var> with length <var>length</var>:</p>
<ol>
  <li><p>Let <var>result</var> be the empty string.</p></li>
  <li><p>For each <var>i</var> of the <a>exclusive range</a> from <var>start</var> to <var>start</var> + <var>length</var>, exclusive:</p>
    <ol>
      <li><p>Append the <var>i</var>th <a>code point</a> of <var>string</var> to <var>result</var>.</p></li>
    </ol>
  </li>
  <li><p>Return <var>result</var>.</p></li>
</ol>

<div algorithm lean-name='encodeIso' lean-params='{S C : Type} [StringLike S C] [CharLike C] (input : S)' lean-ret='List UInt8'>
<p>To <dfn export id='t-encode-iso'>encode iso</dfn> a <a>string</a> <var>input</var>:</p>
<ol>
  <li>Let <var>output</var> be the empty list.</li>
  <li>For each <var>c</var> of <var>input</var>:
    <ol>
      <li>Append a byte whose value is <var>c</var> to <var>output</var>.</li>
    </ol>
  </li>
  <li>Return <var>output</var>.</li>
</ol>
</div>

<p>To <dfn export id='t-collect' lt='collect points|collecting points' lean-kind='algorithm' lean-name='collectPoints' lean-effect='mut-pos' lean-params='{S C : Type} [StringLike S C] (condition : C → Bool) (input : S) (position : Nat)' lean-ret='S'>collect points</dfn> meeting <var>condition</var> from <var>input</var> given <var>position</var>:</p>
<ol>
  <li><p>Let <var>result</var> be the empty <a>string</a>.</p></li>
  <li>
    <p>While <var>position</var> doesn't point past the end of <var>input</var> and the <a>code point</a> at <var>position</var> within <var>input</var> meets the condition <var>condition</var>:</p>
    <p class='note'>Termination: each iteration strictly decreases the number of remaining <a>code points</a> in <var>input</var>.</p>
    <ol>
      <li><p>Append that <a>code point</a> to <var>result</var>.</p></li>
      <li><p>Advance <var>position</var> by 1.</p></li>
    </ol>
  </li>
  <li><p>Return <var>result</var>.</p></li>
</ol>

<p>To <dfn export id='t-skip-blanks' lean-kind='algorithm' lean-name='skipBlanks' lean-effect='mut-pos' lean-params='{S C : Type} [StringLike S C] [CharLike C] (input : S) (position : Nat)' lean-ret='Unit'>skip blanks</dfn> within <var>input</var> given <var>position</var>, <a>collect points</a> that are <a>blank atoms</a> from <var>input</var> given <var>position</var>.</p>

<p>To <dfn export id='t-split-delim' lean-kind='algorithm' lean-name='splitDelim' lean-params='{S C : Type} [StringLike S C] [CharLike C] (input : S) (delimiter : C)' lean-ret='List S'>split delim</dfn> <var>input</var> on <var>delimiter</var>:</p>
<ol>
  <li><p>Let <var>position</var> be a <a>position variable</a> for <var>input</var>, initially pointing at the start of <var>input</var>.</p></li>
  <li><p>Let <var>tokens</var> be a <a>list</a>, initially empty.</p></li>
  <li><p>Let <var>token</var> be the result of <a>collecting points</a> that are not equal to <var>delimiter</var> from <var>input</var>, given <var>position</var>.</p></li>
  <li><p><a for='list'>Append</a> <var>token</var> to <var>tokens</var>.</p></li>
  <li>
    <p>While <var>position</var> is not past the end of <var>input</var>:</p>
    <p class='note'>Termination: each iteration strictly decreases the number of remaining <a>code points</a> in <var>input</var>.</p>
    <ol>
      <li><p>Advance <var>position</var> by 1.</p></li>
      <li><p>Let <var>token</var> be the result of <a>collecting points</a> that are not equal to <var>delimiter</var> from <var>input</var>, given <var>position</var>.</p></li>
      <li><p><a for='list'>Append</a> <var>token</var> to <var>tokens</var>.</p></li>
    </ol>
  </li>
  <li><p>Return <var>tokens</var>.</p></li>
</ol>

<p>To <dfn export id='t-split-ws' lean-kind='algorithm' lean-name='splitBlanks' lean-params='{S C : Type} [StringLike S C] [CharLike C] (input : S)' lean-ret='List S'>split blanks</dfn> <var>input</var>:</p>
<ol>
  <li><p>Let <var>position</var> be a <a>position variable</a> for <var>input</var>, initially pointing at the start of <var>input</var>.</p></li>
  <li><p>Let <var>tokens</var> be a <a>list</a>, initially empty.</p></li>
  <li><p><a>Skip blanks</a> within <var>input</var> given <var>position</var>.</p></li>
  <li>
    <p>While <var>position</var> is not past the end of <var>input</var>:</p>
    <p class='note'>Termination: each iteration strictly decreases the number of remaining <a>code points</a> in <var>input</var>.</p>
    <ol>
      <li><p>Let <var>token</var> be the result of <a>collecting points</a> that are not <a>blank atoms</a> from <var>input</var>, given <var>position</var>.</p></li>
      <li><p><a for='list'>Append</a> <var>token</var> to <var>tokens</var>.</p></li>
      <li><p><a>Skip blanks</a> within <var>input</var> given <var>position</var>.</p></li>
    </ol>
  </li>
  <li><p>Return <var>tokens</var>.</p></li>
</ol>

<p>To <dfn export id='t-split-comma' lean-kind='algorithm' lean-name='splitComma' lean-params='{S C : Type} [StringLike S C] [CharLike C] (input : S)' lean-ret='List S'>split comma</dfn> <var>input</var>:</p>
<ol>
  <li><p>Let <var>position</var> be a <a>position variable</a> for <var>input</var>, initially pointing at the start of <var>input</var>.</p></li>
  <li><p>Let <var>tokens</var> be a <a>list</a>, initially empty.</p></li>
  <li>
    <p>While <var>position</var> is not past the end of <var>input</var>:</p>
    <p class='note'>Termination: each iteration strictly decreases the number of remaining <a>code points</a> in <var>input</var>.</p>
    <ol>
      <li><p>Let <var>token</var> be the result of <a>collecting points</a> that are not U+002C from <var>input</var>, given <var>position</var>.</p></li>
      <li><p><a for='list'>Append</a> <var>token</var> to <var>tokens</var>.</p></li>
      <li><p>If <var>position</var> is not past the end of <var>input</var>, then advance <var>position</var> by 1.</p></li>
    </ol>
  </li>
  <li><p>Return <var>tokens</var>.</p></li>
</ol>

<p>To <dfn export id='t-join' lean-kind='algorithm' lean-name='joinSeqs' lean-params='{S C : Type} [StringLike S C] (list : List S) (separator : Option S := none)' lean-ret='S'>join seqs</dfn> <var>list</var> using <var>separator</var>:</p>
<ol>
  <li><p>If <var>list</var> <a for='list'>is empty</a>, then return the empty string.</p></li>
  <li><p>If <var>separator</var> is not given, then set <var>separator</var> to the empty string.</p></li>
  <li><p>Return a <a>string</a> whose contents are <var>list</var>'s items, in order, separated from each other by <var>separator</var>.</p></li>
</ol>
""",
            shortname="toy-base",
            extra_meta="Lean-Namespace: ToyBase\n",
        )

        app_spec = make_spec(
            """
<pre class="anchors">
urlPrefix: https://example.test/toy-base/; spec: toy-base; type: dfn;
    text: safe seq; url: #t-safe-seq
    text: safe atom; url: #t-safe-atom
    text: split delim; url: #t-split-delim
    text: half unit; url: #t-half
</pre>
<h2 id='app' lean>App</h2>
<div algorithm='normalize safe input' lean-name='normalizeSafe' lean-ret='List String'>
  <p>To <dfn export id='app-norm'>normalize safe</dfn> a <a>safe seq</a> <var>input</var>:</p>
  <ol>
    <li><p>Return the result of <a>split delim</a> <var>input</var> on U+002E.</p></li>
  </ol>
</div>
<div algorithm='check safe atom' lean-name='checkSafeAtom' lean-ret='Bool'>
  <p>To <dfn export id='app-chk'>check safe atom</dfn> a <a>safe atom</a> <var>ch</var>:</p>
  <ol>
    <li><p>If <var>ch</var> is a <a>half unit</a>, then return false.</p></li>
    <li><p>Return true.</p></li>
  </ol>
</div>
""",
            shortname="toy-app",
            extra_meta="Lean-Namespace: ToyApp\n",
        )

        with tempfile.TemporaryDirectory() as td:
            base_manifest_path = Path(td) / "toy-base.lean-manifest.json"
            base_compiler = SpecCompiler(content=base_spec, source_name="toy-base.bs")
            base_lean, base_manifest = base_compiler.compile()
            base_manifest_path.write_text(json.dumps(base_manifest, indent=2), encoding="utf-8")

            # Verify `value_type` and HTML `data-lean-value-type` parity in manifest
            self.assertEqual(base_manifest["symbols"]["t-safe-atom"]["value_type"], "Char")
            self.assertEqual(base_manifest["symbols"]["t-safe-atom"]["data_lean_attrs"]["data-lean-value-type"], "Char")
            self.assertEqual(base_manifest["symbols"]["t-safe-seq"]["value_type"], "String")
            self.assertEqual(base_manifest["symbols"]["t-safe-seq"]["data_lean_attrs"]["data-lean-value-type"], "String")
            # Verify surrogate-safe numeric comparison in polymorphic `CharLike` set (`isBlank`)
            self.assertIn("CharLike.toNat c == 0x0009", base_lean)
            # Verify `<var>seq</var>'s <a>length</a>` resolves the linked length helper in `Termination:` notes
            self.assertIn("termination_by (ToyBase.seqLen potentialPrefix) - i", base_lean)

            app_compiler = SpecCompiler(content=app_spec, source_name="toy-app.bs", import_manifests=[base_manifest_path])
            app_lean, app_manifest = app_compiler.compile()
            # Verify downstream inferred `(input : String)` and `(ch : Char)` purely from `value_type`!
            self.assertEqual(app_manifest["symbols"]["app-norm"]["params"][0]["type"], "String")
            self.assertEqual(app_manifest["symbols"]["app-chk"]["params"][0]["type"], "Char")

            manual_prelude = """module

public import Bikeshed2Lean

@[expose] public section

open Bikeshed2Lean

namespace ToyBase
abbrev Unit16 := UInt16

structure ToyPoint where
  val : Fin 0x110000
deriving DecidableEq, Inhabited

namespace ToyPoint
def toNat (c : ToyPoint) : Nat := c.val.val
def ofNat (n : Nat) : ToyPoint :=
  if h : n < 0x110000 then ⟨⟨n, h⟩⟩ else default
def ofChar (c : Char) : ToyPoint := ofNat c.toNat
def toUTF16 (c : ToyPoint) : List Unit16 :=
  let n := c.toNat
  if n < 0x10000 then [UInt16.ofNat n]
  else
    let u := n - 0x10000
    [UInt16.ofNat (0xD800 + (u >>> 10)), UInt16.ofNat (0xDC00 + (u &&& 0x3FF))]
end ToyPoint

instance : Coe Char ToyPoint := ⟨ToyPoint.ofChar⟩
instance : CharLike ToyPoint where
  toNat := ToyPoint.toNat
  ofNat := ToyPoint.ofNat
  ofChar := ToyPoint.ofChar

abbrev ToySeq := List Unit16

namespace ToySeq
def toPoints : ToySeq → List ToyPoint
  | [] => []
  | hi :: lo :: rest =>
      let h := hi.toNat
      let l := lo.toNat
      if 0xD800 ≤ h && h ≤ 0xDBFF && 0xDC00 ≤ l && l ≤ 0xDFFF then
        ToyPoint.ofNat (0x10000 + ((h - 0xD800) <<< 10) + (l - 0xDC00)) :: toPoints rest
      else
        ToyPoint.ofNat h :: toPoints (lo :: rest)
  | [u] => [ToyPoint.ofNat u.toNat]

def ofPoints (cs : List ToyPoint) : ToySeq :=
  cs.flatMap ToyPoint.toUTF16

def ofString (s : String) : ToySeq :=
  Bikeshed2Lean.utf16CodeUnits s
end ToySeq

instance : Coe String ToySeq := ⟨ToySeq.ofString⟩
instance : StringLike ToySeq ToyPoint where
  toChars := ToySeq.toPoints
  ofChars := ToySeq.ofPoints
  empty := []
  push s c := s ++ c.toUTF16
  prepend c s := c.toUTF16 ++ s
  intercalate := List.intercalate

def seqLen (s : ToySeq) : Nat := s.length
def seqPointLen {S C : Type} [StringLike S C] (s : S) : Nat := (StringLike.toChars s).length
def listPush {α : Type} (xs : List α) (x : α) : List α := xs ++ [x]
def rangeEx (n m : Nat) : List Nat := if n < m then List.range' n (m - n) else []
end ToyBase

end
"""

            checks = """
namespace VerifyPoly
open ToyBase ToyApp

-- 1. Polymorphic CharLike predicates work on both Char and ToyPoint (including unpaired halves).
#guard isHalf (ToyPoint.ofNat 0xD800) == true
#guard isSafeAtom (ToyPoint.ofNat 0xD800) == false
#guard isSafeAtom 'A' == true
#guard isBlank (ToyPoint.ofNat 0x000C) == true
#guard isBlank ' ' == true

-- 2. Concrete ToySeq predicates, conversion, and split-pair slicing.
#guard isSafeSeq [0xD83D, 0xDCA9] == true
#guard isSafeSeq [0xD83D, 0xDCA9, 0xD800] == false
#guard unitSlice 0 1 (ToySeq.ofString "👽") == [0xD83D]
#guard pointSlice (ToySeq.ofString "👽") 0 1 == ToySeq.ofString "👽"
#guard seqStartsWith (ToySeq.ofString "👽") [0xD83D] == true

-- 3. Polymorphic StringLike ops work on both Lean String and ToySeq (preserving lone halves).
#guard splitDelim "a.b.c" '.' == ["a", "b", "c"]
#guard splitDelim ([0x0041, 0xD800, 0x002E, 0x0042] : ToySeq) ('.' : ToyPoint) == [[0x0041, 0xD800], [0x0042]]
#guard splitBlanks "  x  y  " == ["x", "y"]
#guard splitBlanks ([0x0020, 0xD800, 0x0020, 0x0079] : ToySeq) == [[0xD800], [0x0079]]
#guard splitComma "a,b" == ["a", "b"]
#guard splitComma ([0xD800, 0x002C, 0x0062] : ToySeq) == [[0xD800], [0x0062]]
#guard joinSeqs ["a", "b"] (some "-") == "a-b"
#guard joinSeqs ([[0xD83D], [0xDCA9]] : List ToySeq) (some []) == [0xD83D, 0xDCA9]
#guard encodeIso "AB" == [0x41, 0x42]

-- 4. Downstream spec using `lean-value-type` inferred String/Char params directly.
#guard normalizeSafe "A.B" == ["A", "B"]
#guard checkSafeAtom 'x' == true
end VerifyPoly
"""
            full_lean = (
                manual_prelude
                + "\n"
                + _strip_module_header(base_lean)
                + "\n"
                + _strip_module_header(app_lean)
            )
            typecheck_lean(full_lean, checks=checks)


class TestRefinementTypes(unittest.TestCase):
    """End-to-end synthetic test for `lean-refined-type`, Kahn toposort, refinement codecs, widening, and proof-carrying `Assert:` preconditions."""

    def test_refinement_structs_toposort_codecs_and_assert_preconditions(self) -> None:
        spec_src = make_spec(
            """
<h2 id='prims' lean>Primitives</h2>
<p>A <dfn export id='r-byte' lean-kind='type' lean-manual='UInt8'>byte</dfn> is an 8-bit integer.</p>
<p>A <dfn export id='r-bytes' lean-kind='type' lean-manual='List UInt8'>byte sequence</dfn> is a list of bytes.</p>
<p>A <dfn export id='r-point' lean-kind='type' lean-manual='Char'>code point</dfn> is a char.</p>
<p>A <dfn export id='r-str' lean-kind='type' lean-manual='String'>string</dfn> is a string.</p>
<p>An <dfn export id='r-narrow-byte' lean-kind='set' lean-type='UInt8' lean-name='isNarrowByte'>narrow byte</dfn> is a <a>byte</a> in the range 0x00 to 0x7F, inclusive.</p>

<div algorithm lean-name='decodeWide' lean-params='(input : List UInt8)' lean-ret='String'>
<p>To <dfn export id='r-decode-wide' lt='decode wide|wide decoding'>decode wide</dfn> a <a>byte sequence</a> <var>input</var>:</p>
<ol>
  <li>Let <var>output</var> be the empty string.</li>
  <li>For each <var>b</var> of <var>input</var>:
    <ol>
      <li>Append a <a>code point</a> whose value is <var>b</var> to <var>output</var>.</li>
    </ol>
  </li>
  <li>Return <var>output</var>.</li>
</ol>
</div>

<h2 id='atoms' lean lean-kind='set' lean-params='{C : Type} [CharLike C] (c : C)'>Atoms</h2>
<p>A <dfn export id='r-narrow-atom' lean-name='isNarrowAtom'>narrow atom</dfn> is a <a>code point</a> in the range U+0000 to U+007F, inclusive.</p>

<h2 id='seqs' lean>Refined Sequences</h2>
<p>A <dfn export id='r-narrow-seq' lean-kind='predicate' lean-name='isNarrowSeq' lean-params='{S C : Type} [StringLike S C] [CharLike C] (s : S)' lean-ret='Bool' lean-value-type='String' lean-refined-type='NarrowSeq'>narrow seq</dfn> is a <a>string</a> whose <a>code points</a> are all <a>narrow atoms</a>.</p>
<p>A <dfn export id='r-wide-seq' lean-kind='predicate' lean-name='isWideSeq' lean-params='{S C : Type} [StringLike S C] [CharLike C] (s : S)' lean-ret='Bool' lean-value-type='ToyRef.WideSeq' lean-refined-type='WideSeq'>wide seq</dfn> is a <a>string</a> whose <a>code points</a> are all in the range U+0000 to U+00FF, inclusive.</p>

<div algorithm lean-name='encodeWide' lean-params='(input : WideSeq)' lean-ret='List UInt8'>
<p>To <dfn export id='r-encode-wide' lt='encode wide|wide encoding'>encode wide</dfn> a <a>wide seq</a> <var>input</var>:</p>
<ol>
  <li>Let <var>output</var> be the empty list.</li>
  <li>For each <var>c</var> of <var>input</var>:
    <ol>
      <li>Append a <a>byte</a> whose value is <var>c</var> to <var>output</var>.</li>
    </ol>
  </li>
  <li>Return <var>output</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id='r-encode-narrow' lean-kind='algorithm' lean-name='encodeNarrow' lean-params='(input : NarrowSeq)' lean-ret='List UInt8'>encode narrow</dfn> a <a>narrow seq</a> <var>input</var>: return the <a>wide encoding</a> of <var>input</var>.</p>
</div>

<div algorithm>
<p>To <dfn export id='r-decode-narrow' lean-kind='algorithm' lean-name='decodeNarrow' lean-params='(input : List UInt8) (h : input.all isNarrowByte = true)' lean-ret='String'>decode narrow</dfn> a <a>byte sequence</a> <var>input</var>, run these steps:</p>
<ol>
  <li><p>Assert: all bytes in <var>input</var> are <a>narrow bytes</a>.</p></li>
  <li><p>Return the <a>wide decoding</a> of <var>input</var>.</p></li>
</ol>
</div>
""",
            shortname="toy-ref",
            extra_meta="Lean-Namespace: ToyRef\n",
        )
        compiler = SpecCompiler(content=spec_src, source_name="toy-ref.bs")
        lean_code, manifest = compiler.compile()

        # Verify manifest fields & HTML `data-lean-refined-*` parity
        narrow_symbol = manifest["symbols"]["r-narrow-seq"]
        self.assertEqual(narrow_symbol["refined_type"], "NarrowSeq")
        self.assertEqual(narrow_symbol["refined_base"], "String")
        self.assertEqual(narrow_symbol["value_type"], "String")
        self.assertEqual(narrow_symbol["data_lean_attrs"]["data-lean-refined-type"], "NarrowSeq")
        self.assertNotIn("data-lean-refined-base", narrow_symbol["data_lean_attrs"])

        wide_symbol = manifest["symbols"]["r-wide-seq"]
        self.assertEqual(wide_symbol["refined_type"], "WideSeq")
        self.assertEqual(wide_symbol["refined_base"], "String")
        self.assertEqual(wide_symbol["value_type"], "ToyRef.WideSeq")

        # Verify dependent-binder formatting in manifest `type`
        self.assertEqual(
            manifest["symbols"]["r-decode-narrow"]["type"],
            "(input : List UInt8) → (input.all isNarrowByte = true) → String",
        )

        # Verify Kahn toposort placed `structure WideSeq` BEFORE `def encodeWide`
        self.assertLess(lean_code.index("structure WideSeq where"), lean_code.index("def encodeWide"))

        checks = """
namespace VerifyRef
open ToyRef

-- Default `by decide` construction, Coe, toList, DecidableEq/BEq, Repr, ext, of?
def hiNarrow : NarrowSeq := { val := "hi" }
example : (hiNarrow : String) = "hi" := rfl
example : hiNarrow.toList = ['h', 'i'] := rfl
#guard (NarrowSeq.of? "ok").isSome == true
#guard (NarrowSeq.of? "ÿ").isNone == true
#guard (WideSeq.of? "ÿ").isSome == true
#guard (WideSeq.of? "😀").isNone == true
#guard hiNarrow == { val := "hi" }
#guard (reprStr hiNarrow) == "\\"hi\\""

-- Toposorted decodeWide, encodeWide, call-site widening encodeNarrow, proof-carrying decodeNarrow
example : decodeWide [0x48, 0xFF] = "Hÿ" := rfl
example : encodeWide { val := "Hÿ" } = [0x48, 0xFF] := rfl
example : encodeNarrow hiNarrow = [0x68, 0x69] := rfl
example : decodeNarrow [0x68, 0x69] (by decide) = "hi" := rfl
end VerifyRef
"""
        typecheck_lean(lean_code, checks=checks)


class TestPass4InvariantsSumAssertsAndStepMInv(unittest.TestCase):
    """End-to-end synthetic `-DwarningAsError=true` tests for Pass 4 & Pass 7:
    `.invariant` blocks, prose `lean-kind="sum"` types, all 3 `Assert:` contexts,
    polymorphic `[StringLike S C]` / `[CharLike C]` dispatch over refined strings,
    dependent return types, non-empty wrapper structs, and state-indexed `StepM` (`InvWitness` / SSA `env` / callers)."""

    def test_pass4_full_pipeline_typechecks_with_warnings_as_errors(self) -> None:
        base_spec = make_spec(
            """
<section lean>
<h2>Core Primitives</h2>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> is a sequence of code points.</p>
<p>A <dfn export id="t-bytes" lean-kind="type" lean-manual="List UInt8">byte sequence</dfn> is a sequence of bytes.</p>
<p>A <dfn export id="t-list" lean-kind="type" lean-manual="List">list</dfn> is a sequence of items.</p>
<p>A <dfn export id="small-byte" lean-kind="set" lean-type="UInt8" lean-name="isSmallByte">small byte</dfn> is a byte in the range 0x00 to 0x7F, inclusive.</p>
<p>A <dfn export id="small-ctrl" lean-kind="set" lean-params="{C : Type} [CharLike C] (c : C)" lean-name="isSmallCtrl">small ctrl</dfn> is a code point in the range U+0000 to U+001F, inclusive.</p>
<p>A <dfn export id="small-char" lean-kind="set" lean-params="{C : Type} [CharLike C] (c : C)" lean-name="isSmallChar">small char</dfn> is a code point in the range U+0000 to U+007F, inclusive.</p>
<p>A <dfn export id="small-string" lean-kind="predicate" lean-name="isSmallString" lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S)" lean-refined-type="SmallStr">small string</dfn> is a string whose code points are all [=small char=]s.</p>
<div algorithm lean-name="rawDecode" lean-params="(input : List UInt8)" lean-ret="String">
<p>To <dfn export id="raw-decode">raw decode</dfn> a byte sequence <var>input</var>:</p>
<ol>
  <li>Let <var>output</var> be the empty string.</li>
  <li>For each <var>b</var> of <var>input</var>:
    <ol>
      <li>Append a code point whose value is <var>b</var> to <var>output</var>.</li>
    </ol>
  </li>
  <li>Return <var>output</var>.</li>
</ol>
</div>

<div algorithm lean-name="decodeSmall" lean-params="(input : List UInt8)" lean-ret="String">
<p>To <dfn export id="decode-small">decode small</dfn> a [=byte sequence=] <var>input</var>:</p>
<ol>
  <li>Assert: All bytes in <var>input</var> are [=small byte=]s.</li>
  <li>Return the result of [=raw decode=] on <var>input</var>.</li>
</ol>
</div>

<p>To <dfn export id="split-on" lean-kind="algorithm" lean-manual="ToyCore.splitOn" lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S) (sep : C)" lean-ret="List S">strictly split</dfn> a string on a code point.</p>
<p>To <dfn export id="to-lower" lean-kind="algorithm" lean-manual="ToyCore.toLower" lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S)" lean-ret="S">lowercase</dfn> a string.</p>
<p>Two strings are a <dfn export id="ci-match" lean-kind="predicate" lean-manual="ToyCore.ciMatch" lean-params="(a b : String)" lean-ret="Bool">ci match</dfn> if equal ignoring case.</p>
</section>
            """,
            title="ToyCore Spec",
            shortname="toycore",
            extra_meta="""
Lean-Namespace: ToyCore
""",
        )

        with tempfile.TemporaryDirectory() as td:
            temp_dir_path = Path(td)
            base_lean, base_manifest, _ = compile_spec_text(base_spec, source_name="toycore.bs")
            base_manifest_path = temp_dir_path / "toycore.manifest.json"
            base_manifest_path.write_text(json.dumps(base_manifest, indent=2), encoding="utf-8")

            # Verify `module`, implicit `public import Bikeshed2Lean` + `open Bikeshed2Lean`, zero `overloads`, and leading `Assert:` proof param!
            self.assertTrue(base_lean.startswith("module\n\n"))
            self.assertIn("public import Bikeshed2Lean\n", base_lean)
            self.assertIn("@[expose] public section\n", base_lean)
            self.assertIn("open Bikeshed2Lean\n", base_lean)
            self.assertNotIn("overloads", base_manifest)
            self.assertIn("@[b2l_refine] def isSmallString", base_lean)
            self.assertIn("(_precondition : input.all isSmallByte = true := by b2l_assert)", base_lean)
            self.assertEqual(
                base_manifest["symbols"]["decode-small"]["type"],
                "(input : List UInt8) → (input.all isSmallByte = true) → String",
            )

            app_spec = make_spec(
                """
<section lean>
<h2>App Types, Invariants, Masks, and State Machine</h2>

<table lean-kind="enum" lean-name="AppErr">
  <tr><td><dfn id="err-empty">empty-label</dfn></td></tr>
  <tr><td><dfn id="err-bad">bad-char</dfn></td></tr>
</table>

<table lean-kind="enum" lean-name="AppMode">
  <tr><td><dfn id="mode-a" lean-ctor="modeA">mode-a</dfn></td></tr>
  <tr><td><dfn id="mode-b" lean-ctor="modeB">mode-b</dfn></td></tr>
</table>

<p>A <dfn export id="app-label" lean-kind="type" lean-manual="ToyApp.NonEmptyLabel">non-empty label</dfn> is a non-empty <a href="https://example.test/toycore/#small-string">small string</a>.</p>
<p>To <dfn export id="normalize-label" lean-kind="algorithm" lean-manual="ToyApp.normalizeLabel" lean-effect="option" lean-params="(s : String) (beStrict : Bool)" lean-ret="if beStrict then NonEmptyLabel else ToyCore.SmallStr">normalize label</dfn> a string <var>s</var> with boolean <var>beStrict</var>.</p>
<p>A <dfn export id="slot-this" lean-kind="const" lean-manual="this">this</dfn> object has <dfn export id="slot-doc" lean-kind="const" lean-manual="u0">doc</dfn>.</p>

<p>A <dfn export id="reserved-tag">reserved tag</dfn> is a <a href="https://example.test/toycore/#small-string">small string</a> listed in the first column of the following table, with its <dfn export id="tag-code">tag code</dfn> (null or a nonnegative integer) in the second column:</p>
<table lean-kind="lookup-table">
  <tr><th>[=reserved tag=]</th><th>[=tag code=]</th></tr>
  <tr><td>"alpha"</td><td>10</td></tr>
  <tr><td>"beta"</td><td>null</td></tr>
</table>

<p>A <a href="https://example.test/toycore/#small-string">small string</a> <var>s</var> is a <dfn export id="dot-seg" lean-kind="predicate" lean-name="isDotSeg" lean-params="(s : ToyCore.SmallStr)">dot seg</dfn> if <var>s</var> is "<code>.</code>" or <var>s</var> is a <a href="https://example.test/toycore/#ci-match">ci match</a> for "<code>%2e</code>".</p>

<div algorithm lean-name="encodeHexByte" lean-params="(b : UInt8)" lean-ret="ToyCore.SmallStr">
<p>To <dfn export id="encode-hex-byte">encode hex byte</dfn> a byte <var>b</var>:</p>
<ol>
  <li>Return "<code>%20</code>".</li>
</ol>
</div>

<p>A <dfn export id="mask-set" lean-kind="set-family" lean-name="MaskSet">mask set</dfn> is one of:</p>
<p>The <dfn export id="ctrl-mask" lean-kind="set" lean-ctor="ctrl" lean-type="Char" lean-name="ctrlMask">ctrl mask</dfn> is a [=mask set=] consisting of the <a href="https://example.test/toycore/#small-ctrl">small ctrl</a>s and all code points greater than U+007E (~).</p>
<p>The <dfn export id="extra-mask" lean-kind="set" lean-ctor="extra" lean-type="Char" lean-name="extraMask">extra mask</dfn> is a [=mask set=] consisting of the [=ctrl mask=], U+0020 SPACE, and U+0023 (#).</p>

<div algorithm lean-name="encodeMasked" lean-params="(mode : AppMode) (input : String) (mask : MaskSet)" lean-ret="ToyCore.SmallStr">
<p>To <dfn export id="encode-masked">encode masked</dfn> given a mode <var>mode</var>, a string <var>input</var>, and a [=mask set=] <var>mask</var>:</p>
<ol>
  <li>Assert: <var>mode</var> is [=mode-a=] or <var>mask</var> is the [=extra mask=].</li>
  <li>Let <var>output</var> be the empty string.</li>
  <li>For each <var>ch</var> of <var>input</var>:
    <ol>
      <li>Assert: <var>mask</var> includes all non-<a href="https://example.test/toycore/#small-char">small char</a>s.</li>
      <li>If <var>ch</var> is not in <var>mask</var>, then append <var>ch</var> to <var>output</var>.</li>
      <li>Otherwise, if <var>ch</var> is U+0023 (#), then append "<code>%23</code>" to <var>output</var>.</li>
      <li>Otherwise, append the result of [=encode hex byte=] on 0x20 to <var>output</var>.</li>
    </ol>
  </li>
  <li>Return <var>output</var>.</li>
</ol>
</div>

<div algorithm lean-name="encodeDefault" lean-params="(input : String) (mask : MaskSet)" lean-ret="ToyCore.SmallStr">
<p>To <dfn export id="encode-default">encode default</dfn> given a string <var>input</var> and a [=mask set=] <var>mask</var>:</p>
<ol>
  <li>Return the result of [=encode masked=] with [=mode-a=], <var>input</var>, and <var>mask</var>.</li>
</ol>
</div>

<div algorithm lean-name="checkNonEmpty" lean-params="(input : ToyCore.SmallStr)" lean-ret="Bool">
<p>To <dfn export id="check-non-empty">check non-empty</dfn> given a string <var>input</var>:</p>
<ol>
  <li>Assert: <var>input</var> is not the empty string.</li>
  <li>Let <var>parts</var> be the result of <a href="https://example.test/toycore/#split-on">strictly splitting</a> <var>input</var> on U+002E (.).</li>
  <li>If <var>parts</var> is empty, then return false.</li>
  <li>Let <var>last</var> be the last item in <var>parts</var>.</li>
  <li>If <var>last</var> is not the empty string and <var>last</var> contains only <a href="https://example.test/toycore/#small-char">small char</a>s, then return true.</li>
  <li>Return true.</li>
</ol>
</div>

<div algorithm lean-name="useLabel" lean-params="(lbl : NonEmptyLabel)" lean-ret="Bool">
<p>To <dfn export id="use-label">use label</dfn> given a [=non-empty label=] <var>lbl</var>:</p>
<ol>
  <li>If <var>lbl</var> [=check non-empty=], then return true.</li>
  <li>Return the result of [=check non-empty=] on <var>lbl</var>.</li>
</ol>
</div>

<div algorithm lean-name="dropTwoSmall" lean-effect="parse" lean-params="(input : ToyCore.SmallStr)" lean-ret="ToyCore.SmallStr">
<p>To <dfn export id="drop-two-small">drop two small</dfn> given a <var>input</var>:</p>
<ol>
  <li>If <var>input</var> is the empty string, then [=empty-label=] validation error and return failure.</li>
  <li>Remove the first 2 code points from <var>input</var>.</li>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<div algorithm lean-name="parseLabel" lean-effect="parse" lean-params="(input : String) (strict : Bool)" lean-ret="NonEmptyLabel">
<p>To <dfn export id="parse-label">parse label</dfn> given a string <var>input</var> and a boolean <var>strict</var>:</p>
<ol>
  <li>Let <var>strictResult</var> be the result of running [=normalize label=] with <var>input</var> and true.</li>
  <li>If <var>strictResult</var> is failure, then [=empty-label=] validation error.</li>
  <li>If <var>strict</var> is true:
    <ol>
      <li>If <var>strictResult</var> is failure, then return failure.</li>
      <li>Return <var>strictResult</var>.</li>
    </ol>
  </li>
  <li>Let <var>result</var> be null.</li>
  <li>If <var>input</var> is a <a href="https://example.test/toycore/#small-string">small string</a>, then set <var>result</var> to <var>input</var>, <a href="https://example.test/toycore/#to-lower">lowercased</a>.</li>
  <li>Otherwise:
    <ol>
      <li>Set <var>result</var> to the result of running [=normalize label=] with <var>input</var> and false.</li>
      <li>If <var>result</var> is failure, then return failure.</li>
    </ol>
  </li>
  <li>If <var>result</var> is the empty string, then [=empty-label=] validation error and return failure.</li>
  <li>Return <var>result</var> as a [=non-empty label=].</li>
</ol>
</div>

<div algorithm lean-name="makeOkLabel" lean-params="(flag : Bool)" lean-ret="NonEmptyLabel">
<p>To <dfn export id="make-ok-label">make ok label</dfn> given a boolean <var>flag</var>:</p>
<ol>
  <li>If <var>flag</var> is true, then return the [=non-empty label=] "<code>ok</code>".</li>
  <li>Return the [=non-empty label=] "<code>no</code>".</li>
</ol>
</div>

<p>A <dfn export id="doc-path" lean-kind="sum" lean-name="DocPath">doc path</dfn> is one of the following:</p>
<ul>
  <li>an <dfn export for="doc path" id="opaque-doc-path">opaque doc path</dfn> (a <a href="https://example.test/toycore/#small-string">small string</a>)</li>
  <li>a list of zero or more <a href="https://example.test/toycore/#small-string">small strings</a></li>
</ul>

<p>A <dfn export id="doc-rec" lean-kind="struct" lean-name="DocRec">doc rec</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="doc rec" id="doc-tag">tag</dfn></dt>
  <dd>A <a href="https://example.test/toycore/#small-string">small string</a>, initially the empty string.</dd>
  <dt><dfn export for="doc rec" id="doc-rec-path">path</dfn></dt>
  <dd>A [=doc path=], initially « ».</dd>
  <dt><dfn export for="doc rec" id="doc-note">note</dfn></dt>
  <dd>Null or a <a href="https://example.test/toycore/#small-string">small string</a>, initially null.</dd>
</dl>

<p>A [=doc rec=] <dfn export id="doc-is-special" lean-kind="predicate" lean-name="DocRec.isSpecial">is special</dfn> if its [=doc rec/tag=] is a [=reserved tag=].</p>
<p>A [=doc rec=] <dfn export id="doc-is-not-special" lean-kind="alias" lean-name="DocRec.isNotSpecial">is not special</dfn> if it is not [=is special|special=].</p>
<p>A [=doc rec=] has an <dfn export for="doc rec" id="doc-has-opaque" lean-kind="predicate" lean-name="DocRec.hasOpaque">opaque path</dfn> if its [=doc rec/path=] is an [=opaque doc path=].</p>
<p>A <dfn export id="doc-base-alias" lean-kind="type" lean-manual="ToyApp.DocRec">base doc</dfn> is a [=doc rec=] reference alias.</p>

<p class="invariant" id="inv-doc-special">Given <var>doc</var> (a [=doc rec=]), if <var>doc</var> [=is special=], then <var>doc</var>'s [=doc rec/path=] is a list.</p>

<div algorithm lean-name="DocRec.shorten" lean-effect="mut-self" lean-params="(doc : DocRec)">
<p>To <dfn export id="doc-shorten">shorten</dfn> a [=doc rec=] <var>doc</var>:</p>
<ol>
  <li>Assert: <var>doc</var> does not have an [=doc rec/opaque path=].</li>
  <li>Let <var>path</var> be <var>doc</var>'s [=doc rec/path=].</li>
  <li>Remove <var>path</var>'s last item, if any.</li>
</ol>
</div>

<p>The <dfn export id="c-char" lean-kind="const" lean-manual="c">c</dfn> is the current code point.</p>

<div algorithm="parse-doc" lean lean-kind="state-machine" lean-name="parseDoc" lean-state-type="DocState" lean-params="(input : String) (mode : AppMode := AppMode.modeA) (doc : Option DocRec := none) (stateOverride : Option DocState := none)">
<p>The <dfn export id="parse-doc-sm">doc parser</dfn> takes a string <var>input</var>, an optional mode <var>mode</var> with default [=mode-a=], an optional [=doc rec=] <var>doc</var>, and an optional state override <var>state override</var>:</p>
<ol>
  <li>Assert: <var>state override</var> is not given, or is [=body state=] or [=tail state=].</li>
  <li>Assert: If <var>state override</var> is not given, then <var>doc</var> is not given.</li>
  <li>If <var>doc</var> is not given:
    <ol>
      <li>Set <var>doc</var> to a new [=doc rec=].</li>
    </ol>
  </li>
  <li>Let <var>state</var> be <var>state override</var> if given, or [=scan state=] otherwise.</li>
  <li>Let <var>buffer</var> be the empty string.</li>
  <li>
    <p>Keep running the following state machine by switching on <var>state</var>:</p>
    <p class="note">Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: scan state = 4, body state = 3, body alt state = 3, opaque state = 2, tail state = 1.</p>
    <dl class="switch">
      <dt><dfn id="st-scan">scan state</dfn></dt>
      <dd>
        <ol>
          <li>Assert: <var>buffer</var> is a <a href="https://example.test/toycore/#small-string">small string</a>.</li>
          <li>If [=c=] is the EOF code point, then set <var>state</var> to [=tail state=] and decrease <var>pointer</var> by 1.</li>
          <li>Otherwise, if [=c=] is U+003A (:):
            <ol>
              <li>Set <var>doc</var>'s [=doc rec/tag=] to <var>buffer</var>.</li>
              <li>Set <var>buffer</var> to the empty string.</li>
              <li>If <var>doc</var> [=is special=], then set <var>state</var> to [=body state=].</li>
              <li>Otherwise:
                <ol>
                  <li>Set <var>doc</var>'s [=doc rec/path=] to an [=opaque doc path=] containing "<code></code>".</li>
                  <li>Set <var>state</var> to [=opaque state=].</li>
                </ol>
              </li>
            </ol>
          </li>
          <li>Otherwise, if [=c=] is U+0061 (a), then append [=c=] to <var>buffer</var>.</li>
          <li>Otherwise, [=bad-char=] validation error.</li>
        </ol>
      </dd>
      <dt><dfn id="st-body">body state</dfn></dt>
      <dt><dfn id="st-body-alt">body alt state</dfn></dt>
      <dd>
        <ol>
          <li>Assert: <var>doc</var> does not have an [=doc rec/opaque path=].</li>
          <li>Assert: <var>buffer</var> is a <a href="https://example.test/toycore/#small-string">small string</a>.</li>
          <li>If [=c=] is the EOF code point:
            <ol>
              <li>If <var>buffer</var> is "<code>ab</code>", then replace the second code point in <var>buffer</var> with U+003A (:).</li>
              <li>[=shorten=] <var>doc</var>'s [=doc rec/path=].</li>
              <li>Append <var>buffer</var> to <var>doc</var>'s [=doc rec/path=].</li>
              <li>Set <var>state</var> to [=tail state=] and decrease <var>pointer</var> by 1.</li>
            </ol>
          </li>
          <li>Otherwise, if [=c=] is U+0062 (b), then append [=c=] to <var>buffer</var>.</li>
          <li>Otherwise, set <var>buffer</var> to the empty string.</li>
        </ol>
      </dd>
      <dt><dfn id="st-opaque">opaque state</dfn></dt>
      <dd>
        <ol>
          <li>Assert: <var>doc</var> has an [=doc rec/opaque path=].</li>
          <li>If [=c=] is the EOF code point, then set <var>state</var> to [=tail state=] and decrease <var>pointer</var> by 1.</li>
          <li>Otherwise, if [=c=] is U+0020 SPACE, then append "<code>%20</code>" to <var>doc</var>'s [=doc rec/path=].</li>
          <li>Otherwise, append U+0061 (a) to <var>doc</var>'s [=doc rec/path=].</li>
        </ol>
      </dd>
      <dt><dfn id="st-tail">tail state</dfn></dt>
      <dd>
        <ol>
          <li>If <var>mode</var> is not [=mode-a=] and <var>doc</var> [=is not special=], then set <var>mode</var> to [=mode-a=].</li>
          <li>Let <var>mset</var> be [=extra mask=] if <var>doc</var> is [=is special|special=]; otherwise [=ctrl mask=].</li>
          <li>Append the result of [=encode masked=] with <var>mode</var>, "<code>hi</code>", and <var>mset</var> to <var>doc</var>'s [=doc rec/note=].</li>
          <li>Return.</li>
        </ol>
      </dd>
    </dl>
  </li>
  <li>Return <var>doc</var>.</li>
</ol>
</div>

<div algorithm lean-name="resetDoc" lean-params="(u0 : DocRec) (newValue : String)" lean-ret="Option DocRec">
<p>To <dfn export id="reset-doc">reset doc</dfn> given <var>u0</var> and <var>newValue</var>:</p>
<ol>
  <li>Let <var>parsed</var> be the result of running the [=doc parser=] on <var>newValue</var>.</li>
  <li>Return <var>parsed</var>.</li>
</ol>
</div>

<div algorithm lean-name="updateBody" lean-params="(u0 : DocRec) (newValue : String)" lean-ret="DocRec">
<p>To <dfn export id="update-body">update body</dfn> given <var>u0</var> and <var>newValue</var>:</p>
<ol>
  <li>If [=this=]'s [=doc=] has an [=doc rec/opaque path=], then return <var>u0</var>.</li>
  <li>[=doc parser=] <var>newValue</var> with [=this=]'s [=doc=] as doc and [=body state=] as state override.</li>
  <li>Return <var>u0</var>.</li>
</ol>
</div>

<div algorithm lean-name="updateNote" lean-params="(u0 : DocRec) (newValue : String)" lean-ret="DocRec">
<p>To <dfn export id="update-note">update note</dfn> given <var>u0</var> and <var>newValue</var>, updating <var>u0</var>:</p>
<ol>
  <li>Let <var>d</var> be [=this=]'s [=doc=].</li>
  <li>Set <var>d</var>'s [=doc rec/note=] to the empty string.</li>
  <li>[=doc parser=] <var>newValue</var> with <var>d</var> as doc and [=tail state=] as state override.</li>
  <li>Return <var>d</var>.</li>
</ol>
</div>

<p>A <dfn export id="dot-seg-grammar" lean-kind="grammar" lean-name="DotSegGrammar">dot seg grammar</dfn> is a [=dot seg=].</p>
<p>A <dfn export id="ctx-grammar" lean-kind="grammar" lean-name="CtxGrammar" lean-context-params="base : Option DocRec">ctx grammar</dfn> must be one of the following:</p>
<ul>
  <li>
    <p>When <var>base</var> is non-null, switching on <var>base</var>'s [=doc rec/tag=]:</p>
    <dl class="switch">
      <dt>A [=reserved tag=] that is not "<code>alpha</code>"</dt>
      <dd><p>A [=dot seg grammar=].</p></dd>
      <dt>"<code>alpha</code>"</dt>
      <dd><p>"<code>ok</code>".</p></dd>
      <dt>Anything else</dt>
      <dd><p>"<code>other</code>".</p></dd>
    </dl>
  </li>
</ul>
</section>
                """,
                title="ToyApp Spec",
                shortname="toyapp",
                extra_meta="""
Lean-Namespace: ToyApp
""",
            )

            app_lean, app_manifest, app_html = compile_spec_text(
                app_spec,
                source_name="toyapp.bs",
                import_manifests=[base_manifest_path],
            )
            # Check HTML/manifest/Lean structure (including JSON serializability of state-machine manifest!)
            self.assertTrue(json.dumps(app_manifest, indent=2))
            self.assertIn('class="invariant"', app_html)
            self.assertIn("Boilerplate: style-invariant", app_html)
            self.assertIn('data-lean-kind="sum"', app_html)
            self.assertIn('data-lean-ctor="opaque"', app_html)
            self.assertIn("def DocRec.Invariant (record : DocRec) : Prop :=", app_lean)
            self.assertIn("abbrev parseDocWith_Invariants", app_lean)
            self.assertIn("def parseDocWith ", app_lean)
            self.assertNotIn("def parseDoc ", app_lean)
            self.assertIn("def resetDocWith (invariants : parseDocWith_Invariants) (_u0 : DocRec)", app_lean)
            self.assertNotIn("u0Valid", [lean_line for lean_line in app_lean.splitlines() if lean_line.startswith("def resetDocWith")][0])
            self.assertIn("def updateBodyWith (invariants : parseDocWith_Invariants) (u0 : DocRec) (newValue : String) (u0Valid : DocRec.Invariant u0 := by b2l_assert)", app_lean)
            self.assertIn("def updateNoteWith (invariants : parseDocWith_Invariants) (u0 : DocRec) (newValue : String) (u0Valid : DocRec.Invariant u0 := by b2l_assert)", app_lean)
            self.assertIn("def DotSegGrammar (input : String) : Prop :=", app_lean)
            self.assertIn("def CtxGrammar (base : Option DocRec) (input : String) : Prop :=", app_lean)
            # Verify polymorphic `[StringLike S C]` / `[CharLike C]` dispatch directly on `ToyCore.SmallStr` (zero overload tables!)
            self.assertIn("ToyCore.splitOn input (CharLike.ofChar '.')", app_lean)
            self.assertIn("ToyCore.toLower (⟨input,", app_lean)
            self.assertIn("Bikeshed2Lean.appendOption", app_lean)
            self.assertIn("by b2l_refine", app_lean)
            self.assertIn("def encodeHexByte", app_lean)
            self.assertIn("DocRec.shorten_preserves_hasOpaque", app_lean)
            self.assertIn("def checkNonEmpty (input : ToyCore.SmallStr) (_precondition : Bikeshed2Lean.isIdentical (input.val) (\"\") = false := by b2l_assert) : Bool :=", app_lean)
            self.assertIn("if checkNonEmpty lbl.val then", app_lean)
            self.assertIn("(encodeMasked AppMode.modeA input mask)", app_lean)
            self.assertIn("Bikeshed2Lean.isIdentical (stateOverride) (some DocState.body) = true", app_lean)
            self.assertNotIn("let _ := Bikeshed2Lean.isIdentical", app_lean)
            self.assertEqual(app_manifest["symbols"]["doc-path"]["kind"], "sum")

            # Assemble combined Lean file with polymorphic helpers + lossless `StringLike SmallStr SmallChar` + proven InvBundle!
            core_manual = """
namespace ToyCore
def splitOn {S C : Type} [Bikeshed2Lean.StringLike S C] [Bikeshed2Lean.CharLike C] (s : S) (_sep : C) : List S := [s]
def toLower {S C : Type} [Bikeshed2Lean.StringLike S C] [Bikeshed2Lean.CharLike C] (s : S) : S := s
def ciMatch (a b : String) : Bool :=
  let low := fun c : Char => if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
  a.toList.map low == b.toList.map low
end ToyCore
"""
            core_refinements = """
namespace ToyCore
structure SmallChar where
  val : Char
  valid : isSmallChar val = true := by decide
  deriving DecidableEq, Repr

instance : Inhabited SmallChar := ⟨⟨'\\x00', by decide⟩⟩

instance : Bikeshed2Lean.CharLike SmallChar where
  toNat c := c.val.toNat
  ofNat n :=
    if h : isSmallChar (Char.ofNat n) = true then ⟨Char.ofNat n, h⟩ else default
  ofChar c :=
    if h : isSmallChar c = true then ⟨c, h⟩ else default

def SmallStr.empty : SmallStr := ⟨"", by decide⟩

instance : Inhabited SmallStr := ⟨SmallStr.empty⟩

instance : Bikeshed2Lean.StringLike SmallStr SmallChar where
  toChars s :=
    let rec go (cs : List Char) (h : cs.all isSmallChar = true) : List SmallChar :=
      match cs, h with
      | [], _ => []
      | c :: rest, h =>
        have h' : isSmallChar c = true ∧ rest.all isSmallChar = true := by simpa using h
        ⟨c, h'.1⟩ :: go rest h'.2
    go s.val.toList (by simpa [isSmallString, Bikeshed2Lean.StringLike.toChars_string] using s.valid)
  ofChars cs :=
    ⟨String.ofList (cs.map (·.val)), by
      simp only [isSmallString, Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList, List.all_map]
      exact List.all_eq_true.mpr (fun c _ => c.valid)⟩
  empty := ⟨"", by decide⟩

instance : Append SmallStr where
  append a b := ⟨a.val ++ b.val, by
    have h1 := a.valid
    have h2 := b.valid
    simp only [isSmallString, Bikeshed2Lean.StringLike.toChars_string, String.toList_append, List.all_append, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨h1, h2⟩⟩
end ToyCore
"""
            app_manual = """
namespace ToyApp
structure NonEmptyLabel where
  val : ToyCore.SmallStr
  nonEmpty : val.val ≠ ""
  deriving DecidableEq, Repr

def normalizeLabel (s : String) (beStrict : Bool) : Option (if beStrict then NonEmptyLabel else ToyCore.SmallStr) :=
  if h : ToyCore.isSmallString s = true then
    let ss : ToyCore.SmallStr := ⟨s, h⟩
    match beStrict with
    | true =>
      if hne : ss.val = "" then none else some ⟨ss, hne⟩
    | false => some ss
  else none
end ToyApp
"""
            # First verify that all compiled code in `toycore` + `toyapp` typechecks with `-DwarningAsError=true` and ZERO sorry!
            clean_combined = (
                "module\n\n"
                "public import Bikeshed2Lean\n\n"
                "@[expose] public section\n"
                + core_manual
                + "\nend\n\n"
                + _strip_module_header(base_lean)
                + "\n@[expose] public section\n"
                + core_refinements
                + "\n"
                + app_manual
                + "\nend\n\n"
                + _strip_module_header(app_lean)
            )
            pass4_checks = r"""
namespace ToyApp
example : reservedTag ⟨"alpha", by decide⟩ = true := rfl
example : tagCode ⟨"alpha", by decide⟩ = some 10 := rfl
example : isDotSeg ⟨".", by decide⟩ = true := rfl
example : isDotSeg ⟨"%2E", by decide⟩ = true := by decide
example : (encodeHexByte 0x20).val = "%20" := rfl
example : (encodeDefault "a #b" .extra).val = "a%20%23b" := rfl
example : useLabel (makeOkLabel true) = true := rfl
example : (dropTwoSmall ⟨"abcd", by decide⟩).value = some ⟨"cd", by decide⟩ := rfl
example : (parseLabel "ok" true).value = some ⟨⟨"ok", by decide⟩, by decide⟩ := rfl
example : (parseLabel "" false).value = none := rfl
example : (DocRec.shorten { path := .list [⟨"x", by decide⟩, ⟨"y", by decide⟩] } rfl).path = .list [⟨"x", by decide⟩] := rfl

private theorem isSmallString_push_char (s : String) (c : Char)
    (hs : ToyCore.isSmallString s = true) (hc : ToyCore.isSmallChar c = true) :
    ToyCore.isSmallString (s.push c) = true := by
  simp only [ToyCore.isSmallString, Bikeshed2Lean.StringLike.toChars_string, String.toList_push,
    List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hs ⊢
  exact ⟨hs, hc⟩

private def docStrongInv (st : DocState) (env : DocEnv) : Prop :=
  parseDocWith_inv st env ∧ (st = .scan → DocRec.hasOpaque env.doc = false)

private theorem parseDoc_step_preserves
    (st : DocState) (env : DocEnv) (hstrong : docStrongInv st env)
    (s : Bikeshed2Lean.StateMachineState DocState AppErr DocEnv)
    (hst : s.state = st) (henv : s.env = env)
    (res : Except Bikeshed2Lean.StepExit Unit × Bikeshed2Lean.StateMachineState DocState AppErr DocEnv)
    (hrun : (parseDocWith_dispatch st env hstrong.1).run.run s = res) :
    match res with
    | (.ok (), s') => docStrongInv s'.state s'.env
    | (.error .done, _) => True
    | (.error .fail, _) => True := by
  cases st
  · -- .scan
    unfold parseDocWith_dispatch parseDocWith_step_scan at hrun
    simp only [Bikeshed2Lean.StepM.run_bind, Bikeshed2Lean.StepM.run_currentChar,
      Bikeshed2Lean.StepM.run_ite, Bikeshed2Lean.StepM.run_setState, Bikeshed2Lean.StepM.run_setEnv,
      Bikeshed2Lean.StepM.run_decreasePointer, Bikeshed2Lean.StepM.run_recordError] at hrun
    generalize (if s.pointer < 0 then none else s.input[s.pointer.toNat]?) = ch at hrun
    cases ch with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte] at hrun
      subst hrun; dsimp only; exact ⟨trivial, by simp⟩
    | some ch =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hrun
      split at hrun
      · split at hrun
        · subst hrun; dsimp only
          have hno : DocRec.hasOpaque env.doc = false := hstrong.2 rfl
          exact ⟨⟨hno, rfl⟩, by simp⟩
        · subst hrun; dsimp only
          exact ⟨rfl, by simp⟩
      · split at hrun
        · rename_i _ ha
          subst hrun; dsimp only; rw [hst]
          have hca : ch = 'a' := by simpa using ha
          subst hca
          exact ⟨isSmallString_push_char env.buffer 'a' hstrong.1 (by decide), fun _ => hstrong.2 rfl⟩
        · subst hrun; dsimp only; rw [hst, henv]; exact hstrong
  · -- .body
    unfold parseDocWith_dispatch parseDocWith_step_body at hrun
    simp only [Bikeshed2Lean.StepM.run_bind, Bikeshed2Lean.StepM.run_currentChar,
      Bikeshed2Lean.StepM.run_dite, Bikeshed2Lean.StepM.run_ite, Bikeshed2Lean.StepM.run_setState, Bikeshed2Lean.StepM.run_setEnv,
      Bikeshed2Lean.StepM.run_pure, Bikeshed2Lean.StepM.run_decreasePointer] at hrun
    generalize (if s.pointer < 0 then none else s.input[s.pointer.toNat]?) = ch at hrun
    cases ch with
    | none =>
      simp only [Option.isNone_none, ↓reduceDIte] at hrun
      split at hrun <;> split at hrun <;>
        (subst hrun; dsimp only; first
          | exact ⟨trivial, by simp⟩
          | (exfalso; have hp := DocRec.shorten_preserves_hasOpaque env.doc hstrong.1.1; simp_all [DocRec.hasOpaque]))
    | some ch =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceDIte] at hrun
      split at hrun
      · rename_i hb
        subst hrun; dsimp only; rw [hst]
        have hcb : ch = 'b' := by simpa using hb
        subst hcb
        exact ⟨⟨hstrong.1.1, isSmallString_push_char env.buffer 'b' hstrong.1.2 (by decide)⟩, by simp⟩
      · subst hrun; dsimp only; rw [hst]
        exact ⟨⟨hstrong.1.1, rfl⟩, by simp⟩
  · -- .bodyAlt
    unfold parseDocWith_dispatch parseDocWith_step_bodyAlt parseDocWith_step_body at hrun
    simp only [Bikeshed2Lean.StepM.run_bind, Bikeshed2Lean.StepM.run_currentChar,
      Bikeshed2Lean.StepM.run_dite, Bikeshed2Lean.StepM.run_ite, Bikeshed2Lean.StepM.run_setState, Bikeshed2Lean.StepM.run_setEnv,
      Bikeshed2Lean.StepM.run_pure, Bikeshed2Lean.StepM.run_decreasePointer] at hrun
    generalize (if s.pointer < 0 then none else s.input[s.pointer.toNat]?) = ch at hrun
    cases ch with
    | none =>
      simp only [Option.isNone_none, ↓reduceDIte] at hrun
      split at hrun <;> split at hrun <;>
        (subst hrun; dsimp only; first
          | exact ⟨trivial, by simp⟩
          | (exfalso; have hp := DocRec.shorten_preserves_hasOpaque env.doc hstrong.1.1; simp_all [DocRec.hasOpaque]))
    | some ch =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceDIte] at hrun
      split at hrun
      · rename_i hb
        subst hrun; dsimp only; rw [hst]
        have hcb : ch = 'b' := by simpa using hb
        subst hcb
        exact ⟨⟨hstrong.1.1, isSmallString_push_char env.buffer 'b' hstrong.1.2 (by decide)⟩, by simp⟩
      · subst hrun; dsimp only; rw [hst]
        exact ⟨⟨hstrong.1.1, rfl⟩, by simp⟩
  · -- .opaque
    unfold parseDocWith_dispatch parseDocWith_step_opaque at hrun
    simp only [Bikeshed2Lean.StepM.run_bind, Bikeshed2Lean.StepM.run_currentChar,
      Bikeshed2Lean.StepM.run_dite, Bikeshed2Lean.StepM.run_setState, Bikeshed2Lean.StepM.run_setEnv,
      Bikeshed2Lean.StepM.run_decreasePointer] at hrun
    generalize (if s.pointer < 0 then none else s.input[s.pointer.toNat]?) = ch at hrun
    cases ch with
    | none =>
      simp only [Option.isNone_none, ↓reduceDIte] at hrun
      subst hrun; dsimp only; exact ⟨trivial, by simp⟩
    | some _ =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceDIte] at hrun
      split at hrun <;> (
        subst hrun; dsimp only; rw [hst]
        split
        · exact ⟨rfl, by simp⟩
        · rename_i heq
          have hopq : DocRec.hasOpaque env.doc = true := hstrong.1
          simp [DocRec.hasOpaque, heq] at hopq)
  · -- .tail
    unfold parseDocWith_dispatch parseDocWith_step_tail at hrun
    simp only [Bikeshed2Lean.StepM.run_bind, Bikeshed2Lean.StepM.run_dite,
      Bikeshed2Lean.StepM.run_setEnv, Bikeshed2Lean.StepM.run_pure, Bikeshed2Lean.StepM.run_finish] at hrun
    split at hrun <;> (subst hrun; trivial)

private def parseDoc_invBundle : parseDocWith_Invariants :=
  fun doc stateOverride =>
    { StrongInv := docStrongInv
      init := by
        intro st env hinit
        refine ⟨hinit.1, ?_⟩
        intro hst
        rcases hinit with ⟨_, _, hso, hnone, hsteq, hdoceq, _⟩
        simp only [Bikeshed2Lean.isIdentical, beq_iff_eq] at hso
        rcases hso with rfl | rfl | rfl
        · have hd := hnone rfl
          subst hd
          rw [hdoceq]
          rfl
        · simp at hsteq; rw [hsteq] at hst; cases hst
        · simp at hsteq; rw [hsteq] at hst; cases hst
      weaken := fun _ _ h => h.1
      post := fun _ _ _ => trivial
      preserve_ok := fun s hstrong s' hrun =>
        parseDoc_step_preserves s.state s.env hstrong s rfl rfl (.ok (), s') hrun
      preserve_done := fun s hstrong s' hrun =>
        parseDoc_step_preserves s.state s.env hstrong s rfl rfl (.error .done, s') hrun
      preserve_fail := fun s hstrong s' hrun =>
        parseDoc_step_preserves s.state s.env hstrong s rfl rfl (.error .fail, s') hrun
    }

#guard (parseDocWith parseDoc_invBundle "a:xy").env.doc.path == DocPath.opaque ⟨"aa", by decide⟩
#guard (resetDocWith parseDoc_invBundle ({} : DocRec) "a:x").isSome
#guard (updateBodyWith parseDoc_invBundle ({ tag := ⟨"alpha", by decide⟩, path := .list [⟨"old", by decide⟩] }) "b" (by intro _; rfl)).path == DocPath.list [⟨"b", by decide⟩]
end ToyApp
"""
            typecheck_lean(clean_combined, checks=pass4_checks)

    def test_fail_closed_unrecognized_mid_assert_and_orphan_invariant(self) -> None:
        bad_assert_spec = make_spec(
            """
<section lean>
<h2>Bad Assert</h2>
<div algorithm lean-name="badAssert" lean-params="(x : Nat)" lean-ret="Nat">
<p>To <dfn export>bad assert</dfn> given <var>x</var>:</p>
<ol>
  <li>Assert: the moon is made of green cheese.</li>
  <li>Return <var>x</var>.</li>
</ol>
</div>
</section>
            """
        )
        with self.assertRaises(CompileError):
            compile_spec_text(bad_assert_spec)

        orphan_inv_spec = make_spec(
            """
<section lean>
<h2>Orphan Invariant</h2>
<p class="invariant">Every widget is shiny.</p>
</section>
            """
        )
        with self.assertRaises(CompileError):
            compile_spec_text(orphan_inv_spec)


class TestOptionalBareLean(unittest.TestCase):
    """Verify bare `lean` is optional whenever any other `lean-*` attribute (except `lean-ignore`) is present."""

    def test_optional_bare_lean_compiles_and_ignores_non_opted_prose(self) -> None:
        bs_source = make_spec(
            """
<h2 id="s-set" lean-kind="set" lean-type="Char">Heading Opt-In</h2>
<p>An <dfn export id="alpha-rune">alpha rune</dfn> is U+0061 (a).</p>

<h2 id="s-out">Opted-Out Section</h2>
<p>Unrecognized prose with <var>x</var> and <dfn><var>y</var></dfn> must stay ignored.</p>
<p lean-ignore>Explicitly ignored prose must also stay ignored.</p>
<p>A <dfn export id="direct-rune" lean-kind="set" lean-type="Char">direct rune</dfn> is U+0062 (b).</p>
<p lean-kind="const" lean-type="Nat" lean-name="paraNum">The <dfn export id="para-num">para number</dfn> is 9.</p>

<section lean-kind="const" lean-type="Nat">
  <p>The <dfn export id="sec-num">section number</dfn> is 12.</p>
</section>

<div algorithm="named check" lean-name="checkAlpha" lean-params="(c : Char)" lean-ret="Bool">
  <p>To <dfn export id="op-check-alpha">check alpha</dfn> given <var>c</var>:</p>
  <ol>
    <li>If <var>c</var> is an [=alpha rune=], then return true.</li>
    <li>Return false.</li>
  </ol>
</div>

<div id="anon-check" algorithm="anon check" lean-name="checkDirect" lean-params="(c : Char)" lean-ret="Bool">
  <p>To check direct given <var>c</var>:</p>
  <ol>
    <li>If <var>c</var> is a [=direct rune=], then return true.</li>
    <li>Return false.</li>
  </ol>
</div>

<table lean-kind="enum" lean-name="TblKind">
  <tr><td><dfn id="tk-one">one</dfn></td></tr>
</table>

<dl lean-kind="enum" lean-name="DlKind">
  <dt><dfn id="dk-two">two</dfn></dt>
  <dd>Two.</dd>
</dl>

<ul lean-kind="enum" lean-name="UlKind">
  <li><dfn id="uk-three">three</dfn></li>
</ul>
""",
            extra_meta="Lean-Namespace: SynthOpt\n",
        )
        lean_code, manifest, _html = compile_spec_text(bs_source)
        for expected in (
            "def isAlphaRune",
            "def isDirectRune",
            "def paraNum",
            "def sectionNumber",
            "def checkAlpha",
            "def checkDirect",
            "inductive TblKind",
            "inductive DlKind",
            "inductive UlKind",
        ):
            self.assertIn(expected, lean_code)
        self.assertEqual(manifest["symbols"]["uk-three"]["lean_name"], "SynthOpt.UlKind.three")
        typecheck_lean(lean_code)

    def test_var_lean_type_fails_closed(self) -> None:
        bs_source = make_spec(
            """
<div algorithm="bad var type" lean-name="badVarType" lean-ret="Nat">
  <p>To <dfn export id="op-bad-var">bad var</dfn> given <var lean-type="Nat">x</var>:</p>
  <ol><li>Return <var>x</var>.</li></ol>
</div>
""",
            extra_meta="Lean-Namespace: SynthVarErr\n",
        )
        with self.assertRaises(CompileError) as src_ctx:
            compile_spec_text(bs_source)
        self.assertIn("not supported on <var>", str(src_ctx.exception))

        # Even if a DOM bypasses Bikeshed validation with `data-lean-type`, raw `lean-type`,
        # or `bs-lean-type` (`rareBs`) on `<var>`, `SpecCompiler.compile()` fails closed with `CompileError`.
        base_source = make_spec(
            """
<div algorithm="var type guard" lean-name="varTypeGuard" lean-params="(x : Nat)" lean-ret="Nat">
  <p>To <dfn export id="op-var-guard">var guard</dfn> given <var>x</var>:</p>
  <ol><li>Return <var>x</var>.</li></ol>
</div>
""",
            extra_meta="Lean-Namespace: SynthVarGuard\n",
        )
        for bad_attr, expected_reported in (
            ("data-lean-type", "data-lean-type"),
            ("lean-type", "lean-type"),
            ("bs-lean-type", "lean-type"),
        ):
            compiler = SpecCompiler(content=base_source, source_name="synthetic.bs")
            try:
                var_el = next(el for el in compiler.loaded.root.iterElements() if el.tag == "var")
                var_el.set(bad_attr, "Nat")
                with self.assertRaises(CompileError) as ctx:
                    compiler.compile()
                self.assertIn(expected_reported, str(ctx.exception))
            finally:
                compiler.loaded.spec.close()


class TestPackagingAndCliResolution(unittest.TestCase):
    """Verify PEP 621 packaging metadata and `b2l.cli` Bikeshed resolution rules."""

    def test_pyproject_metadata(self) -> None:
        pyproject_path = B2L_DIR / "pyproject.toml"
        data = tomllib.loads(pyproject_path.read_text(encoding="utf-8"))
        self.assertEqual(data["build-system"]["build-backend"], "setuptools.build_meta")
        self.assertEqual(data["project"]["name"], "bikeshed2lean")
        self.assertIn("bikeshed", data["project"]["dependencies"])
        self.assertEqual(data["project"]["scripts"]["bikeshed2lean"], "b2l.cli:main")
        self.assertEqual(data["tool"]["setuptools"]["packages"]["find"]["include"], ["b2l*"])

    def test_resolve_bikeshed_modes(self) -> None:
        with tempfile.TemporaryDirectory(prefix="b2l_cli_res_") as temp_dir:
            temp_path = Path(temp_dir)
            patched_root = temp_path / "patched_repo"
            (patched_root / "bikeshed").mkdir(parents=True)
            (patched_root / "bikeshed" / "lean.py").write_text("# stub\n", encoding="utf-8")

            unpatched_root = temp_path / "unpatched_repo"
            (unpatched_root / "bikeshed").mkdir(parents=True)

            # 1. Active environment already provides patched `bikeshed`: ZERO `sys.path` mutation.
            patched_spec = importlib.machinery.ModuleSpec("bikeshed", loader=None, is_package=True)
            patched_spec.submodule_search_locations = [str(patched_root / "bikeshed")]
            orig_path = ["/sentinel", *sys.path]
            with mock.patch.object(sys, "path", list(orig_path)) as fake_path, mock.patch.object(
                importlib.util, "find_spec", return_value=patched_spec
            ):
                b2l_cli._resolve_bikeshed(None)
                self.assertEqual(fake_path, orig_path)

            # 2. Explicit `--bikeshed-dir` prepends to `sys.path` and rejects unpatched dirs.
            with mock.patch.object(sys, "path", list(orig_path)) as fake_path:
                b2l_cli._resolve_bikeshed(patched_root)
                self.assertEqual(fake_path[0], str(patched_root.resolve()))
            with self.assertRaises(b2l_cli.BikeshedResolutionError):
                b2l_cli._resolve_bikeshed(unpatched_root)

            # 3. `spec is None` with valid sibling `../bikeshed/bikeshed/lean.py`: prepends sibling fallback.
            checkout_parent = temp_path / "workspace"
            sibling_bs_source = checkout_parent / "bikeshed"
            package_root = checkout_parent / "bikeshed2lean"
            (sibling_bs_source / "bikeshed").mkdir(parents=True)
            (sibling_bs_source / "bikeshed" / "lean.py").write_text("# stub\n", encoding="utf-8")
            package_root.mkdir(parents=True)
            with mock.patch.object(sys, "path", list(orig_path)) as fake_path, mock.patch.object(
                importlib.util, "find_spec", return_value=None
            ):
                b2l_cli._resolve_bikeshed(None, package_root=package_root)
                self.assertEqual(fake_path[0], str(sibling_bs_source.resolve()))

            # 4. `spec is None` with no sibling checkout: clear error recommending `pip install -e /path/to/patched-bikeshed -e .`.
            isolated_package = temp_path / "isolated" / "bikeshed2lean"
            isolated_package.mkdir(parents=True)
            with mock.patch.object(importlib.util, "find_spec", return_value=None):
                with self.assertRaises(b2l_cli.BikeshedResolutionError) as error_context:
                    b2l_cli._resolve_bikeshed(None, package_root=isolated_package)
                self.assertIn("pip install -e /path/to/patched-bikeshed -e .", str(error_context.exception))
                self.assertIn("--bikeshed-dir", str(error_context.exception))

            # 5. Active environment provides unpatched `bikeshed`: clear error + exit 1 in `main()`.
            unpatched_spec = importlib.machinery.ModuleSpec("bikeshed", loader=None, is_package=True)
            unpatched_spec.submodule_search_locations = [str(unpatched_root / "bikeshed")]
            stderr_buffer = io.StringIO()
            with mock.patch.object(importlib.util, "find_spec", return_value=unpatched_spec), mock.patch.object(
                sys, "stderr", stderr_buffer
            ):
                exit_code = b2l_cli.main(["--input", "a.bs", "--output", "a.lean"])
                self.assertEqual(exit_code, 1)
                self.assertIn("unpatched `bikeshed`", stderr_buffer.getvalue())
                self.assertIn("pip install -e /path/to/patched-bikeshed -e .", stderr_buffer.getvalue())


class TestPass7ImplicitImportsAndManualManifests(unittest.TestCase):
    """Verify implicit `Bikeshed2Lean` import/open deduplication and ergonomic hand-authored external manifests."""

    def test_implicit_bikeshed2lean_import_open_and_dedup(self) -> None:
        bs_implicit = make_spec(
            """
<h2 id="s1" lean-kind="const" lean-type="Nat">Nums</h2>
<p>The <dfn export id="c-one">magic one</dfn> is 1.</p>
""",
            extra_meta="Lean-Namespace: SynthImp\n",
        )
        lean1, manifest1, _ = compile_spec_text(bs_implicit)
        self.assertTrue(lean1.startswith("module\n\npublic import Bikeshed2Lean\n"))
        self.assertEqual(lean1.count("public import Bikeshed2Lean"), 1)
        self.assertEqual(lean1.count("open Bikeshed2Lean"), 1)
        self.assertIn("@[expose] public section\n", lean1)
        self.assertTrue(lean1.endswith("\nend\n"))
        self.assertEqual(manifest1["imports"], ["Bikeshed2Lean"])

        bs_explicit = make_spec(
            """
<pre class="biblio">
{
  "extra": {
    "title": "Extra Spec",
    "href": "https://example.test/extra/"
  }
}
</pre>
<p>Depends on [[!extra]].</p>
<h2 id="s1" lean-kind="const" lean-type="Nat">Nums</h2>
<p>The <dfn export id="c-one">magic one</dfn> is 1.</p>
""",
            extra_meta=(
                "Lean-Namespace: SynthImp\n"
                "Lean-Import: Extra.Mod https://example.test/extra main\n"
                "Lean-Import: Extra.Mod https://example.test/extra main\n"
            ),
        )
        lean2, manifest2, _ = compile_spec_text(bs_explicit)
        self.assertEqual(lean2.count("public import Bikeshed2Lean"), 1)
        self.assertEqual(lean2.count("public import Extra.Mod"), 1)
        self.assertIn("module\n\npublic import Bikeshed2Lean\npublic import Extra.Mod\n", lean2)
        self.assertEqual(manifest2["imports"], ["Bikeshed2Lean", "Extra.Mod"])
        typecheck_lean(lean1)

    def test_hand_authored_external_manifest_ergonomics(self) -> None:
        ext_manifest = {
            "schema_version": 1,
            "spec": "ext-codec",
            "base_urls": ["https://example.test/ext-codec/"],
            "symbols": {
                "ext-transform": {
                    "lean_name": "ExtCodec.transform",
                    "kind": "algorithm",
                    "params": "(s : String) (limit : Nat)",
                    "return_type": "String",
                },
            },
        }
        bs_source = make_spec(
            """
<pre class="anchors">
urlPrefix: https://example.test/ext-codec/; spec: ext-codec; type: dfn;
    text: external transform; url: #ext-transform
</pre>
<div algorithm lean-name="runExt" lean-params="(input : String)" lean-ret="String">
<p>To <dfn export id="run-ext">run ext</dfn> given <var>input</var>:</p>
<ol>
  <li>Return the result of [=external transform=] with <var>input</var> and 5.</li>
</ol>
</div>
""",
            extra_meta="Lean-Namespace: SynthExt\n",
        )
        with tempfile.TemporaryDirectory() as td:
            manifest_path = Path(td) / "ext-codec.lean-manifest.json"
            manifest_path.write_text(json.dumps(ext_manifest, indent=2), encoding="utf-8")
            lean_code, _manifest, _ = compile_spec_text(bs_source, import_manifests=[manifest_path])
            self.assertIn("ExtCodec.transform input 5", lean_code)
            prelude = "@[expose] public section\nnamespace ExtCodec\ndef transform (s : String) (_limit : Nat) : String := s\nend ExtCodec\nend\n"
            typecheck_lean(lean_code.replace("public import Bikeshed2Lean\n", "public import Bikeshed2Lean\n\n" + prelude))

    def test_derived_module_and_auto_prelude_import(self) -> None:
        bs_source = make_spec(
            """
<h2 id="s1" lean-kind="const" lean-type="Nat">Nums</h2>
<p>The <dfn export id="c-one">magic one</dfn> is 1.</p>
""",
            extra_meta="Lean-Namespace: SynthAuto\n",
        )
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "SynthAuto"
            out_dir.mkdir(parents=True)
            out_lean = out_dir / "Generated.lean"

            # Without sibling Prelude.lean: derived module is SynthAuto.Generated and Prelude is NOT imported.
            lean_no_pre, man_no_pre, html_no_pre = compile_spec_text(bs_source, output_path=out_lean)
            self.assertEqual(man_no_pre["module"], "SynthAuto.Generated")
            self.assertEqual(man_no_pre["imports"], ["Bikeshed2Lean"])
            self.assertEqual(man_no_pre["symbols"]["c-one"]["data_lean_attrs"]["data-lean-module"], "SynthAuto.Generated")
            self.assertIn('<meta content="SynthAuto.Generated" name="lean-module">', html_no_pre)
            self.assertIn('data-lean-module="SynthAuto.Generated"', html_no_pre)
            self.assertNotIn("public import SynthAuto.Prelude", lean_no_pre)

            # A legacy sibling Manual.lean alone must NOT trigger automatic import.
            (out_dir / "Manual.lean").write_text("module\nnamespace SynthAuto\nend SynthAuto\n", encoding="utf-8")
            lean_legacy, man_legacy, _ = compile_spec_text(bs_source, output_path=out_lean)
            self.assertEqual(man_legacy["imports"], ["Bikeshed2Lean"])
            self.assertNotIn("SynthAuto.Manual", lean_legacy)
            self.assertNotIn("SynthAuto.Prelude", lean_legacy)

            # With sibling Prelude.lean: SynthAuto.Prelude is auto-imported after Lean-Import entries.
            (out_dir / "Prelude.lean").write_text("module\nnamespace SynthAuto\nend SynthAuto\n", encoding="utf-8")
            lean_with_pre, man_with_pre, _ = compile_spec_text(bs_source, output_path=out_lean)
            self.assertEqual(man_with_pre["imports"], ["Bikeshed2Lean", "SynthAuto.Prelude"])
            self.assertIn("module\n\npublic import Bikeshed2Lean\npublic import SynthAuto.Prelude\n", lean_with_pre)

            # Sibling Prelude.lean is auto-imported after explicit Lean-Import entries and deduplicated.
            bs_dup = make_spec(
                """
<pre class="biblio">
{
  "upstream": {
    "title": "Upstream Spec",
    "href": "https://example.test/upstream/"
  }
}
</pre>
<p>Depends on [[!upstream]].</p>
<h2 id="s1" lean-kind="const" lean-type="Nat">Nums</h2>
<p>The <dfn export id="c-one">magic one</dfn> is 1.</p>
""",
                extra_meta=(
                    "Lean-Namespace: SynthAuto\n"
                    "Lean-Import: Upstream https://example.test/upstream main\n"
                    "Lean-Import: Upstream https://example.test/upstream main\n"
                ),
            )
            lean_dup, man_dup, _ = compile_spec_text(bs_dup, output_path=out_lean)
            self.assertEqual(lean_dup.count("public import Upstream"), 1)
            self.assertEqual(lean_dup.count("public import SynthAuto.Prelude"), 1)
            self.assertEqual(man_dup["imports"], ["Bikeshed2Lean", "Upstream", "SynthAuto.Prelude"])


class TestTier1AttributeRemovalInferences(unittest.TestCase):
    """End-to-end synthetic tests for prose/DOM inferences replacing the 19 removed Lean attributes."""

    def test_measure_grammar_converse_alias_transitive_parse_and_dfnless_p(self) -> None:
        bs_source = make_spec(
            """
<section lean>
<h2>Inferred Constructs</h2>

<p>This explanatory normative paragraph has no definitions and compiles cleanly without an explicit ignore attribute.</p>

<table lean-kind="enum" lean-name="ParseErr">
  <tr><td><dfn id="err-bad">bad-part</dfn></td></tr>
</table>

<p>A <dfn export id="hex-digit" lean-kind="set" lean-type="Char">hex digit</dfn> is a code point in the range U+0030 (0) to U+0039 (9), inclusive, or in the range U+0061 (a) to U+0066 (f), inclusive.</p>
<p>A <dfn export id="dec-digit" lean-kind="set" lean-type="Char">dec digit</dfn> is a code point in the range U+0030 (0) to U+0039 (9), inclusive.</p>

<p>A <dfn export id="list-type" lean-kind="type" lean-manual="List">list</dfn> has items.</p>
<p>To check whether a list <var>xs</var> <dfn export id="list-has" lean-kind="algorithm" lean-manual="List.contains" lean-params="{α : Type} [BEq α] (xs : List α) (item : α)" lean-ret="Bool">contains</dfn> <var>item</var>.</p>
<p>A list <var>small</var> is a <dfn export id="is-sub" lean-kind="predicate" lean-name="isSub" lean-params="{α : Type} [BEq α] (small : List α) (big : List α)">sub</dfn> of another list <var>big</var> (and conversely, <var>big</var> is a <dfn export id="is-sup" lean-kind="alias" lean-name="isSup">sup</dfn> of <var>small</var>) if <var>small</var> is empty and <var>big</var> is empty.</p>

<div algorithm lean-name="parseInner" lean-effect="parse" lean-params="(input : String)" lean-ret="String">
<p>To <dfn export id="parse-inner">parse inner</dfn> given <var>input</var>:</p>
<ol>
  <li>If <var>input</var> is the empty string, then [=bad-part=] error and return failure.</li>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<div algorithm lean-name="parseOuter" lean-effect="parse" lean-params="(input : String)" lean-ret="String">
<p>To <dfn export id="parse-outer">parse outer</dfn> given <var>input</var>:</p>
<ol>
  <li>Return the result of running [=parse inner=] on <var>input</var>.</li>
</ol>
</div>

</section>
            """,
            shortname="tier1-infer",
            extra_meta="Lean-Namespace: Tier1Infer\n",
        )
        lean_code, manifest, _ = compile_spec_text(bs_source, source_name="tier1-infer.bs")
        self.assertIn("def isSup {α : Type} [BEq α] (big : List α) (small : List α) : Bool :=\n  isSub small big", lean_code)
        self.assertIn("def parseOuter (input : String) : Bikeshed2Lean.ParseOutcome ParseErr String :=", lean_code)
        self.assertEqual(manifest["symbols"]["parse-outer"]["error_type"], "ParseErr")

        checks = """
namespace Tier1Infer
#guard isSub ([] : List Nat) ([] : List Nat) == true
#guard isSup ([] : List Nat) ([] : List Nat) == true
#guard isSup [1, 2] [1, 2, 3] == false
#guard (parseOuter "").errors == [.badPart]
#guard (parseOuter "ok").value == some "ok"
end Tier1Infer
"""
        typecheck_lean(lean_code, checks=checks)

    def test_removed_lean_attributes_rejected(self) -> None:
        removed_attrs = [
            ('lean-rank="1"', '<dfn lean-rank="1">x</dfn>'),
            ('lean-state="s"', '<dfn lean-state="s">x</dfn>'),
            ('lean-state-var="st"', '<dl lean-state-var="st"><dt>a</dt><dd>b</dd></dl>'),
            ('lean-default="0"', '<dfn lean-default="0">x</dfn>'),
            ('lean-field="f"', '<dfn lean-field="f">x</dfn>'),
            ('lean-member-of="M"', '<dfn lean-member-of="M">x</dfn>'),
            ('lean-alias-of="#x"', '<dfn lean-alias-of="#x">x</dfn>'),
            ('lean-arg-order="a,b"', '<dfn lean-arg-order="a,b">x</dfn>'),
            ('lean-key-col="0"', '<table lean-key-col="0"><tr><td>a</td></tr></table>'),
            ('lean-val-col="1"', '<table lean-val-col="1"><tr><td>a</td></tr></table>'),
            ('lean-key-dfn="k"', '<table lean-key-dfn="k"><tr><td>a</td></tr></table>'),
            ('lean-val-dfn="v"', '<table lean-val-dfn="v"><tr><td>a</td></tr></table>'),
            ('lean-key-type="String"', '<table lean-key-type="String"><tr><td>a</td></tr></table>'),
            ('lean-val-type="Nat"', '<table lean-val-type="Nat"><tr><td>a</td></tr></table>'),
            ('lean-measure-dfn="m"', '<dfn lean-measure-dfn="m">x</dfn>'),
            ('lean-param="n:Nat"', '<dfn lean-param="n:Nat">x</dfn>'),
            ('lean-error-type="E"', '<div algorithm lean-error-type="E"><p>x</p></div>'),
            ('lean-refined-base="String"', '<dfn lean-refined-base="String">x</dfn>'),
            ('lean-module="M"', '<dfn lean-module="M">x</dfn>'),
            ('lean-env-type="MyEnv"', '<div algorithm lean-env-type="MyEnv"><p>x</p></div>'),
            ('data-lean-env-type="MyEnv"', '<div algorithm data-lean-env-type="MyEnv"><p>x</p></div>'),
        ]
        for label, snippet in removed_attrs:
            bs_source = make_spec(f"<section lean>\n<h2>Removed</h2>\n<p>{snippet}</p>\n</section>\n", extra_meta="Lean-Namespace: BadAttr\n")
            with self.subTest(attr=label):
                with self.assertRaises(CompileError):
                    compile_spec_text(bs_source, source_name="removed.bs")


class TestTier2Inferences(unittest.TestCase):
    """End-to-end tests for Pass 15 Tier 2 inferences and explicit-override precedence."""

    def test_all_seven_tier2_inferences_and_overrides(self) -> None:
        bs_source = make_spec(
            """
<section lean>
<h2>Types and Sets</h2>

<p>A <dfn export id="t-byte" lean-kind="type" lean-manual="UInt8">byte</dfn> is an 8-bit integer.</p>
<p>A <dfn export id="t-cp" lean-kind="type" lean-manual="Char">code point</dfn> is a scalar.</p>
<p>A <dfn export id="t-list" lean-kind="type" lean-manual="List">list</dfn> holds items.</p>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds characters.</p>
<p>A <dfn export id="t-pos" lean-kind="type" lean-manual="Nat">position variable</dfn> is an index.</p>
<p>A <dfn export id="t-pair" lean-kind="type" lean-manual="Prod">tuple</dfn> holds two items.</p>

<p>A <dfn export id="t-digit-cp" lean-params="{C : Type} [CharLike C] (c : C)">digit cp</dfn> is a [=code point=] in the range U+0030 (0) to U+0039 (9), inclusive.</p>

<p>A <dfn export id="t-small-str" lean-name="isSmallStr" lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S)" lean-refined-type="SmallStr">small string</dfn> is a string whose code points are all [=digit cp=]s.</p>
<p>A <dfn export id="t-custom-str" lean-name="isCustomStr" lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S)" lean-refined-type="CustomStr" lean-value-type="String">custom string</dfn> is a string whose code points are all [=digit cp=]s.</p>

<p>A <dfn export id="t-mask-fam" lean-name="MaskSet">mask set</dfn> is one of:</p>
<p>The <dfn export id="t-mask-a" lean-ctor="alpha" lean-name="inAlphaMask">alpha mask</dfn> is a [=mask set=] consisting of U+0041 (A).</p>
<p>The <dfn export id="t-mask-b" lean-ctor="beta" lean-name="inBetaMask">beta mask</dfn> is a [=mask set=] consisting of [=alpha mask=] and U+0042 (B).</p>

<p>The <dfn export id="t-const-sep">default sep</dfn> is "<code>:</code>".</p>

<p>A <dfn export id="t-key">special key</dfn> is a string listed in the first column of the following table, with its <dfn export id="t-val">key code</dfn> (null or a nonnegative integer) in the second column:</p>
<table>
  <tr><th>[=special key=]</th><th>[=key code=]</th></tr>
  <tr><td>"foo"</td><td>7</td></tr>
  <tr><td>"bar"</td><td>null</td></tr>
</table>

<table lean-name="ToyErr">
  <tr><td><dfn id="err-empty">empty-input</dfn></td></tr>
  <tr><td><dfn id="err-bad">bad-token</dfn></td></tr>
</table>

<p>A <dfn export id="t-exn" lean-kind="type" lean-manual="String">RangeError</dfn> is an exception.</p>

<p>A <dfn export id="t-res" lean-kind="type" lean-manual="Tier2Demo.StepOut">step out</dfn> is one of:</p>
<p>An <dfn export id="t-res-err" lean-manual="Tier2Demo.StepOut.err" lean-ctor="err">error</dfn> optionally with a [=code point=].</p>

<p>A <dfn export id="t-route" lean-kind="sum" lean-name="DocRoute">doc route</dfn> is one of the following:</p>
<ul>
  <li>a <dfn export for="doc route" id="t-route-raw">raw route</dfn> (a string)</li>
  <li>a list of zero or more strings</li>
</ul>

<p>A <dfn export id="t-box" lean-name="BoxRec" lean-deriving="DecidableEq, Repr, Inhabited">box rec</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="box rec" id="f-box-tag">tag</dfn></dt>
  <dd>A string. It is initially the empty string.</dd>
  <dt><dfn export for="box rec" id="f-box-route">route</dfn></dt>
  <dd>A [=doc route=]. It is initially « ».</dd>
</dl>
<p>A [=box rec=] can be designated as <dfn export id="t-base-box" lean-kind="type" lean-manual="Tier2Demo.BoxRec">base box</dfn>.</p>
<p>A <dfn export id="t-slot-this" lean-kind="const" lean-manual="this">this</dfn> object has:</p>
<ul>
  <li><dfn export id="t-slot-rec" lean-kind="const" lean-manual="u0">record</dfn>: a [=box rec=].</li>
</ul>

<p>A [=box rec=] <dfn export id="p-box-special" lean-name="BoxRec.isSpecial">is special</dfn> if its [=box rec/tag=] is a [=special key=].
A [=box rec=] <dfn export id="p-box-not-special" lean-name="BoxRec.isNotSpecial">is not special</dfn> if it is not [=is special|special=].</p>
<p>A [=box rec=] has a <dfn export for="box rec" id="p-box-raw" lean-name="BoxRec.hasRaw">raw route</dfn> if its [=box rec/route=] is a [=doc route/raw route=].</p>

<p>To <dfn export id="op-oracle" lean-kind="algorithm" lean-manual="oracle.check" lean-context-params="(oracle : ToyOracle)" lean-params="(s : String)" lean-ret="Bool">check via oracle</dfn> a string <var>s</var>.</p>

<h2>Inferred Algorithms, Effects, Params, Returns, State Types, and Context Propagation</h2>

<div algorithm>
<p>To <dfn export id="op-collect-digits">collect digits</dfn> from a [=string=] <var>input</var> given a [=position variable=] <var>position</var>, updating <var>position</var>, run these steps. They return a [=string=].</p>
<ol>
  <li>Let <var>result</var> be the empty string.</li>
  <li>While <var>position</var> is not past the end of <var>input</var> and the code point at <var>position</var> in <var>input</var> is a [=digit cp=]:
    <p class="note">Termination: each iteration strictly decreases the number of remaining code points in <var>input</var>.</p>
    <ol>
      <li>Append the code point at <var>position</var> in <var>input</var> to <var>result</var>.</li>
      <li>Advance <var>position</var> by 1.</li>
    </ol>
  </li>
  <li>Return <var>result</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-skip-digits">skip digits</dfn> from a [=string=] <var>input</var> given a [=position variable=] <var>position</var>, updating <var>position</var>:</p>
<ol>
  <li>[=Collect digits=] from <var>input</var> given <var>position</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-leading-digits">leading digits</dfn> from a [=string=] <var>input</var>, run these steps. They return a [=string=].</p>
<ol>
  <li>Let <var>position</var> be 0.</li>
  <li>Let <var>out</var> be the result of [=collect digits=] from <var>input</var> given <var>position</var>.</li>
  <li>Return <var>out</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-set-tag">set tag</dfn> given a [=box rec=] <var>box</var> and <var>tag</var>, updating <var>box</var>:</p>
<ol>
  <li>Set <var>box</var>'s [=box rec/tag=] to <var>tag</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-maybe-tag">maybe tag</dfn> given a [=string=] <var>input</var>, run these steps. They return failure or a [=string=].</p>
<ol>
  <li>If <var>input</var> is the empty string, then return failure.</li>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-check-input">check input</dfn> given a [=string=] <var>input</var>, run these steps. They return failure or a [=string=].</p>
<ol>
  <li>If <var>input</var> is the empty string, then [=empty-input=] validation error and return failure.</li>
  <li>If the result of running [=check via oracle=] on <var>input</var> is false, then [=bad-token=] validation error and return failure.</li>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-parse-wrapper">parse wrapper</dfn> given a [=string=] <var>input</var>, run these steps. They return failure or a [=string=].</p>
<ol>
  <li>Return the result of running [=check input=] on <var>input</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-strict-check">strict check</dfn> given a [=string=] <var>input</var>, run these steps. They return a [=string=].</p>
<ol>
  <li>If <var>input</var> is the empty string, then throw a [=RangeError=].</li>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<div algorithm>
<p>The <dfn export id="op-byte-count">byte count</dfn> takes a [=list=] of [=byte=]s <var>bytes</var> and returns a nonnegative integer.</p>
<ol>
  <li>Let <var>n</var> be <var>bytes</var>'s length.</li>
  <li>Return <var>n</var>.</li>
</ol>
</div>

<div algorithm>
<p>The <dfn export id="op-pair-out">pair out</dfn> takes a [=small string=] <var>tok</var> and a <var>maskSet</var>. They return a [=tuple=] of a [=small string=] and a [=string=].</p>
<ol>
  <li>Return (<var>tok</var>, [=default sep=]).</li>
</ol>
</div>

<div algorithm="tag setter" lean-name="setTagAttr">
<p>The <dfn export id="setter-tag">tag</dfn> setter steps are:</p>
<ol>
  <li>If the result of running [=check via oracle=] on the given value is false, then throw a [=RangeError=].</li>
  <li>Set [=this=]'s [=record=]'s [=box rec/tag=] to the given value.</li>
</ol>
</div>

<div algorithm="override check" lean-name="overrideAlgo" lean-effect="option" lean-params="(s : String)" lean-ret="String">
<p>To <dfn export id="op-override">override algo</dfn> given a [=string=] <var>s</var>:</p>
<ol>
  <li>Return <var>s</var>.</li>
</ol>
</div>

<h4 dfn algorithm export id="op-codec-step" lean-name="codecStep" lean-params="(st : CodecState) (b : UInt8)" lean-ret="Nat × CodecState">Codec step</h4>
<p>A codec has an associated:</p>
<dl lean-name="CodecState">
  <dt><dfn id="cs-acc">accum</dfn></dt>
  <dd>A nonnegative integer, initially 0.</dd>
</dl>
<ol>
  <li>Set [=accum=] to [=accum=] + 1.</li>
  <li>Return [=accum=].</li>
</ol>

<div algorithm>
<p>A [=string=] <var>s</var> is a <dfn export id="op-oracle-atom">valid oracle atom</dfn> if these steps return true:</p>
<ol>
  <li>Return the result of running [=check via oracle=] on <var>s</var>.</li>
</ol>
</div>

<h3 lean-kind="grammar">Grammar with Inferred Context Params</h3>
<p>A <dfn export id="g-atom">valid atom</dfn> must be a [=valid oracle atom=].</p>
<p>A <dfn export id="g-rel">valid rel</dfn> requires a non-null [=base box=] and must be a [=valid atom=].</p>
<p>A <dfn export id="g-top">valid top</dfn> must be one of the following:</p>
<ul>
  <li>A [=valid atom=].</li>
  <li>A [=valid rel=].</li>
</ul>

</section>
            """,
            shortname="tier2-demo",
            extra_meta="Lean-Namespace: Tier2Demo\n",
        )
        lean_code, manifest, _ = compile_spec_text(bs_source, source_name="tier2-demo.bs")

        # 1. lean-kind inferred across struct, sum, set-family, set, const, lookup-table, enum, predicate, alias, algorithm
        self.assertEqual(manifest["symbols"]["t-box"]["kind"], "struct")
        self.assertEqual(manifest["symbols"]["t-route"]["kind"], "sum")
        self.assertEqual(manifest["symbols"]["t-mask-fam"]["kind"], "set-family")
        self.assertEqual(manifest["symbols"]["t-mask-a"]["kind"], "set")
        self.assertEqual(manifest["symbols"]["t-const-sep"]["kind"], "const")
        self.assertEqual(manifest["symbols"]["t-key"]["kind"], "lookup-table")
        self.assertEqual(manifest["symbols"]["err-empty"]["kind"], "enum")
        self.assertEqual(manifest["symbols"]["p-box-special"]["kind"], "predicate")
        self.assertEqual(manifest["symbols"]["p-box-not-special"]["kind"], "alias")
        self.assertEqual(manifest["symbols"]["op-collect-digits"]["kind"], "algorithm")

        # 2. lean-value-type inferred from lean-refined-type AND `optionally with a <type-ref>`, with explicit override preserved
        self.assertEqual(manifest["symbols"]["t-small-str"]["value_type"], "Tier2Demo.SmallStr")
        self.assertEqual(manifest["symbols"]["t-custom-str"]["value_type"], "String")
        self.assertEqual(manifest["symbols"]["t-res-err"]["value_type"], "Option Char")

        # 3. lean-effect inferred across mut-pos (incl. wrapper, excluding local-let caller), mut-self, option, parse (direct + transitive), except, and explicit override
        self.assertEqual(manifest["symbols"]["op-collect-digits"]["effect"], "mut-pos")
        self.assertEqual(manifest["symbols"]["op-skip-digits"]["effect"], "mut-pos")
        self.assertEqual(manifest["symbols"]["op-leading-digits"]["effect"], "pure")
        self.assertEqual(manifest["symbols"]["op-set-tag"]["effect"], "mut-self")
        self.assertEqual(manifest["symbols"]["op-maybe-tag"]["effect"], "option")
        self.assertEqual(manifest["symbols"]["op-check-input"]["effect"], "parse")
        self.assertEqual(manifest["symbols"]["op-parse-wrapper"]["effect"], "parse")
        self.assertEqual(manifest["symbols"]["op-strict-check"]["effect"], "except")
        self.assertEqual(manifest["symbols"]["setter-tag"]["effect"], "except")
        self.assertEqual(manifest["symbols"]["op-override"]["effect"], "option")

        # 4. lean-params & lean-ret inferred (incl. `<Container> of <Elem>`, `<var>`-name matching, field non-collision, tuple return, Web IDL setter)
        self.assertIn("def setTag (box : BoxRec) (tag : String) : BoxRec :=", lean_code)
        self.assertIn("def byteCount (bytes : List UInt8) : Nat :=", lean_code)
        self.assertIn("def pairOut (tok : SmallStr) (_maskSet : MaskSet) : SmallStr × String :=", lean_code)
        self.assertIn("def setTagAttr (oracle : ToyOracle) (u0 : BoxRec) (newValue : String) : Except String BoxRec :=", lean_code)
        self.assertIn("def overrideAlgo (s : String) : Option String :=", lean_code)

        # 5. lean-state-type inferred on heading-hosted algorithm from sibling `<dl lean-name="CodecState">`
        self.assertIn("structure CodecState where", lean_code)
        self.assertIn("def codecStep (st : CodecState) (_b : UInt8) : Nat × CodecState :=", lean_code)

        # 6. lean-context-params propagated end-to-end across algorithms, setters, AND grammar rules (with auto-discovered `(baseBox : Option BoxRec)`)
        self.assertIn("def checkInput (oracle : ToyOracle) (input : String) : Bikeshed2Lean.ParseOutcome ToyErr String :=", lean_code)
        self.assertIn("def parseWrapper (oracle : ToyOracle) (input : String) : Bikeshed2Lean.ParseOutcome ToyErr String :=", lean_code)
        self.assertIn("def ValidAtom (oracle : ToyOracle) (input : String) : Prop :=", lean_code)
        self.assertIn("def ValidRel (oracle : ToyOracle) (baseBox : Option BoxRec) (input : String) : Prop :=", lean_code)
        self.assertIn("def ValidTop (oracle : ToyOracle) (baseBox : Option BoxRec) (input : String) : Prop :=", lean_code)

        # Typecheck generated Lean under `-DwarningAsError=true`!
        preamble = """
namespace Tier2Demo
structure ToyOracle where
  check : String → Bool

inductive StepOut where
  | err (cp : Option Char)
end Tier2Demo
"""
        checks = """
namespace Tier2Demo
#guard leadingDigits "42abc" == "42"
#guard (setTag {} "foo").isSpecial == true
#guard (setTag {} "baz").isNotSpecial == true
#guard maybeTag "" == none
#guard maybeTag "x" == some "x"
#guard (parseWrapper ⟨fun s => s == "ok"⟩ "ok").value == some "ok"
#guard (parseWrapper ⟨fun _ => false⟩ "bad").errors == [.badToken]
#guard (match strictCheck "" with | .error "" => true | _ => false)
#guard (match setTagAttr ⟨fun s => s == "ok"⟩ {} "ok" with | .ok b => b == { tag := "ok" } | _ => false)
#guard (match setTagAttr ⟨fun _ => false⟩ {} "bad" with | .error "" => true | _ => false)
#guard byteCount [1, 2, 3] == 3
#guard (codecStep {} 0).1 == 1
#guard overrideAlgo "hi" == some "hi"
end Tier2Demo
"""
        typecheck_lean(
            lean_code.replace("namespace Tier2Demo\n", preamble + "\nnamespace Tier2Demo\n", 1),
            checks=checks,
        )

    def test_state_machine_env_type_derived_from_state_type(self) -> None:
        for state_type, expected_env in (
            ("WidgetParserState", "WidgetParserEnv"),
            ("WidgetMode", "WidgetModeEnv"),
            ("State", "StateEnv"),
        ):
            bs_source = make_spec(
                f"""
<section lean>
<h2>Env Derivation</h2>
<table lean-name="DerivErr">
  <tr><td><dfn id="d-err">bad-char</dfn></td></tr>
</table>
<p>The <dfn id="d-c" lean-kind="const" lean-manual="c">c</dfn> is the current code point.</p>
<div algorithm="run-deriv" lean-name="runDeriv" lean-state-type="{state_type}">
<p>The <dfn export id="d-sm">deriv parser</dfn> takes a string <var>input</var>:</p>
<ol>
  <li>Let <var>buffer</var> be the empty string.</li>
  <li>Let <var>state</var> be [=init state=].</li>
  <li>
    <p>Keep running the following state machine by switching on <var>state</var>:</p>
    <p class="note">Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: init state = 1.</p>
    <dl class="switch">
      <dt><dfn id="st-init">init state</dfn></dt>
      <dd>
        <ol>
          <li>If [=c=] is the EOF code point, then return.</li>
          <li>Otherwise, if [=c=] is U+0021 (!), then [=bad-char=] error.</li>
          <li>Otherwise, append [=c=] to <var>buffer</var>.</li>
        </ol>
      </dd>
    </dl>
  </li>
  <li>Return <var>buffer</var>.</li>
</ol>
</div>
</section>
""",
                shortname="env-deriv",
                extra_meta="Lean-Namespace: EnvDeriv\n",
            )
            with self.subTest(state_type=state_type):
                lean_code, _, _ = compile_spec_text(bs_source, source_name="env-deriv.bs")
                self.assertIn(f"inductive {state_type} where", lean_code)
                self.assertIn(f"structure {expected_env} where", lean_code)
                self.assertIn(f"Bikeshed2Lean.StateMachineResult DerivErr {expected_env}", lean_code)

    def test_theorem_blocks_ignored_without_affecting_generated_lean(self) -> None:
        base_body = """
<section lean>
<h2>Theorems Ignored</h2>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds text.</p>
<p>The <dfn export id="c-tag">default tag</dfn> is "<code>ok</code>".</p>
<div algorithm>
<p>To <dfn export id="op-id">echo tag</dfn> given a [=string=] <var>input</var>:</p>
<ol>
  <li>Return <var>input</var>.</li>
</ol>
</div>
</section>
"""
        with_theorems_body = """
<section lean>
<h2>Theorems Ignored</h2>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds text.</p>
<p>The <dfn export id="c-tag">default tag</dfn> is "<code>ok</code>".</p>

Theorem: For every [=string=] <var>s</var>, [=echo tag=] returns <var>s</var> unchanged.

<p class="theorem">The [=default tag=] is non-empty.</p>

<div class="theorem">
  <p>Multi-paragraph theorem callout adjacent to definitions.</p>
</div>

<div algorithm>
<p>To <dfn export id="op-id">echo tag</dfn> given a [=string=] <var>input</var>:</p>
<p class="theorem">Inside algorithm container: [=echo tag=] is total.</p>
<ol>
  <li>Return <var>input</var>.</li>
</ol>
</div>
</section>
"""
        lean_base, _, _ = compile_spec_text(make_spec(base_body, shortname="thm-ign", extra_meta="Lean-Namespace: ThmIgn\n"), source_name="thm.bs")
        lean_with, _, _ = compile_spec_text(make_spec(with_theorems_body, shortname="thm-ign", extra_meta="Lean-Namespace: ThmIgn\n"), source_name="thm.bs")
        # Strip line-number doc comments (`:L<n>`) before comparing generated Lean code.
        strip_lines = lambda s: re.sub(r":L\d+", ":L?", s)
        self.assertEqual(strip_lines(lean_base), strip_lines(lean_with))

        # Also verify custom `Theorem Class:` metadata is ignored cleanly.
        custom_body = """
<section lean>
<h2>Custom Theorem Class</h2>
<p>The <dfn export id="c-tag">default tag</dfn> is "<code>ok</code>".</p>
Theorem: Custom theorem class is also ignored cleanly.
</section>
"""
        lean_custom, _, _ = compile_spec_text(
            make_spec(custom_body, shortname="thm-custom", extra_meta="Lean-Namespace: ThmCustom\nTheorem Class: custom-thm\n"),
            source_name="thm-custom.bs",
        )
        self.assertIn('def defaultTag : String :=\n  "ok"', lean_custom)


class TestStrictSpecAgnosticism(unittest.TestCase):
    """Automated audit asserting ZERO Infra- or URL-specific names in compiler/runtime/Bikeshed Lean support."""

    FORBIDDEN_PATTERNS = [
        r"\binfra\b",
        r"\bc0\s*control\b",
        r"\bc0control\b",
        r"\bipv4\b",
        r"\bipv6\b",
        r"\buts46\b",
        r"\btoascii\b",
        r"\btounicode\b",
        r"\bpercent[_\s-]?encod",
        r"\bspecial[_\s-]?scheme",
        r"\bwindows[_\s-]?drive",
        r"\bvalidation[_\s-]?error",
        r"\bParserState\b",
        r"\bhost[_\s-]?parser\b",
        r"\bnoncharacter\b",
        r"\bsurrogate\b",
        r"\bblob[_\s-]?url\b",
        r"\burl[_\s-]?record\b",
        r"\bopaque[_\s-]?host\b",
        r"\bopaque[_\s-]?path\b",
        r"\burlpath\b",
        r"\bdomainparser\b",
        r"\bpercentencodeset\b",
        r"\bforbidden[_\s-]?host\b",
        r"\bbasic[_\s-]?url[_\s-]?parser\b",
        r"\burl[_\s-]?search[_\s-]?params\b",
        r"\bscheme[_\s-]?start\b",
        r"\bauthority[_\s-]?state\b",
        r"\bfile[_\s-]?host\b",
        r"\bbase[_\s-]?url[_\s-]?invariants?\b",
        r"\bhost[_\s-]?invariants?\b",
        r"\bdefault[_\s-]?port\b",
        r"\bascii[_\s-]?lowercase\b",
        r"\bascii[_\s-]?uppercase\b",
        r"\bascii[_\s-]?whitespace\b",
        r"\bascii[_\s-]?digit\b",
        r"\bascii[_\s-]?alpha\b",
        r"\bascii[_\s-]?hex\b",
        r"\bscalar[\s\\+_-]*value",
        r"\bjsstring\b",
        r"\basciistring\b",
        r"\bisomorphicstring\b",
        r"\bisomorphic[_\s-]?(?:decode|encode)\b",
        r"\bwhatwg\b",
        r"\bOrderedMap\b",
        r"\bOrderedSet\b",
        r"\bTWITTER\b",
        r"\breplace_second\b",
        r"(?<!Bikeshed2Lean\.)(?<!def )\butf16CodeUnits\b",
        r"\butf8[_\s-]?(?:encode|decode|decoder|encoder)\b",
        r"\butf16(?:be|le)\b",
        r"\bioqueue\b",
        r"\bend[_\s-]?of[_\s-]?queue\b",
        r"\bget[_\s-]?output[_\s-]?encoding\b",
        r"\bshift[_\s-]?jis\b",
        r"\bgb18030\b",
        r"\biso[_\s-]?2022\b",
        r"\bwindows[_\s-]?1252\b",
        r"\bbom[_\s-]?sniff\b",
        r"\bhandler[_\s-]?result\b",
        r"\berror[_\s-]?mode\b",
        r"\bprocess[_\s-]?queue\b",
    ]

    def test_zero_spec_specific_identifiers(self) -> None:
        files_to_scan = [
            B2L_DIR / "bikeshed2lean.py",
            B2L_DIR / "pyproject.toml",
        ]
        bs_lean_path: Path | None = None
        bs_spec = importlib.util.find_spec("bikeshed")
        if bs_spec is not None and bs_spec.submodule_search_locations:
            for location in bs_spec.submodule_search_locations:
                candidate = Path(location) / "lean.py"
                if candidate.is_file():
                    bs_lean_path = candidate
                    break
        if bs_lean_path is None and (BS_DIR / "bikeshed" / "lean.py").is_file():
            bs_lean_path = BS_DIR / "bikeshed" / "lean.py"
        if bs_lean_path is not None:
            files_to_scan.append(bs_lean_path)
        files_to_scan.extend(sorted((B2L_DIR / "b2l").glob("*.py")))
        files_to_scan.extend(sorted((B2L_DIR / "lean").rglob("*.lean")))
        test_manual_py = B2L_DIR / "tests" / "test_manual.py"
        if test_manual_py.is_file():
            files_to_scan.append(test_manual_py)
        manual_dir = B2L_DIR / "tests" / "manual"
        if manual_dir.is_dir():
            for ext in ("*.bs", "*.lean", "*.json", "*.txt"):
                files_to_scan.extend(sorted(manual_dir.rglob(ext)))

        compiled = [(pat, re.compile(pat, re.IGNORECASE)) for pat in self.FORBIDDEN_PATTERNS]
        violations: list[str] = []
        for path in files_to_scan:
            if ".lake" in path.parts:
                continue
            text = path.read_text(encoding="utf-8")
            for lineno, line in enumerate(text.splitlines(), start=1):
                for pat, pattern in compiled:
                    if pattern.search(line):
                        violations.append(f"{path}:{lineno} matches /{pat}/: {line.strip()}")

        self.assertEqual(violations, [], "Spec-specific identifiers found:\n" + "\n".join(violations))


class TestPass20LakeIntegrationAndNormativeImports(unittest.TestCase):
    """Tests for `Lean-Root`, git `Lean-Import`, normative ref checking, managed `lakefile.toml`, and Lake manifest discovery."""

    def test_lean_root_optional_rev_subdir_and_bare_import_rejected(self) -> None:
        bs_root = make_spec(
            """
<pre class="biblio">
{
  "up-a": {"title": "Up A", "href": "https://example.test/up-a/"},
  "up-b": {"title": "Up B", "href": "https://example.test/up-b/"},
  "up-c": {"title": "Up C", "href": "https://example.test/up-c/"}
}
</pre>
<p>Uses [[!up-a]], [[!up-b]], and [[!up-c]].</p>
<h2 id="s1" lean-kind="const" lean-type="Nat">Nums</h2>
<p>The <dfn export id="c-one">magic one</dfn> is 1.</p>
""",
            extra_meta=(
                "Lean-Namespace: SynthRoot\n"
                "Lean-Root: formal/lean\n"
                "Lean-Import: UpA https://example.test/up-a\n"
                "Lean-Import: UpB https://example.test/up-b dev\n"
                "Lean-Import: UpC https://example.test/up-c v2 .\n"
            ),
        )
        with tempfile.TemporaryDirectory() as td:
            temp_dir_path = Path(td)
            man_paths: list[Path] = []
            for namespace, spec_path in (("UpA", "up-a"), ("UpB", "up-b"), ("UpC", "up-c")):
                manifest_path = temp_dir_path / f"{spec_path}.lean-manifest.json"
                manifest_path.write_text(
                    json.dumps(
                        {
                            "schema_version": 1,
                            "spec": spec_path,
                            "base_urls": [f"https://example.test/{spec_path}/"],
                            "namespace": namespace,
                            "module": f"{namespace}.Generated",
                            "symbols": {},
                        }
                    ),
                    encoding="utf-8",
                )
                man_paths.append(manifest_path)
            lean_code, manifest, html = compile_spec_text(bs_root, import_manifests=man_paths)
            self.assertIn('<meta content="formal/lean" name="lean-root">', html)
            self.assertEqual(manifest["imports"], ["Bikeshed2Lean", "UpA", "UpB", "UpC"])
            self.assertIn("public import UpA\npublic import UpB\npublic import UpC\n", lean_code)

        # Bare single-token `Lean-Import: Foo` must fail closed with CompileError.
        bs_bare = make_spec(
            '<h2 id="s1" lean-kind="const" lean-type="Nat">Nums</h2>\n'
            '<p>The <dfn export id="c-one">magic one</dfn> is 1.</p>\n',
            extra_meta="Lean-Namespace: SynthBare\nLean-Import: BarePkg\n",
        )
        with self.assertRaises(CompileError) as error_context:
            compile_spec_text(bs_bare)
        self.assertIn("Lean-Import expects '<Namespace> <git-url> [<rev> [<subDir>]]'", str(error_context.exception))

    def test_managed_lakefile_sync_and_check_catches_extra_or_missing_deps(self) -> None:
        bs_source = make_spec(
            """
<pre class="biblio">
{
  "up-a": {"title": "Up A", "href": "https://example.test/up-a/"},
  "up-b": {"title": "Up B", "href": "https://example.test/up-b/"},
  "up-c": {"title": "Up C", "href": "https://example.test/up-c/"}
}
</pre>
<p>Uses [[!up-a]], [[!up-b]], and [[!up-c]].</p>
<h2 id="s1" lean-kind="const" lean-type="Nat">Nums</h2>
<p>The <dfn export id="c-one">magic one</dfn> is 1.</p>
""",
            extra_meta=(
                "Lean-Namespace: SynthLake\n"
                "Lean-Import: UpA https://example.test/up-a\n"
                "Lean-Import: UpB https://example.test/up-b main lean\n"
                "Lean-Import: UpC https://example.test/up-c v1 .\n"
            ),
        )
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_dir = root / "lean"
            out_lean = lean_dir / "SynthLake" / "Generated.lean"
            out_man = lean_dir / "synth-lake.lean-manifest.json"
            lakefile = lean_dir / "lakefile.toml"
            bs_path = root / "spec.bs"
            bs_path.write_text(bs_source, encoding="utf-8")
            lean_dir.mkdir(parents=True)

            man_paths: list[Path] = []
            for namespace, spec_path in (("UpA", "up-a"), ("UpB", "up-b"), ("UpC", "up-c")):
                manifest_path = root / f"{spec_path}.lean-manifest.json"
                manifest_path.write_text(
                    json.dumps(
                        {
                            "schema_version": 1,
                            "spec": spec_path,
                            "base_urls": [f"https://example.test/{spec_path}/"],
                            "namespace": namespace,
                            "module": f"{namespace}.Generated",
                            "symbols": {},
                        }
                    ),
                    encoding="utf-8",
                )
                man_paths.append(manifest_path)

            base_lakefile = (
                'name = "SynthLake"\n'
                'version = "0.1.0"\n'
                'defaultTargets = ["SynthLake"]\n\n'
                "[[require]]\n"
                'name = "Bikeshed2Lean"\n'
                'git = "https://example.test/bikeshed2lean"\n'
                'subDir = "lean"\n\n'
                f"{BEGIN_DEPS_MARKER}\n"
                f"{END_DEPS_MARKER}\n\n"
                "[[lean_lib]]\n"
                'name = "SynthLake"\n'
            )
            lakefile.write_text(base_lakefile, encoding="utf-8")

            def _run_cli(*extra_args: str) -> subprocess.CompletedProcess[str]:
                cmd = [
                    sys.executable,
                    str(CLI_SCRIPT),
                    "--input",
                    str(bs_path),
                    "--output",
                    str(out_lean),
                    "--manifest-out",
                    str(out_man),
                ]
                for manifest_path in man_paths:
                    cmd.extend(["--import-manifest", str(manifest_path)])
                if _NEEDS_BIKESHED_DIR_ARG:
                    cmd.extend(["--bikeshed-dir", str(BS_DIR)])
                cmd.extend(extra_args)
                return subprocess.run(cmd, capture_output=True, text=True)

            # 1. Write mode auto-detects lean/lakefile.toml and syncs the managed block while preserving Bikeshed2Lean.
            res_write = _run_cli()
            self.assertEqual(res_write.returncode, 0, f"CLI failed:\n{res_write.stdout}\n{res_write.stderr}")
            synced = lakefile.read_text(encoding="utf-8")
            self.assertIn('name = "Bikeshed2Lean"\n', synced)
            expected_block = (
                f"{BEGIN_DEPS_MARKER}\n"
                "[[require]]\n"
                'name = "UpA"\n'
                'git = "https://example.test/up-a"\n'
                'subDir = "lean"\n\n'
                "[[require]]\n"
                'name = "UpB"\n'
                'git = "https://example.test/up-b"\n'
                'rev = "main"\n'
                'subDir = "lean"\n\n'
                "[[require]]\n"
                'name = "UpC"\n'
                'git = "https://example.test/up-c"\n'
                'rev = "v1"\n'
                f"{END_DEPS_MARKER}"
            )
            self.assertIn(expected_block, synced)
            # UpA omitted rev (default branch); UpC used '.' so subDir omitted.
            self.assertNotIn('name = "UpA"\ngit = "https://example.test/up-a"\nrev =', synced)
            self.assertNotIn('name = "UpC"\ngit = "https://example.test/up-c"\nrev = "v1"\nsubDir =', synced)

            # 2. --check passes cleanly when synced.
            res_ok = _run_cli("--check")
            self.assertEqual(res_ok.returncode, 0, f"--check failed:\n{res_ok.stderr}")

            # 3. --check FAILS when an extra undeclared spec dep is added inside the managed block.
            extra_dep = synced.replace(
                END_DEPS_MARKER,
                '\n[[require]]\nname = "RogueSpec"\ngit = "https://example.test/rogue"\n' + END_DEPS_MARKER,
            )
            lakefile.write_text(extra_dep, encoding="utf-8")
            res_extra = _run_cli("--check")
            self.assertEqual(res_extra.returncode, 1)
            self.assertIn("RogueSpec", res_extra.stderr)

            # 4. --check FAILS when lakefile.toml lacks the managed block while Lean-Import entries exist.
            no_markers = (
                'name = "SynthLake"\n'
                'version = "0.1.0"\n'
                "[[lean_lib]]\n"
                'name = "SynthLake"\n'
            )
            lakefile.write_text(no_markers, encoding="utf-8")
            res_missing = _run_cli("--check")
            self.assertEqual(res_missing.returncode, 1)
            self.assertIn(f"MISSING '{BEGIN_DEPS_MARKER}'", res_missing.stderr)

            # 5. Explicit --lakefile pointing to a nonexistent path fails closed.
            bad_lakefile_result = _run_cli("--lakefile", str(root / "nonexistent-lakefile.toml"))
            self.assertEqual(bad_lakefile_result.returncode, 1)

    def test_normative_reference_check_for_lean_imports(self) -> None:
        # Missing normative citation (only informative [[up-core]]) must raise CompileError.
        bs_informative_only = make_spec(
            """
<pre class="biblio">
{
  "up-core": {"title": "Up Core", "href": "https://example.test/up-core/"}
}
</pre>
<p class="note">Informative mention [[up-core]] is not normative.</p>
<h2 id="s1" lean-kind="const" lean-type="Nat">Nums</h2>
<p>The <dfn export id="c-one">magic one</dfn> is 1.</p>
""",
            extra_meta="Lean-Namespace: SynthNorm\nLean-Import: UpCore https://example.test/up-core main\n",
        )
        with tempfile.TemporaryDirectory() as td:
            manifest_path = Path(td) / "up-core.lean-manifest.json"
            manifest_path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "spec": "up-core",
                        "base_urls": ["https://example.test/up-core/"],
                        "namespace": "UpCore",
                        "module": "UpCore.Generated",
                        "symbols": {},
                    }
                ),
                encoding="utf-8",
            )
            with self.assertRaises(CompileError) as error_context:
                compile_spec_text(bs_informative_only, import_manifests=[manifest_path])
            self.assertIn("not cited as a normative reference", str(error_context.exception))

            # Changing to normative [[!up-core]] passes cleanly.
            bs_normative = bs_informative_only.replace(
                '<p class="note">Informative mention [[up-core]] is not normative.</p>',
                "<p>Normatively depends on [[!up-core]].</p>",
            )
            lean_code, _, _ = compile_spec_text(bs_normative, import_manifests=[manifest_path])
            self.assertIn("public import UpCore\n", lean_code)

    def test_lake_manifest_discovery_via_lean_src_path_and_overrides(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            workspace = Path(td)
            up_lean = workspace / "up_pkg" / "lean"
            down_lean = workspace / "down_pkg" / "lean"
            up_lean.mkdir(parents=True)
            (down_lean / ".lake").mkdir(parents=True)

            # Upstream Lake package with its generated manifest at package root.
            (up_lean / "lakefile.toml").write_text('name = "UpPkg"\nversion = "0.1.0"\n', encoding="utf-8")
            (up_lean / "up-pkg.lean-manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "spec": "up-pkg",
                        "base_urls": ["https://example.test/up-pkg/"],
                        "namespace": "UpPkg",
                        "module": "UpPkg.Generated",
                        "symbols": {
                            "up-digit": {
                                "spec": "up-pkg",
                                "id": "up-digit",
                                "lean_name": "UpPkg.isUpDigit",
                                "local_name": "isUpDigit",
                                "kind": "set",
                                "type": "Char → Bool",
                                "params": [{"name": "c", "type": "Char"}],
                                "return_type": "Bool",
                            },
                        },
                    }
                ),
                encoding="utf-8",
            )

            # Downstream package also has its OWN stale manifest in down_lean/ (must be ignored by auto-discovery!)
            # plus a hand-authored external manifest passed via explicit --import-manifest.
            (down_lean / "down-pkg.lean-manifest.json").write_text(
                json.dumps({"schema_version": 1, "spec": "down-pkg", "namespace": "DownPkg", "symbols": {}}),
                encoding="utf-8",
            )
            ext_man = workspace / "ext-oracle.lean-manifest.json"
            ext_man.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "spec": "ext-oracle",
                        "base_urls": ["https://example.test/ext-oracle/"],
                        "symbols": {
                            "ext-check": {
                                "lean_name": "ExtOracle.check",
                                "kind": "algorithm",
                                "params": "(c : Char)",
                                "return_type": "Bool",
                            },
                        },
                    }
                ),
                encoding="utf-8",
            )

            lakefile = down_lean / "lakefile.toml"
            lakefile.write_text(
                'name = "DownPkg"\nversion = "0.1.0"\n\n'
                f"{BEGIN_DEPS_MARKER}\n"
                "[[require]]\n"
                'name = "UpPkg"\n'
                'git = "https://example.test/up-pkg"\n'
                'rev = "main"\n'
                'subDir = "lean"\n'
                f"{END_DEPS_MARKER}\n",
                encoding="utf-8",
            )
            (down_lean / "lake-manifest.json").write_text(
                json.dumps({"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": "DownPkg", "lakeDir": ".lake"}),
                encoding="utf-8",
            )
            # Local override using path relative to down_lean/ (project dir, matching Lake v5.0.0).
            (down_lean / ".lake" / "package-overrides.json").write_text(
                json.dumps(
                    {
                        "version": "1.3.0",
                        "packagesDir": ".lake/packages",
                        "packages": [
                            {"type": "path", "name": "UpPkg", "inherited": False, "dir": "../../up_pkg/lean"},
                        ],
                    }
                ),
                encoding="utf-8",
            )

            down_bs_source = make_spec(
                """
<pre class="biblio">
{
  "up-pkg": {"title": "Up Pkg", "href": "https://example.test/up-pkg/"},
  "ext-oracle": {"title": "Ext Oracle", "href": "https://example.test/ext-oracle/"}
}
</pre>
<pre class="anchors">
urlPrefix: https://example.test/up-pkg/; spec: up-pkg; type: dfn;
    text: up digit; url: #up-digit
urlPrefix: https://example.test/ext-oracle/; spec: ext-oracle; type: dfn;
    text: ext check; url: #ext-check
</pre>
<p>Depends on [[!up-pkg]] and [[!ext-oracle]].</p>
<h2 id="s1" lean>Downstream</h2>
<p>A <dfn export id="down-char" lean-kind="set" lean-type="Char">down char</dfn> is an [=up digit=] or U+002D (-).</p>
<div algorithm lean-name="runCheck" lean-params="(c : Char)" lean-ret="Bool">
<p>To <dfn export id="run-chk">run check</dfn> given <var>c</var>:</p>
<ol>
  <li>Return the result of [=ext check=] with <var>c</var>.</li>
</ol>
</div>
""",
                shortname="down-pkg",
                extra_meta="Lean-Namespace: DownPkg\nLean-Import: UpPkg https://example.test/up-pkg main lean\n",
            )
            out_lean = down_lean / "DownPkg" / "Generated.lean"

            # Mode 1: Discover UpPkg manifest purely via LEAN_SRC_PATH (with explicit --import-manifest only for ext-oracle).
            lean_via_env, _, _ = compile_spec_text(
                down_bs_source,
                import_manifests=[ext_man],
                output_path=out_lean,
                env={"LEAN_SRC_PATH": f"{up_lean}{os.pathsep}{down_lean}"},
            )
            self.assertIn("UpPkg.isUpDigit", lean_via_env)
            self.assertIn("ExtOracle.check c", lean_via_env)

            # Mode 2: Discover UpPkg manifest purely via lake-manifest.json + .lake/package-overrides.json (empty LEAN_SRC_PATH).
            lean_via_override, _, _ = compile_spec_text(
                down_bs_source,
                import_manifests=[ext_man],
                output_path=out_lean,
                lakefile_path=lakefile,
                env={"LEAN_SRC_PATH": ""},
            )
            self.assertIn("UpPkg.isUpDigit", lean_via_override)
            self.assertIn("ExtOracle.check c", lean_via_override)


class TestPass22SumAndFullStructInvariants(unittest.TestCase):
    """Verify sum-type & multi-clause struct invariants, topological ordering, and decoupled mid-parse invariants."""

    def test_sum_and_full_struct_invariants_with_non_default_invariant_and_setters(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            temp_dir_path = Path(td)
            core_bs_source = make_spec(
                """
<h2 id="core-sets" lean>Core Sets</h2>
<p>A <dfn export id="core-alpha" lean-kind="set" lean-type="Char">core alpha</dfn> is a code point in the range U+0061 (a) to U+007A (z), inclusive, or in the range U+0041 (A) to U+005A (Z), inclusive.</p>
<p>A <dfn export id="core-alnum" lean-kind="set" lean-type="Char">core alnum</dfn> is a [=core alpha=] or a code point in the range U+0030 (0) to U+0039 (9), inclusive.</p>
<p>A <dfn export id="core-char" lean-kind="set" lean-params="{C : Type} [CharLike C] (c : C)">core char</dfn> is a code point in the range U+0000 NULL to U+007F DELETE, inclusive.</p>
<p>A <dfn export id="core-text" lean-kind="predicate" lean-refined-type="CoreText" lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S)">core text</dfn> is a string whose code points are all [=core char=].</p>
<p>A <dfn export id="core-u16" lean-kind="type" lean-manual="UInt16">16-bit uint</dfn> is a 16-bit unsigned integer.</p>
<p>To <dfn export id="core-lower" lean-kind="algorithm" lean-manual="CoreLib.toLower" lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S)" lean-ret="S">core lowercase</dfn> a string, lowercase its letters.</p>
<p>A <dfn export id="this-ref" lean-kind="const" lean-manual="this">this</dfn> receiver.</p>
""",
                shortname="corelib",
                extra_meta="Lean-Namespace: CoreLib\n",
            )
            core_lean, core_manifest, _ = compile_spec_text(core_bs_source)
            core_man_path = temp_dir_path / "corelib.lean-manifest.json"
            core_man_path.write_text(json.dumps(core_manifest, indent=2), encoding="utf-8")

            app_bs_source = make_spec(
                """
<pre class="biblio">
{
  "corelib": {"title": "Core Lib", "href": "https://example.test/corelib/"}
}
</pre>
<pre class="anchors">
urlPrefix: https://example.test/corelib/; spec: corelib; type: dfn;
    text: core alpha; url: #core-alpha
    text: core alnum; url: #core-alnum
    text: core text; url: #core-text
    text: 16-bit uint; url: #core-u16
    text: core lowercase; url: #core-lower
    text: this; url: #this-ref
</pre>
<p>Depends on [[!corelib]].</p>

<h2 id="endpoint-rep">Endpoint representation</h2>
<p>An <dfn export id="ep-kind" lean lean-kind="sum" lean-manual="Proto.Endpoint">endpoint</dfn> is one of the following:</p>
<ul lean>
  <li>a <a>named endpoint</a></li>
  <li>a <a>short addr</a></li>
  <li>a <a>quad addr</a></li>
  <li>a <a>raw endpoint</a></li>
  <li>a <a>blank endpoint</a></li>
</ul>
<p>A <dfn export id="ep-named" lean-kind="type" lean-manual="Proto.NamedEp">named endpoint</dfn> is a non-empty <a>core text</a>.</p>
<p>A <dfn export id="ep-num">numeric address</dfn> is a <a>short addr</a> or a <a>quad addr</a>.</p>
<p>A <dfn export id="ep-short" lean-kind="type" lean-manual="UInt32" lean-ctor="shortAddr">short addr</dfn> is a 32-bit unsigned integer.</p>
<p>A <dfn export id="ep-quad" lean-kind="type" lean-manual="List UInt16" lean-ctor="quadAddr">quad addr</dfn> is a list of 4 16-bit unsigned integers, also known as a <a>quad addr</a>'s <dfn export for="quad addr" id="ep-quad-slots">slots</dfn>.</p>
<p>A <dfn export id="ep-raw" lean-kind="type" lean-manual="Proto.RawEp">raw endpoint</dfn> is a non-empty <a>core text</a>.</p>
<p>A <dfn export id="ep-blank" lean-kind="const" lean-manual="Proto.Endpoint.blank">blank endpoint</dfn> is the empty string.</p>

<p class="invariant" id="inv-ep-named" lean>Given <var>name</var> (a <a>named endpoint</a>), <var>name</var> does not contain any <a>banned named char</a>.</p>
<p class="invariant" id="inv-ep-quad" lean>Given <var>addr</var> (a <a>quad addr</a>), <var>addr</var> has 4 <a for="quad addr">slots</a>.</p>
<p class="invariant" id="inv-ep-raw" lean>Given <var>raw</var> (a <a>raw endpoint</a>), <var>raw</var> does not contain any <a>banned raw char</a>.</p>

<h2 id="ep-misc" lean>Endpoint miscellaneous</h2>
<p>A <dfn export id="banned-raw" lean-name="isBannedRaw">banned raw char</dfn> is U+0020 SPACE or U+002F (/).</p>
<p>A <dfn export id="banned-named" lean-name="isBannedNamed">banned named char</dfn> is a <a>banned raw char</a> or U+0025 (%).</p>

<h2 id="err-codes" lean>Error codes</h2>
<table lean-kind="enum" lean-name="ProtoErr">
  <tr><th>Code</th></tr>
  <tr><td><dfn export id="err-bad">bad-input</dfn></td></tr>
</table>

<h2 id="packet-rep">Packet representation</h2>
<p>A <dfn export id="pkt-rec" lean lean-kind="struct" lean-name="PacketRec" lean-deriving="DecidableEq, Repr, Inhabited">packet</dfn> is a struct. It has the following items:</p>
<dl lean>
  <dt><dfn export for=packet id="pkt-tag">tag</dfn></dt>
  <dd>A <a>core text</a>. It is initially the empty string.</dd>
  <dt><dfn export for=packet id="pkt-user">user</dfn></dt>
  <dd>A <a>core text</a>. It is initially the empty string.</dd>
  <dt><dfn export for=packet id="pkt-pass">pass</dfn></dt>
  <dd>A <a>core text</a>. It is initially the empty string.</dd>
  <dt><dfn export for=packet id="pkt-ep">endpoint</dfn></dt>
  <dd>Null or an <a for=/>endpoint</a>. It is initially null.</dd>
  <dt><dfn export for=packet id="pkt-chan">channel</dfn></dt>
  <dd>Either null or a <a>16-bit uint</a>. It is initially null.</dd>
  <dt><dfn export for=packet id="pkt-body">body</dfn></dt>
  <dd>A <a>packet body</a>. It is initially « ».</dd>
  <dt><dfn export for=packet id="pkt-note">note</dfn></dt>
  <dd>Either null or a <a>core text</a>. It is initially null.</dd>
</dl>

<p class="invariant" id="inv-pkt-tag" lean>Given <var>p</var> (a <a for=/>packet</a>), <var>p</var>'s <a for=packet>tag</a> is a <a>core lowercase</a> <a>valid tag string</a>.</p>
<p class="invariant" id="inv-pkt-ep" lean>Given <var>p</var> (a <a for=/>packet</a>), if <var>p</var>'s <a for=packet>endpoint</a> is non-null, then <var>p</var>'s <a for=packet>endpoint</a> satisfies the <a for=/>endpoint</a> invariants.</p>
<p class="invariant" id="inv-pkt-routed-ep" lean>Given <var>p</var> (a <a for=/>packet</a>), if <var>p</var> <a lt="is routed">is routed</a>, then <var>p</var>'s <a for=packet>endpoint</a> is non-null and <var>p</var>'s <a for=packet>endpoint</a> is not a <a>raw endpoint</a>.</p>
<p class="invariant" id="inv-pkt-nonrouted-ep" lean>Given <var>p</var> (a <a for=/>packet</a>), if <var>p</var> <a lt="is not routed">is not routed</a>, then <var>p</var>'s <a for=packet>endpoint</a> is not a <a>named endpoint</a> and <var>p</var>'s <a for=packet>endpoint</a> is not a <a>short addr</a>.</p>
<p class="invariant" id="inv-pkt-auth" lean>Given <var>p</var> (a <a for=/>packet</a>), if <var>p</var> <a>cannot carry auth</a>, then <var>p</var>'s <a for=packet>user</a> is the empty string and <var>p</var>'s <a for=packet>pass</a> is the empty string.</p>
<p class="invariant" id="inv-pkt-routed-body" lean>Given <var>p</var> (a <a for=/>packet</a>), if <var>p</var> <a lt="is routed">is routed</a>, then <var>p</var>'s <a for=packet>body</a> is a list.</p>
<p class="invariant" id="inv-pkt-opaque" lean>Given <var>p</var> (a <a for=/>packet</a>), if <var>p</var> has an <a for=packet>opaque body</a>, then <var>p</var>'s <a for=packet>endpoint</a> is null and <var>p</var>'s <a for=packet>user</a> is the empty string and <var>p</var>'s <a for=packet>pass</a> is the empty string and <var>p</var>'s <a for=packet>channel</a> is null.</p>

<p>A <dfn export id="pkt-body-ty" lean>packet body</dfn> is one of the following:</p>
<ul lean>
  <li>an <dfn export for="packet body" id="pkt-body-opaque">opaque body</dfn> (a <a>core text</a>)</li>
  <li>a list of zero or more <a>core text</a></li>
</ul>

<h2 id="pkt-misc" lean>Packet miscellaneous</h2>
<p>A <dfn export id="routed-tag" lean-name="isRoutedTag">routed tag</dfn> is a <a>core text</a> that is listed in the first column of the following table. The <dfn export id="def-chan">default channel</dfn> (null or a <a>16-bit uint</a>) for a <a>routed tag</a> is listed in the second column on the same row. The <a>default channel</a> for any other <a>core text</a> is null.</p>
<table>
  <tr><th><a>Routed tag</a></th><th><a>Default channel</a></th></tr>
  <tr><td>"<code>local</code>"</td><td>null</td></tr>
  <tr><td>"<code>net</code>"</td><td>80</td></tr>
</table>
<p>A <a for=/>packet</a> <dfn export id="pkt-is-routed" lean-name="PacketRec.isRouted">is routed</dfn> if its <a for=packet>tag</a> is a <a>routed tag</a>.</p>
<p>A <a for=/>packet</a> <dfn export id="pkt-is-not-routed" lean-kind="alias" lean-name="PacketRec.isNotRouted">is not routed</dfn> if it is not <a lt="is routed">routed</a>.</p>
<p>A <a for=/>packet</a> has an <dfn export for=packet id="pkt-has-opaque" lean-name="PacketRec.opaqueBody">opaque body</dfn> if its <a for=packet>body</a> is an <a for="packet body">opaque body</a>.</p>
<p>A <a for=/>packet</a> <dfn export id="pkt-no-auth" lean-name="PacketRec.cannotCarryAuth">cannot carry auth</dfn> if its <a for=packet>endpoint</a> is null or a <a>blank endpoint</a>, or its <a for=packet>tag</a> is "<code>local</code>".</p>

<div algorithm>
<p>To <dfn export id="pkt-trim" lean-name="PacketRec.trimBody" lean-effect="mut-self">trim a packet's body</dfn>, given a <a for=/>packet</a> <var>pkt</var>:</p>
<ol>
  <li>Assert: <var>pkt</var> does not have an <a for=packet>opaque body</a>.</li>
  <li>Let <var>body</var> be <var>pkt</var>'s <a for=packet>body</a>.</li>
  <li>If <var>body</var> is empty, then return.</li>
  <li>Remove <var>body</var>'s last item.</li>
</ol>
</div>

<h2 id="pkt-grammar" lean-kind="grammar">Packet writing</h2>
<p>A <dfn export id="valid-tag-str" lean-name="ValidTagString">valid tag string</dfn> must be one <a>core alpha</a>, followed by zero or more of <a>core alnum</a> and U+002D (-).</p>

<h2 id="pkt-parser" lean>Packet parser</h2>
<div algorithm lean-kind="state-machine" lean-name="parsePacket" lean-state-type="PktState">
<p>The <dfn export id="parse-pkt">packet parser</dfn> takes a string <var>input</var>, with an optional null or <a for=/>packet</a> <var>base</var> with default null, an optional <a for=/>packet</a> <var>pkt</var>, and an optional <var>state override</var>:</p>
<ol>
  <li>Assert: <var>state override</var> is not given, or <var>state override</var> is <a>start state</a>, <a>body state</a>, or <a>note state</a>.</li>
  <li>Assert: if <var>state override</var> is not given, then <var>pkt</var> is not given.</li>
  <li>If <var>pkt</var> is not given, then set <var>pkt</var> to a new <a for=/>packet</a>.</li>
  <li>Let <var>state</var> be <var>state override</var> if given, or <a>start state</a> otherwise.</li>
  <li>Let <var>buffer</var> be the empty string.</li>
  <li>Let <var>pointer</var> be a pointer for <var>input</var>.</li>
  <li>Keep running the following state machine by switching on <var>state</var>.
    <dl class="switch">
      <dt><dfn id="st-start">start state</dfn></dt>
      <dd>
        <ol>
          <li>If <var>c</var> is U+002F (/) and <var>base</var> is non-null and <var>base</var>'s <a for=packet>tag</a> is "<code>local</code>", then:
            <ol>
              <li>Set <var>pkt</var>'s <a for=packet>tag</a> to "<code>local</code>".</li>
              <li>Set <var>pkt</var>'s <a for=packet>body</a> to <var>base</var>'s <a for=packet>body</a>.</li>
              <li>Run <a>trim a packet's body</a> with <var>pkt</var>.</li>
              <li>Set <var>state</var> to <a>body state</a>.</li>
            </ol>
          </li>
          <li>Otherwise, <a>bad-input</a> error, and set <var>state</var> to <a>note state</a>.</li>
        </ol>
      </dd>
      <dt><dfn id="st-body">body state</dfn></dt>
      <dd>
        <ol>
          <li>Assert: <var>pkt</var> does not have an <a for=packet>opaque body</a>.</li>
          <li>If <var>c</var> is the EOF code point, then return.</li>
          <li>Append the empty string to <var>pkt</var>'s <a for=packet>body</a>.</li>
          <li>Set <var>state</var> to <a>note state</a>.</li>
        </ol>
      </dd>
      <dt><dfn id="st-note">note state</dfn></dt>
      <dd>
        <ol>
          <li>Return.</li>
        </ol>
      </dd>
    </dl>
    <p class="note">Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: start state = 3, body state = 2, note state = 1.</p>
  </li>
  <li>Return <var>pkt</var>.</li>
</ol>
</div>

<h2 id="pkt-api">Packet API</h2>
<ul>
  <li><dfn export for=PacketObj id="slot-pkt" lean-kind="const" lean-manual="u0">packet</dfn>: a <a for=/>packet</a>.</li>
</ul>
<div algorithm="body setter" lean lean-name="setBody">
<p>The <code>body</code> setter steps are:</p>
<ol>
  <li>If <a>this</a>'s <a for=PacketObj>packet</a> has an <a for=packet>opaque body</a>, then return.</li>
  <li>Set <a>this</a>'s <a for=PacketObj>packet</a>'s <a for=packet>body</a> to « ».</li>
  <li>Run the <a>packet parser</a> on the given value with <a>this</a>'s <a for=PacketObj>packet</a> as <var>pkt</var> and <a>body state</a> as <var>state override</var>.</li>
</ol>
</div>

<div algorithm="note setter" lean lean-name="setNote">
<p>The <code>note</code> setter steps are:</p>
<ol>
  <li>Set <a>this</a>'s <a for=PacketObj>packet</a>'s <a for=packet>note</a> to the empty string.</li>
  <li>Run the <a>packet parser</a> on the given value with <a>this</a>'s <a for=PacketObj>packet</a> as <var>pkt</var> and <a>note state</a> as <var>state override</var>.</li>
</ol>
</div>
""",
                shortname="proto",
                extra_meta="Lean-Namespace: Proto\n",
            )
            app_lean, app_manifest, _ = compile_spec_text(app_bs_source, import_manifests=[core_man_path])

            # 1. Verify sum-type invariant (`Endpoint.Invariant`), topological ordering, and full struct invariant (`PacketRec.Invariant`)
            self.assertIn("def Endpoint.Invariant : Endpoint → Prop", app_lean)
            self.assertIn("| .named payload => ∀ char ∈ payload.val.toList, isBannedNamed char = false", app_lean)
            self.assertIn("| .shortAddr _ => True", app_lean)
            self.assertIn("| .quadAddr payload => (payload).length = 4", app_lean)
            self.assertIn("| .raw payload => ∀ char ∈ payload.val.toList, isBannedRaw char = false", app_lean)
            self.assertIn("| .blank => True", app_lean)

            self.assertIn("def PacketRec.Invariant (record : PacketRec) : Prop :=", app_lean)
            self.assertIn("ValidTagString record.tag.val ∧ CoreLib.toLower record.tag.val = record.tag.val", app_lean)
            self.assertIn("Option.elim record.endpoint True Endpoint.Invariant", app_lean)
            self.assertIn("PacketRec.isRouted record = true → (record.endpoint ≠ none) ∧ ((match record.endpoint with | some (.raw _) => False | _ => True))", app_lean)
            self.assertIn("PacketRec.isNotRouted record = true → ((match record.endpoint with | some (.named _) => False | _ => True)) ∧ ((match record.endpoint with | some (.shortAddr _) => False | _ => True))", app_lean)
            self.assertIn('PacketRec.cannotCarryAuth record = true → (record.user.val = "") ∧ (record.pass.val = "")', app_lean)
            self.assertIn("PacketRec.isRouted record = true → PacketBody.isList record.body = true", app_lean)
            self.assertIn('PacketRec.opaqueBody record = true → (record.endpoint = none) ∧ (record.user.val = "") ∧ (record.pass.val = "") ∧ (record.channel = none)', app_lean)

            # Topological order: ValidTagString, Endpoint.Invariant, and helper predicates all precede PacketRec.Invariant, which precedes parsePacketWith
            self.assertLess(app_lean.index("def Endpoint.Invariant"), app_lean.index("def PacketRec.Invariant"))
            self.assertLess(app_lean.index("def ValidTagString"), app_lean.index("def PacketRec.Invariant"))
            self.assertLess(app_lean.index("def PacketRec.cannotCarryAuth"), app_lean.index("def PacketRec.Invariant"))
            self.assertLess(app_lean.index("def PacketRec.Invariant"), app_lean.index("def parsePacketWith_inv"))

            # 2. Mid-parse `parsePacketWith_inv` omits `PacketRec.Invariant env.pkt`, keeps `Option.elim base True PacketRec.Invariant`,
            #    `initPre` keeps `Option.elim pkt True PacketRec.Invariant`, and `PostInv` is `(fun _ => True)`.
            invariant_lean_name = [lean_line for lean_line in app_lean.splitlines() if "Option.elim base True PacketRec.Invariant" in lean_line and "parsePacketWith_stateAssert" in lean_line]
            self.assertTrue(invariant_lean_name, app_lean)
            self.assertNotIn("PacketRec.Invariant env.pkt", invariant_lean_name[0])
            self.assertIn("Option.elim pkt True PacketRec.Invariant", app_lean)
            self.assertIn("(fun _ => True)", app_lean)

            # 3. Setters keep `u0Valid : PacketRec.Invariant u0` (not `_u0Valid`)!
            self.assertIn("def setBodyWith (invariants : parsePacketWith_Invariants) (u0 : PacketRec) (newValue : String) (u0Valid : PacketRec.Invariant u0 := by b2l_assert)", app_lean)
            self.assertIn("def setNoteWith (invariants : parsePacketWith_Invariants) (u0 : PacketRec) (newValue : String) (u0Valid : PacketRec.Invariant u0 := by b2l_assert)", app_lean)

            # 4. Typecheck end-to-end with `-DwarningAsError=true` (including proving `¬ PacketRec.Invariant ({} : PacketRec)`!)
            prelude_manual = """
namespace CoreLib
def toLower {S C : Type} [Bikeshed2Lean.StringLike S C] [Bikeshed2Lean.CharLike C] (s : S) : S := s
end CoreLib
"""
            core_extras = """
namespace CoreLib
structure CoreChar where
  val : Char
  valid : isCoreChar val = true := by decide
  deriving DecidableEq, Repr

instance : Inhabited CoreChar := ⟨⟨'\\x00', by decide⟩⟩

instance : Bikeshed2Lean.CharLike CoreChar where
  toNat c := c.val.toNat
  ofNat n := if h : isCoreChar (Char.ofNat n) = true then ⟨Char.ofNat n, h⟩ else default
  ofChar c := if h : isCoreChar c = true then ⟨c, h⟩ else default

def CoreText.empty : CoreText := ⟨"", by decide⟩
instance : Inhabited CoreText := ⟨CoreText.empty⟩
end CoreLib

namespace Proto
structure NamedEp where
  val : CoreLib.CoreText
  nonEmpty : val.val ≠ ""
  deriving DecidableEq, Repr

structure RawEp where
  val : CoreLib.CoreText
  nonEmpty : val.val ≠ ""
  deriving DecidableEq, Repr

inductive Endpoint where
  | named (value : NamedEp)
  | shortAddr (value : UInt32)
  | quadAddr (slots : List UInt16)
  | raw (value : RawEp)
  | blank
  deriving DecidableEq, Repr, Inhabited
end Proto
"""
            combined = (
                "module\n\n"
                "public import Bikeshed2Lean\n\n"
                "@[expose] public section\n"
                + prelude_manual
                + "\nend\n\n"
                + _strip_module_header(core_lean)
                + "\n@[expose] public section\n"
                + core_extras
                + "\nend\n\n"
                + _strip_module_header(app_lean)
            )
            checks = r"""
namespace Proto
-- Verify default empty struct does NOT satisfy `PacketRec.Invariant`, yet `parsePacketWith` still typechecks!
example : ¬ PacketRec.Invariant ({} : PacketRec) := by
  intro h
  rcases h.1 with ⟨s1, s2, ⟨ch, rfl, _⟩, _, heq⟩
  have hlen := congrArg String.length heq
  simp [CoreLib.CoreText.empty, String.length_append, String.length_singleton] at hlen
  omega

example : Endpoint.Invariant (.quadAddr [1, 2, 3, 4]) := rfl
example : ¬ Endpoint.Invariant (.quadAddr [1, 2]) := by
  intro h
  simp [Endpoint.Invariant] at h
example : Endpoint.Invariant .blank := trivial
end Proto
"""
            typecheck_lean(combined, checks=checks)

    def test_fail_closed_unrecognized_sum_and_struct_invariants(self) -> None:
        bad_sum_inv = make_spec(
            """
<h2 id="s1" lean>Bad Sum Invariant</h2>
<p>A <dfn export id="t-val" lean-kind="sum">token val</dfn> is either a <dfn export for="token val" id="t-text">text val</dfn> (a string) or a <dfn export for="token val" id="t-none">empty val</dfn>.</p>
<p class="invariant">A <a>text val</a> dances merrily in the rain.</p>
"""
        )
        with self.assertRaises(CompileError):
            compile_spec_text(bad_sum_inv)

        bad_struct_inv = make_spec(
            """
<h2 id="s1" lean>Bad Struct Invariant</h2>
<p>A <dfn export id="box-s" lean-kind="struct" lean-name="BoxRec">box</dfn> is a struct.</p>
<p>A <a for=/>box</a>'s <dfn export for=box id="box-lbl">label</dfn> is a string. It is initially the empty string.</p>
<p class="invariant">If a <a for=/>box</a>'s <a for=box>label</a> is non-empty without a comma then it sparkles.</p>
"""
        )
        with self.assertRaises(CompileError):
            compile_spec_text(bad_struct_inv)


class TestPass23TheoremChallengeAndComparator(unittest.TestCase):
    """Tests for spec-agnostic `Theorem:` compilation, `lean-signature`, `--challenge-out`, `--comparator-out`, and `lake comparator`."""

    def test_prose_theorem_compilation_cli_check_html_and_lake_comparator(self) -> None:
        bs_source = make_spec(
            """
<section lean>
<h2>Core Types and Sets</h2>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="t-cp" lean-kind="type" lean-manual="Char">rune</dfn> is a character.</p>
<p>A <dfn export id="t-byte" lean-kind="type" lean-manual="UInt8">byte</dfn> is an 8-bit integer.</p>
<p>A <dfn export id="t-bseq" lean-kind="type" lean-manual="List UInt8">byte sequence</dfn> is a list of bytes.</p>
<p>A <dfn export id="t-list" lean-kind="type" lean-manual="List">list</dfn> holds ordered items.</p>
<p>A <dfn export id="t-err" lean-kind="type" lean-manual="String">parse error</dfn> is a diagnostic string.</p>

<p>A <dfn export id="s-tiny-cp" lean-params="{C : Type} [CharLike C] (c : C)">tiny rune</dfn> is a <a>rune</a> in the range U+0061 (a) to U+007A (z), inclusive.</p>
<p>A <dfn export id="s-wide-cp" lean-params="{C : Type} [CharLike C] (c : C)">wide rune</dfn> is a <a>rune</a> in the range U+0020 to U+007E, inclusive.</p>
<p>A <dfn export id="s-tiny-byte">tiny byte</dfn> is a <a>byte</a> in the range 0x61 to 0x7A, inclusive.</p>

<p>A <dfn export id="p-tiny-str" lean-name="isTinyString" lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S)" lean-refined-type="TinyText">tiny string</dfn> is a <a>string</a> whose <a>runes</a> are all <a>tiny runes</a>.</p>
<p>A <dfn export id="p-wide-str" lean-name="isWideString" lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S)" lean-refined-type="WideText">wide string</dfn> is a <a>string</a> whose <a>runes</a> are all <a>wide runes</a>.</p>

<p class=theorem id="thm-sub" lean-name="tinyString_is_wideString">For any <var>input</var> (a <a>tiny string</a>), <var>input</var> is a <a>wide string</a>.</p>

<div algorithm lean-name="copyText" lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S)" lean-ret="S">
<p>To <dfn export id="op-copy">copy text</dfn> a <a>string</a> <var>s</var>:</p>
<ol><li><p>Return <var>s</var>.</p></li></ol>
</div>

<div algorithm lean-name="keepText" lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S)" lean-ret="S">
<p>To <dfn export id="op-keep">keep text</dfn> a <a>string</a> <var>s</var>:</p>
<ol><li><p>Return <var>s</var>.</p></li></ol>
</div>

<p class=theorem id="thm-preserve-copy" lean-name="copyText_preserves_tinyString">For any <var>input</var> (a <a>tiny string</a>), the result of running <a>copy text</a> on <var>input</var> is a <a>tiny string</a>.</p>
<p class=theorem id="thm-preserve-keep" lean-name="keepText_preserves_tinyString">For any <var>input</var> (a <a>tiny string</a>), the result of running <a>keep text</a> on <var>input</var> is a <a>tiny string</a>.</p>

<div algorithm lean-name="wrapSingleton" lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S) (d : C)" lean-ret="List S">
<p>To <dfn export id="op-wrap">wrap singleton</dfn> a <a>string</a> <var>s</var> on a delimiter <a>rune</a> <var>d</var>:</p>
<ol>
  <li><p>Let <var>out</var> be an empty <a>list</a>.</p></li>
  <li><p><a for=list>Append</a> <var>s</var> to <var>out</var>.</p></li>
  <li><p>Return <var>out</var>.</p></li>
</ol>
</div>

<p class=theorem id="thm-list" lean-name="wrapSingleton_preserves_tinyString" lean-signature="(input : String) (d : Char) (inputValid : isTinyString input = true) : ∀ t ∈ wrapSingleton input d, isTinyString t = true">Applying <a>wrap singleton</a> to a <a>tiny string</a> on any delimiter <a>rune</a> returns a <a>list</a> of <a>tiny strings</a>.</p>

<p>To <dfn export id="op-pack-tiny" lean-kind="algorithm" lean-manual="ThmDemo.packTiny" lean-params="(input : TinyText)" lean-ret="List UInt8">pack tiny</dfn> a <a>tiny string</a>.</p>
<p>To <dfn export id="op-unpack-tiny" lean-kind="algorithm" lean-manual="ThmDemo.unpackTiny" lean-params="(input : List UInt8) (h_assert_1 : input.all isTinyByte = true)" lean-ret="TinyText">unpack tiny</dfn> a <a>byte sequence</a>.</p>

<p class=theorem id="thm-pack-tiny" lean-name="packTiny_returns_tinyBytes">For any <var>input</var> (a <a>tiny string</a>), all bytes in the result of running <a>pack tiny</a> on <var>input</var> are <a>tiny bytes</a>.</p>
<p class=theorem id="thm-unpack-inverts-pack" lean-name="unpackTiny_inverts_packTiny">For any <var>input</var> (a <a>tiny string</a>), the result of running <a>unpack tiny</a> on the result of running <a>pack tiny</a> on <var>input</var> = <var>input</var>.</p>
<p class=theorem id="thm-pack-inverts-unpack" lean-name="packTiny_inverts_unpackTiny" lean-signature="(input : List UInt8) (h_assert_1 : input.all isTinyByte = true) : ThmDemo.packTiny (ThmDemo.unpackTiny input h_assert_1) = input"><a>pack tiny</a> is a left inverse of <a>unpack tiny</a> on <a>byte sequences</a> whose <a>bytes</a> are all <a>tiny bytes</a>.</p>

<p>To <dfn export id="op-checked" lean-kind="algorithm" lean-manual="ThmDemo.checkedEmit" lean-params="(flag : Bool) (input : String) (_h_assert_1 : flag = true)" lean-ret="TinyText">checked emit</dfn> a <a>string</a>.</p>

<p class=theorem id="thm-precond" lean-name="checkedEmit_isTiny">Whenever the preconditions of <a>checked emit</a> hold, let <var>result</var> be the result of running <a>checked emit</a>; <var>result</var> is a <a>tiny string</a>.</p>

<p>A <dfn export id="g-tok" lean-kind="grammar" lean-name="ValidTokString">valid token string</dfn> must be "<code>a</code>".</p>
<p>A <dfn export id="g-raw" lean-kind="grammar" lean-name="ValidRawString">valid raw string</dfn> must be "<code>b</code>".</p>
<p>To <dfn export id="op-parse-tok" lean-kind="algorithm" lean-effect="parse" lean-manual="ThmDemo.parseTok" lean-params="(input : String) (isRaw : Bool := false)" lean-ret="String">token parser</dfn> a <a>string</a>.</p>
<p>To <dfn export id="op-parse-tiny" lean-kind="algorithm" lean-effect="parse" lean-manual="ThmDemo.parseTinyTok" lean-params="(input : TinyText)" lean-ret="String">tiny parser</dfn> a <a>tiny string</a>.</p>

<p class=theorem id="thm-eq1" lean-name="parseTok_zero_errors_iff_validTokString" lean-signature="(input : String) : (∃ parsed, ThmDemo.parseTok input false = ⟨some parsed, []⟩) ↔ ValidTokString input">For any <a>string</a>, running the <a>token parser</a> with <i>isRaw</i> set to false succeeds with no <a>parse errors</a> if and only if the input is a <a>valid token string</a>.</p>
<p class=theorem id="thm-uniq1" lean-name="tok_unique" lean-signature="(a b : Nat) (h : a = b) : b = a">Token derivation is unique.</p>
<p class=theorem id="thm-eq2" lean-name="rawParser_zero_errors_iff_validRawString" lean-signature="(input : String) : (∃ parsed, ThmDemo.parseTok input true = ⟨some parsed, []⟩) ↔ input = &quot;&quot; ∨ ValidRawString input">For any <a>string</a>, running the <a>token parser</a> with <i>isRaw</i> set to true succeeds with no <a>parse errors</a> if and only if the input is the empty string or a <a>valid raw string</a>.</p>

<p class=theorem id="thm-equiv-ref" lean-name="parseTinyTok_zero_errors_iff_validTokString" lean-signature="(input : TinyText) : (∃ parsed, ThmDemo.parseTinyTok input = ⟨some parsed, []⟩) ↔ ValidTokString input.val">For any <a>tiny string</a>, the <a>tiny parser</a> succeeds with no <a>parse errors</a> if and only if the input is a <a>valid token string</a>.</p>

<p class=theorem id="thm-sig-1" lean-name="zero_arg_prop" lean-signature="packTiny ⟨&quot;&quot;, by decide⟩ = []">Empty pack is empty.</p>
<div class=theorem id="thm-sig-2" lean-name="explicit_colon_prop" lean-signature=": True">
  <p>Trivial truth.</p>
  <p class="note">Ignored note inside signature theorem.</p>
</div>

<p class=theorem>Unannotated theorem inside opted-in section stays prose-only.</p>
</section>
""",
            shortname="thm-demo",
            extra_meta="Lean-Namespace: ThmDemo\n",
        )

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bs_path = root / "thm-demo.bs"
            bs_path.write_text(bs_source, encoding="utf-8")
            lean_dir = root / "lean"
            gen_path = lean_dir / "ThmDemo" / "Generated.lean"
            manifest_path = lean_dir / "thm-demo.lean-manifest.json"
            challenge_path = lean_dir / "ThmDemo" / "Challenge.lean"
            comparator_path = lean_dir / "comparator.json"

            exit_code = b2l_cli.main(
                [
                    "--input",
                    str(bs_path),
                    "--output",
                    str(gen_path),
                    "--manifest-out",
                    str(manifest_path),
                    "--challenge-out",
                    str(challenge_path),
                    "--comparator-out",
                    str(comparator_path),
                ]
            )
            self.assertEqual(exit_code, 0)

            challenge_text = challenge_path.read_text(encoding="utf-8")
            cmp_data = json.loads(comparator_path.read_text(encoding="utf-8"))
            manifest_data = json.loads(manifest_path.read_text(encoding="utf-8"))

            self.assertIn("module\n", challenge_text)
            self.assertIn("public import ThmDemo.Spec\n", challenge_text)
            self.assertIn("set_option warn.sorry false\n", challenge_text)
            self.assertIn("namespace ThmDemo\n", challenge_text)
            self.assertIn("public section\n", challenge_text)
            self.assertNotIn("axiom ", challenge_text)

            expected_theorems = [
                "ThmDemo.tinyString_is_wideString",
                "ThmDemo.copyText_preserves_tinyString",
                "ThmDemo.keepText_preserves_tinyString",
                "ThmDemo.wrapSingleton_preserves_tinyString",
                "ThmDemo.packTiny_returns_tinyBytes",
                "ThmDemo.unpackTiny_inverts_packTiny",
                "ThmDemo.packTiny_inverts_unpackTiny",
                "ThmDemo.checkedEmit_isTiny",
                "ThmDemo.parseTok_zero_errors_iff_validTokString",
                "ThmDemo.tok_unique",
                "ThmDemo.rawParser_zero_errors_iff_validRawString",
                "ThmDemo.parseTinyTok_zero_errors_iff_validTokString",
                "ThmDemo.zero_arg_prop",
                "ThmDemo.explicit_colon_prop",
            ]
            self.assertEqual(
                cmp_data,
                {
                    "challenge_module": "ThmDemo.Challenge",
                    "solution_module": "ThmDemo.Solution",
                    "theorem_names": expected_theorems,
                    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                },
            )
            # Challenge.lean emits per-theorem docstrings with normalized prose and anchor IDs.
            self.assertRegex(
                challenge_text,
                r"/-- For any input \(a tiny string\), input is a wide string\.\nCompiled from `thm-demo\.bs`:L\d+ \(`#thm-sub`\)\. -/\npublic theorem tinyString_is_wideString",
            )
            self.assertRegex(
                challenge_text,
                r"/-- Token derivation is unique\.\nCompiled from `thm-demo\.bs`:L\d+ \(`#thm-uniq1`\)\. -/\npublic theorem tok_unique",
            )
            self.assertRegex(
                challenge_text,
                r"/-- Empty pack is empty\.\nCompiled from `thm-demo\.bs`:L\d+ \(`#thm-sig-1`\)\. -/\npublic theorem zero_arg_prop",
            )

            # Dependent proof witness from earlier sentence is threaded automatically,
            # and same-spec `lean-manual` symbols inside `namespace ThmDemo` emit unqualified names.
            self.assertIn(
                "public theorem unpackTiny_inverts_packTiny (input : TinyText) : unpackTiny (packTiny input) (packTiny_returns_tinyBytes input) = input := by",
                challenge_text,
            )
            self.assertIn(
                "public theorem checkedEmit_isTiny (flag : Bool) (input : String) (h_assert_1 : flag = true) : let result := (checkedEmit flag input h_assert_1); isTinyString result.val = true := by",
                challenge_text,
            )
            self.assertIn(
                "public theorem parseTinyTok_zero_errors_iff_validTokString (input : TinyText) : (∃ parsed, ThmDemo.parseTinyTok input = ⟨some parsed, []⟩) ↔ ValidTokString input.val := by",
                challenge_text,
            )
            self.assertIn(
                'public theorem rawParser_zero_errors_iff_validRawString (input : String) : (∃ parsed, ThmDemo.parseTok input true = ⟨some parsed, []⟩) ↔ input = "" ∨ ValidRawString input := by',
                challenge_text,
            )
            # Theorems must NOT pollute `manifest["symbols"]`.
            for theorem_id in ("thm-sub", "thm-preserve-copy", "thm-list", "thm-pack-tiny", "thm-precond", "thm-sig-2"):
                self.assertNotIn(theorem_id, manifest_data["symbols"])

            # `--check` passes when synchronized, and fails when Challenge.lean or comparator.json drifts.
            check_args = [
                "--input",
                str(bs_path),
                "--output",
                str(gen_path),
                "--manifest-out",
                str(manifest_path),
                "--challenge-out",
                str(challenge_path),
                "--comparator-out",
                str(comparator_path),
                "--check",
            ]
            self.assertEqual(b2l_cli.main(check_args), 0)

            challenge_path.write_text(challenge_text + "\n-- drift\n", encoding="utf-8")
            self.assertEqual(b2l_cli.main(check_args), 1)
            challenge_path.write_text(challenge_text, encoding="utf-8")

            comparator_path.write_text("{}\n", encoding="utf-8")
            self.assertEqual(b2l_cli.main(check_args), 1)
            comparator_path.write_text(json.dumps(cmp_data, indent=2) + "\n", encoding="utf-8")
            self.assertEqual(b2l_cli.main(check_args), 0)

            # Verify published HTML has ZERO `data-lean-*` / `bs-lean*` / `lean-*` on `.theorem` and descendants.
            html_compiler = SpecCompiler(content=bs_source, source_name="thm-demo.bs")
            try:
                html_out = html_compiler.loaded.spec.serialize() or ""
            finally:
                html_compiler.close()
            leaks: list[str] = []

            class _HtmlCheck(HTMLParser):
                def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
                    attr_dict = dict(attrs)
                    lean_ks = [
                        k
                        for k in attr_dict
                        if k in ("data-lean", "bs-lean", "lean")
                        or k.startswith(("data-lean-", "bs-lean-", "lean-"))
                    ]
                    if lean_ks and tag != "dfn":
                        leaks.append(f"<{tag} id={attr_dict.get('id')!r}>: {lean_ks}")

            _HtmlCheck().feed(html_out)
            self.assertEqual(leaks, [])
            self.assertNotIn("lean-signature", html_out)
            self.assertNotIn("checkedEmit_isTiny", html_out)

            # End-to-end `lake comparator --inadvisably-no-sandbox` verification (+ tamper rejection!).
            (lean_dir / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (lean_dir / "lakefile.toml").write_text(
                'name = "thm_demo"\n'
                'defaultTargets = ["ThmDemo"]\n'
                "leanOptions = { warningAsError = true }\n\n"
                "[[require]]\n"
                'name = "Bikeshed2Lean"\n'
                f'path = "{(B2L_DIR / "lean").resolve()}"\n\n'
                "[[lean_lib]]\n"
                'name = "ThmDemo"\n',
                encoding="utf-8",
            )
            (lean_dir / "ThmDemo" / "Prelude.lean").write_text(
                "module\n\n"
                "public import Bikeshed2Lean\n\n"
                "@[expose] public section\n\n"
                "namespace ThmDemo\n\n"
                "def parseTok (input : String) (isRaw : Bool := false) : Bikeshed2Lean.ParseOutcome String String :=\n"
                '  if isRaw then if input == "" || input == "b" then ⟨some input, []⟩ else ⟨none, ["err"]⟩\n'
                '  else if input == "a" then ⟨some input, []⟩ else ⟨none, ["err"]⟩\n\n'
                "end ThmDemo\n\n"
                "end\n",
                encoding="utf-8",
            )
            # Recompile Generated.lean so it auto-imports `ThmDemo.Prelude`.
            self.assertEqual(
                b2l_cli.main(
                    [
                        "--input",
                        str(bs_path),
                        "--output",
                        str(gen_path),
                        "--manifest-out",
                        str(manifest_path),
                        "--challenge-out",
                        str(challenge_path),
                        "--comparator-out",
                        str(comparator_path),
                    ]
                ),
                0,
            )
            (lean_dir / "ThmDemo" / "Spec.lean").write_text(
                "module\n\n"
                "public import ThmDemo.Prelude\n"
                "public import ThmDemo.Generated\n\n"
                "@[expose] public section\n\n"
                "namespace ThmDemo\n\n"
                "def packTiny (input : TinyText) : List UInt8 :=\n"
                "  input.val.toList.map (fun c => UInt8.ofNat c.toNat)\n\n"
                "def unpackTiny (input : List UInt8) (h : input.all isTinyByte = true) : TinyText :=\n"
                "  ⟨String.ofList (input.map (fun b => Char.ofNat b.toNat)), by\n"
                "    simp only [isTinyString, isTinyRune, isTinyByte, Bikeshed2Lean.StringLike.toChars_string,\n"
                "      String.toList_ofList, List.all_eq_true, List.mem_map, Bikeshed2Lean.CharLike.toNat_char,\n"
                "      Bikeshed2Lean.uint8_le_iff_toNat, Bool.and_eq_true, decide_eq_true_eq] at h ⊢\n"
                "    rintro _ ⟨b, hb, rfl⟩\n"
                "    rw [Bikeshed2Lean.char_ofNat_uint8_toNat]\n"
                "    exact h b hb⟩\n\n"
                "def checkedEmit (_flag : Bool) (_input : String) (_h : _flag = true) : TinyText :=\n"
                '  ⟨"a", by decide⟩\n\n'
                "def parseTinyTok (input : TinyText) : Bikeshed2Lean.ParseOutcome String String :=\n"
                "  parseTok input.val false\n\n"
                "end ThmDemo\n\n"
                "end\n",
                encoding="utf-8",
            )
            # Wait: `packTiny` / `unpackTiny` / `checkedEmit` / `parseTinyTok` are referenced in Challenge.lean,
            # which imports `ThmDemo.Spec`! Note `Generated.lean` does not reference them directly (they are manual).
            solution_code = """module

public import ThmDemo.Spec

namespace ThmDemo

public section

theorem tinyString_is_wideString (s : String) (h : isTinyString s = true) :
    isWideString s = true := by
  simp only [isTinyString, isWideString, isTinyRune, isWideRune,
    Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.CharLike.toNat_char,
    List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  intro c hc
  have := h c hc
  omega

theorem copyText_preserves_tinyString (s : String) (h : isTinyString s = true) :
    isTinyString (copyText s) = true := by
  simpa [copyText] using h

theorem keepText_preserves_tinyString (s : String) (h : isTinyString s = true) :
    isTinyString (keepText s) = true := by
  simpa [keepText] using h

theorem wrapSingleton_preserves_tinyString (s : String) (d : Char) (h : isTinyString s = true) :
    ∀ t ∈ wrapSingleton s d, isTinyString t = true := by
  intro t ht
  simp only [wrapSingleton, Id.run, pure, Pure.pure, List.mem_append, List.not_mem_nil, false_or, List.mem_singleton] at ht
  subst ht
  exact h

theorem packTiny_returns_tinyBytes (s : TinyText) :
    (packTiny s).all isTinyByte = true := by
  have h := s.valid
  simp only [packTiny, isTinyString, isTinyRune, isTinyByte,
    Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.CharLike.toNat_char,
    List.all_eq_true, List.mem_map, Bikeshed2Lean.uint8_le_iff_toNat,
    Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rintro _ ⟨c, hc, rfl⟩
  have ⟨h1, h2⟩ := h c hc
  simp [UInt8.toNat_ofNat]
  omega

theorem unpackTiny_inverts_packTiny (s : TinyText) :
    unpackTiny (packTiny s) (packTiny_returns_tinyBytes s) = s := by
  apply TinyText.ext
  have h := s.valid
  simp only [isTinyString, isTinyRune, Bikeshed2Lean.StringLike.toChars_string,
    Bikeshed2Lean.CharLike.toNat_char, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  simp only [unpackTiny, packTiny, List.map_map]
  have hmap : ∀ cs : List Char, (∀ x ∈ cs, 97 ≤ x.toNat ∧ x.toNat ≤ 122) →
      List.map ((fun b : UInt8 => Char.ofNat b.toNat) ∘ (fun c : Char => UInt8.ofNat c.toNat)) cs = cs := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
      intro hc
      have ⟨h1, h2⟩ := hc c (by simp)
      have htail : ∀ x ∈ rest, 97 ≤ x.toNat ∧ x.toNat ≤ 122 := fun x hx => hc x (by simp [hx])
      simp only [List.map_cons, Function.comp_apply]
      have hu : (UInt8.ofNat c.toNat).toNat = c.toNat := by
        change c.toNat % 256 = c.toNat
        omega
      rw [hu, Char.ofNat_toNat, ih htail]
  rw [hmap s.val.toList h, String.ofList_toList]

theorem packTiny_inverts_unpackTiny (bs : List UInt8) (h : bs.all isTinyByte = true) :
    packTiny (unpackTiny bs h) = bs := by
  simp only [packTiny, unpackTiny, String.toList_ofList, List.map_map]
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [Function.comp_apply, Bikeshed2Lean.char_ofNat_uint8_toNat, ih h.2]

theorem checkedEmit_isTiny (flag : Bool) (input : String) (h : flag = true) :
    let result := checkedEmit flag input h; isTinyString result.val = true := by
  simp [checkedEmit]
  decide

theorem parseTok_zero_errors_iff_validTokString (s : String) :
    (∃ v, parseTok s false = ⟨some v, []⟩) ↔ ValidTokString s := by
  simp only [parseTok, ValidTokString, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  constructor
  · rintro ⟨v, hv⟩
    split at hv <;> simp_all
  · rintro rfl
    exact ⟨"a", by simp⟩

theorem tok_unique (a b : Nat) (h : a = b) : b = a := h.symm

theorem rawParser_zero_errors_iff_validRawString (s : String) :
    (∃ v, parseTok s true = ⟨some v, []⟩) ↔ s = "" ∨ ValidRawString s := by
  simp only [parseTok, ValidRawString, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨v, hv⟩
    split at hv <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨"", by simp⟩
    · exact ⟨"b", by simp⟩

theorem parseTinyTok_zero_errors_iff_validTokString (s : TinyText) :
    (∃ v, parseTinyTok s = ⟨some v, []⟩) ↔ ValidTokString s.val := by
  simpa [parseTinyTok] using parseTok_zero_errors_iff_validTokString s.val

theorem zero_arg_prop : packTiny ⟨"", by decide⟩ = [] := rfl

theorem explicit_colon_prop : True := trivial

end

end ThmDemo
"""
            (lean_dir / "ThmDemo" / "Solution.lean").write_text(solution_code, encoding="utf-8")
            (lean_dir / "ThmDemo.lean").write_text(
                "module\n\npublic import ThmDemo.Prelude\npublic import ThmDemo.Generated\npublic import ThmDemo.Spec\npublic import ThmDemo.Solution\n",
                encoding="utf-8",
            )

            build_process = subprocess.run([str(LAKE_BIN), "build"], cwd=lean_dir, capture_output=True, text=True)
            self.assertEqual(build_process.returncode, 0, f"lake build failed:\n{build_process.stdout}\n{build_process.stderr}")

            comparator_process = subprocess.run(
                [str(LAKE_BIN), "comparator", "--inadvisably-no-sandbox"],
                cwd=lean_dir,
                capture_output=True,
                text=True,
            )
            self.assertEqual(
                comparator_process.returncode,
                0,
                f"lake comparator failed:\n{comparator_process.stdout}\n{comparator_process.stderr}",
            )

            # Adversarial tamper check: replacing one proof in Solution.lean with `sorry` must be rejected (exit 1).
            tampered = solution_code.replace("theorem tok_unique (a b : Nat) (h : a = b) : b = a := h.symm", "theorem tok_unique (a b : Nat) (h : a = b) : b = a := by sorry")
            (lean_dir / "ThmDemo" / "Solution.lean").write_text(tampered, encoding="utf-8")
            tamper_process = subprocess.run(
                [str(LAKE_BIN), "comparator", "--inadvisably-no-sandbox"],
                cwd=lean_dir,
                capture_output=True,
                text=True,
            )
            self.assertEqual(
                tamper_process.returncode,
                1,
                f"Expected lake comparator to reject sorry-tampered solution:\n{tamper_process.stdout}\n{tamper_process.stderr}",
            )

    def test_theorem_fail_closed_negative_cases(self) -> None:
        base_defs = """
<section lean>
<h2>Defs</h2>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="t-err" lean-kind="type" lean-manual="String">parse error</dfn> is an error.</p>
<p>A <dfn export id="s-a" lean-type="Char">a rune</dfn> is U+0061.</p>
<p>A <dfn export id="p-a" lean-name="isAStr">a string</dfn> is a <a>string</a> whose <a>runes</a> are all <a>a runes</a>.</p>
<p>A <dfn export id="g-a" lean-kind="grammar" lean-name="ValidA">valid a</dfn> must be "<code>a</code>".</p>
<p>To <dfn export id="op-p" lean-kind="algorithm" lean-effect="parse" lean-manual="Neg.p" lean-params="(s : String)" lean-ret="String">a parser</dfn> a <a>string</a>.</p>
<div algorithm lean-name="idA" lean-params="(s : String)" lean-ret="String"><p>To <dfn export id="op-id1">id one</dfn> <var>s</var>:</p><ol><li><p>Return <var>s</var>.</p></li></ol></div>
<div algorithm lean-name="idB" lean-params="(s : String)" lean-ret="String"><p>To <dfn export id="op-id2">id two</dfn> <var>s</var>:</p><ol><li><p>Return <var>s</var>.</p></li></ol></div>
"""
        bad_specs = [
            # Unrecognized prose inside opted-in theorem
            (base_defs + '<p class=theorem id="bad-prose" lean>Some completely unrecognized theorem prose.</p></section>', "Unrecognized theorem prose"),
            # Legacy Pattern 5 syntax fails closed
            (base_defs + '<p class=theorem id="bad-uniq" lean>For any <a>string</a>, the <a>a parser</a> succeeds with no <a>parse errors</a> if and only if the input is a <a>valid a</a>, and every such input has a unique grammar derivation.</p></section>', "Expected `<var>` binder"),
            # `lean-signature` without `lean-name`
            (base_defs + '<p class=theorem id="bad-noname" lean-signature="True">Missing name.</p></section>', "requires a `lean-name`"),
            # Forbidden `:=` inside `lean-signature`
            (base_defs + '<p class=theorem id="bad-assign" lean-name="bad_assign" lean-signature="(x : Nat) : x = x := rfl">Has assign.</p></section>', "':=' or 'sorry'"),
            # Forbidden `sorry` inside `lean-signature`
            (base_defs + '<p class=theorem id="bad-sorry" lean-name="bad_sorry" lean-signature="(x : Nat) : sorry">Has sorry.</p></section>', "':=' or 'sorry'"),
            # Unbalanced delimiters inside `lean-signature`
            (base_defs + '<p class=theorem id="bad-bal" lean-name="bad_bal" lean-signature="(x : Nat : x = x">Unbalanced.</p></section>', "unbalanced"),
            # Multi-function `or` prose theorem fails closed (1 theorem per block)
            (base_defs + '<p class=theorem id="bad-multi" lean-name="single_name">Applying <a>id one</a> or <a>id two</a> to an <a>a string</a> returns an <a>a string</a>.</p></section>', "Unrecognized theorem prose"),
            # Multi-sentence prose theorem fails closed (1 theorem per block)
            (base_defs + '<p class=theorem id="bad-two-sent" lean>Applying <a>id one</a> to an <a>a string</a> returns an <a>a string</a>. Applying <a>id two</a> to an <a>a string</a> returns an <a>a string</a>.</p></section>', "must contain a single sentence"),
            # Multi-<p> prose `<div class=theorem>` fails closed (1 theorem per block)
            (base_defs + '<div class=theorem id="bad-div-p" lean><p>Applying <a>id one</a> to an <a>a string</a> returns an <a>a string</a>.</p><p>Applying <a>id two</a> to an <a>a string</a> returns an <a>a string</a>.</p></div></section>', "must contain a single `<p>` or `<li>` item"),
            # Multi-<li> prose `<div class=theorem>` fails closed (1 theorem per block)
            (base_defs + '<div class=theorem id="bad-div-li" lean><ul><li>Applying <a>id one</a> to an <a>a string</a> returns an <a>a string</a>.</li><li>Applying <a>id two</a> to an <a>a string</a> returns an <a>a string</a>.</li></ul></div></section>', "must contain a single `<p>` or `<li>` item"),
            # Mutual-inverse prose fails closed (split into two left-inverse blocks)
            (base_defs + '<p class=theorem id="bad-mutinv" lean><a>id one</a> and <a>id two</a> are mutual inverses between <a>a strings</a> and <a>a strings</a>.</p></section>', "Unrecognized theorem prose"),
            # Follow-up `"it"` pronoun fails closed (each theorem block is self-contained)
            (base_defs + '<p class=theorem id="bad-it" lean>Running it with <i>flag</i> set to true succeeds with no <a>parse errors</a> if and only if the input is a <a>valid a</a>.</p></section>', "Unrecognized theorem prose"),
            # Duplicate theorem names
            (base_defs + '<p class=theorem id="dup-1" lean-name="dup_thm" lean-signature="True">One.</p><p class=theorem id="dup-2" lean-name="dup_thm" lean-signature="True">Two.</p></section>', "Duplicate compiled theorem name"),
        ]
        for body, expected_msg in bad_specs:
            with self.assertRaises(CompileError) as error_context:
                compile_spec_text(make_spec(body, shortname="neg-thm", extra_meta="Lean-Namespace: Neg\n"))
            self.assertIn(expected_msg, str(error_context.exception))

        # `--challenge-out` without `Lean-Namespace` fails closed.
        no_ns_spec = make_spec('<p class=theorem id="ok-no-ns" lean-name="ok_thm" lean-signature="True">Ok.</p>', shortname="no-ns")
        compiler = SpecCompiler(content=no_ns_spec, source_name="no-ns.bs")
        try:
            compiler.compile()
            with self.assertRaises(CompileError):
                compiler.render_challenge()
            with self.assertRaises(CompileError):
                compiler.build_comparator()
        finally:
            compiler.close()

    def test_theorem_id_enforcement_and_challenge_docstrings(self) -> None:
        base_defs = """
<section lean>
<h2>Defs</h2>
<p>A <dfn export id="s-a" lean-type="Char">a rune</dfn> is U+0061.</p>
<p>A <dfn export id="s-ab" lean-type="Char">ab rune</dfn> is U+0061 or U+0062.</p>
"""
        # Missing `id` on opted-in `.theorem` containers is synthesized
        # automatically by Bikeshed as `theorem-<8hex>` and cited in Challenge.lean docstrings.
        synth_cases = [
            base_defs + '<p class="theorem" lean>For any <var>c</var> (an <a>a rune</a>), <var>c</var> is an <a>ab rune</a>.</p></section>',
            base_defs + '<div class="theorem" lean><p>For any <var>c</var> (an <a>a rune</a>), <var>c</var> is an <a>ab rune</a>.</p></div></section>',
            base_defs + '<p class="theorem" lean-name="p_synth" lean-signature="True">Synthesized id on p.</p></section>',
        ]
        for body in synth_cases:
            synth_compiler = SpecCompiler(
                content=make_spec(body, shortname="synth-id", extra_meta="Lean-Namespace: SynthId\n"),
                source_name="synth-id.bs",
            )
            try:
                synth_compiler.compile()
                ch_synth = synth_compiler.render_challenge()
            finally:
                synth_compiler.close()
            self.assertRegex(
                ch_synth,
                r"Compiled from `synth-id\.bs`:L\d+ \(`#theorem-[0-9a-f]{8}`\)\.",
                f"Expected synthesized theorem-<8hex> anchor for body={body!r}, got:\n{ch_synth}",
            )

        # Explicit empty/whitespace `id` on `.theorem` containers and Lean opt-in attrs on descendants fail closed.
        bad_id_cases = [
            (base_defs + '<p class="theorem" id="" lean>Every <a>a rune</a> is an <a>ab rune</a>.</p></section>', "must have a non-empty 'id' attribute"),
            (base_defs + '<p class="theorem" id="   " lean>Every <a>a rune</a> is an <a>ab rune</a>.</p></section>', "must have a non-empty 'id' attribute"),
            (base_defs + '<p class="theorem" id="has space" lean>Every <a>a rune</a> is an <a>ab rune</a>.</p></section>', "must not contain whitespace, got 'has space'"),
            (base_defs + '<div class="theorem" id="div space" lean><p>Every <a>a rune</a> is an <a>ab rune</a>.</p></div></section>', "must not contain whitespace, got 'div space'"),
            (base_defs + '<div class="theorem" id="ok-div"><ul><li id="li-1" lean-name="li_ws" lean-signature="True">Descendant li.</li></ul></div></section>', "Lean opt-in attributes are not allowed on descendants of a theorem block"),
            (base_defs + '<p class="theorem" id="ok-p"><span id="sp-1" lean-name="sp_ws" lean-signature="True">Descendant span.</span></p></section>', "Lean opt-in attributes are not allowed on descendants of a theorem block"),
            (base_defs + '<p class="theorem" id="ok-p2"><span lean>Descendant bare lean.</span></p></section>', "Lean opt-in attributes are not allowed on descendants of a theorem block"),
        ]
        for body, expected_msg in bad_id_cases:
            with self.assertRaises(CompileError) as error_context:
                compile_spec_text(make_spec(body, shortname="neg-id", extra_meta="Lean-Namespace: NegId\n"))
            self.assertIn(expected_msg, str(error_context.exception), f"Failed for body={body!r}")

        # Defense-in-depth: `compile_theorems` itself rejects missing or whitespace `.theorem` `id`
        # even if Bikeshed DOM validation was bypassed after loading.
        from b2l.dom import collect_opted_in_theorems, load_spec as load_dom_spec
        from b2l.symbols import SymbolRegistry
        from b2l.theorems import compile_theorems

        loaded = load_dom_spec(
            content=make_spec(
                base_defs + '<p class="theorem" id="temp-id" lean-name="direct_ok" lean-signature="True">Ok.</p></section>',
                shortname="direct-id",
                extra_meta="Lean-Namespace: DirectId\n",
            ),
            source_name="direct-id.bs",
        )
        try:
            theorems = collect_opted_in_theorems(loaded.root, loaded.ignored_classes)
            self.assertEqual(len(theorems), 1)
            empty_registry = SymbolRegistry("direct-id", "DirectId", "direct-id.bs")
            theorems[0].set("id", "bad id")
            with self.assertRaises(CompileError) as ws_error_context:
                compile_theorems(loaded.root, empty_registry, loaded.ignored_classes, source_name="direct-id.bs", namespace="DirectId")
            self.assertIn("must not contain whitespace", str(ws_error_context.exception))
            theorems[0].removeAttr("id")
            with self.assertRaises(CompileError) as missing_error_context:
                compile_theorems(loaded.root, empty_registry, loaded.ignored_classes, source_name="direct-id.bs", namespace="DirectId")
            self.assertIn("non-empty 'id' attribute", str(missing_error_context.exception))
        finally:
            loaded.spec.close()

        # Positive docstring tests: short (<=96), long (>96 wrapped), empty prose, bare `<code>`
        # (including backticks), `<code><a>` / `<code><var>` un-backticked, `/-` / `-/` escaping,
        # ignored children, and direct `<div class=theorem>` with multiple explanatory `<p>` children.
        doc_bs_source = make_spec(
            base_defs
            + """
<p class="theorem" id="thm-short" lean-name="short_thm" lean-signature="True">Bare <code>alpha</code>, tick <code>a`b</code>, linked <code><a>a rune</a></code>, var <code><var>x</var></code>, delims /- and -/ and /-/ ( ok ) . <span lean-ignore>Ignored tail.</span></p>
<p class="theorem" id="thm-long" lean-name="long_thm" lean-signature="True">This theorem prose intentionally exceeds ninety-six characters so that the Challenge docstring renderer wraps it neatly across multiple lines with a blank line before provenance.</p>
<p class="theorem" id="thm-empty" lean-name="empty_thm" lean-signature="True"></p>
<p class="theorem" id="thm-note-skip" lean-name="note_skip_thm" lean-signature="True">Main claim. <span class="note">Informative note skipped.</span></p>
<div class="theorem" id="thm-div-direct" lean-name="div_direct_sig" lean-signature="True">
  <p>First direct paragraph.</p>
  <p>Second direct paragraph with <code>/-</code>.</p>
</div>
</section>
""",
            shortname="doc-thm",
            extra_meta="Lean-Namespace: DocThm\n",
        )
        compiler = SpecCompiler(content=doc_bs_source, source_name="doc-thm.bs")
        try:
            compiler.compile()
            challenge_text = compiler.render_challenge()
        finally:
            compiler.close()

        # Short prose (<= 96 chars? Let's verify exact rendered prose and delimiters!)
        self.assertIn("Bare `alpha`, tick `` a`b ``, linked a rune, var x, delims / - and - / and / - / (ok).", challenge_text)
        self.assertNotIn("Ignored tail", challenge_text)
        self.assertNotIn("Informative note skipped", challenge_text)
        # Ensure zero unescaped `/-` or `-/` inside docstring prose bodies.
        for block in re.findall(r"/--([\s\S]*?)-/", challenge_text):
            self.assertNotIn("/-", block, f"Unescaped `/-` in doc comment:\n{block}")
            self.assertNotIn("-/", block, f"Unescaped `-/` in doc comment:\n{block}")
        # Short prose uses two-line `/-- <prose>\nCompiled from ... -/`.
        self.assertRegex(
            challenge_text,
            r"/-- Bare `alpha`, tick `` a`b ``, linked a rune, var x, delims / - and - / and / - / \(ok\)\.\nCompiled from `doc-thm\.bs`:L\d+ \(`#thm-short`\)\. -/\npublic theorem short_thm",
        )
        # Long prose (> 96 chars) wraps at <= 96 chars with `/--\n...\n\nCompiled from ...\n-/`.
        long_match = re.search(
            r"/--\n(?P<body>[\s\S]*?)\n\nCompiled from `doc-thm\.bs`:L\d+ \(`#thm-long`\)\.\n-/\npublic theorem long_thm",
            challenge_text,
        )
        self.assertIsNotNone(long_match, f"Expected wrapped multiline docstring for long_thm:\n{challenge_text}")
        assert long_match is not None
        body_lines = long_match.group("body").splitlines()
        self.assertGreater(len(body_lines), 1)
        for theorem_block in body_lines:
            self.assertLessEqual(len(theorem_block), 96, f"Wrapped docstring line exceeded 96 chars: {theorem_block!r}")
        # Empty prose uses single-line `/-- Compiled from ... -/`.
        self.assertRegex(
            challenge_text,
            r"/-- Compiled from `doc-thm\.bs`:L\d+ \(`#thm-empty`\)\. -/\npublic theorem empty_thm",
        )
        # Informative spans inside `.theorem` are skipped in docstring prose.
        self.assertRegex(
            challenge_text,
            r"/-- Main claim\.\nCompiled from `doc-thm\.bs`:L\d+ \(`#thm-note-skip`\)\. -/\npublic theorem note_skip_thm",
        )
        # Direct `<div class=theorem lean-signature=...>` extracts prose across `<p>` children without fusing them.
        self.assertRegex(
            challenge_text,
            r"/-- First direct paragraph\. Second direct paragraph with `/ -`\.\nCompiled from `doc-thm\.bs`:L\d+ \(`#thm-div-direct`\)\. -/\npublic theorem div_direct_sig",
        )


class TestPass24HtmlParityAndWarningAsError(unittest.TestCase):
    """Negative and positive tests for built-in `check_html_reflection_parity` and `warningAsError = true`."""

    def test_html_reflection_parity_positive_and_zero_dfn_spec(self) -> None:
        # Zero-dfn spec (no hardcoded `<dfn>` count and no `len(lean_dfns) > 0` assumption).
        check_html_reflection_parity("<main><p>Plain prose only.</p></main>", {"symbols": {}})

        # Valid `<dfn>`, heading-hosted `<h3 data-dfn-type>`, and anonymous `<div data-algorithm>`.
        html = (
            "<main>"
            '<p><dfn id="d1" data-lean-kind="const" data-lean-name="Demo.c1">c1</dfn></p>'
            '<h3 id="h1" data-dfn-type="dfn" data-lean-kind="const" data-lean-name="Demo.h1">H1</h3>'
            '<div data-algorithm="anon" data-lean-kind="algorithm" data-lean-name="Demo.anonOp"><p>Run.</p></div>'
            '<p class="theorem">Theorem prose with zero data-lean attrs.</p>'
            "</main>"
        )
        manifest = {
            "symbols": {
                "d1": {
                    "lean_name": "Demo.c1",
                    "data_lean_attrs": {"data-lean-kind": "const", "data-lean-name": "Demo.c1"},
                },
                "h1": {
                    "lean_name": "Demo.h1",
                    "data_lean_attrs": {"data-lean-kind": "const", "data-lean-name": "Demo.h1"},
                },
                "anon_synthetic_id": {
                    "lean_name": "Demo.anonOp",
                    "data_lean_attrs": {"data-lean-kind": "algorithm", "data-lean-name": "Demo.anonOp"},
                },
                "enum_container_only": {
                    "lean_name": "Demo.ErrEnum",
                    "data_lean_attrs": {},
                },
            }
        }
        check_html_reflection_parity(html, manifest)

    def test_html_reflection_parity_rejects_leaks_invalid_hosts_and_mismatches(self) -> None:
        base_manifest = {
            "symbols": {
                "d1": {
                    "lean_name": "Demo.c1",
                    "data_lean_attrs": {"data-lean-kind": "const", "data-lean-name": "Demo.c1"},
                }
            }
        }
        good_dfn = '<dfn id="d1" data-lean-kind="const" data-lean-name="Demo.c1">c1</dfn>'

        negative_cases: list[tuple[str, dict[str, Any], str, str]] = [
            # Leaked internal authoring/in-memory attributes
            (f'<p lean>{good_dfn}</p>', base_manifest, "theorem", "leaked internal attr 'lean'"),
            (f'<p lean-signature="True">{good_dfn}</p>', base_manifest, "theorem", "leaked internal attr 'lean-signature'"),
            (f'<p bs-lean-manual="Nat">{good_dfn}</p>', base_manifest, "theorem", "leaked internal attr 'bs-lean-manual'"),
            # Non-public data-lean / data-lean-* attributes
            ('<dfn id="d1" data-lean="" data-lean-name="Demo.c1">c1</dfn>', base_manifest, "theorem", "non-public attr 'data-lean'"),
            ('<dfn id="d1" data-lean-signature="True" data-lean-name="Demo.c1">c1</dfn>', base_manifest, "theorem", "non-public attr 'data-lean-signature'"),
            ('<dfn id="d1" data-lean-bogus="x" data-lean-name="Demo.c1">c1</dfn>', base_manifest, "theorem", "non-public attr 'data-lean-bogus'"),
            # Invalid host tags (including `.theorem`, custom theorem class, and `<dfn>` inside `.theorem`)
            (f'<p data-lean-name="Demo.bad">{good_dfn}</p>', base_manifest, "theorem", "invalid host <p"),
            (f'<section data-lean-kind="set">{good_dfn}</section>', base_manifest, "theorem", "invalid host <section"),
            (f'<p class="theorem" data-lean-name="Demo.thm">Claim.</p>{good_dfn}', base_manifest, "theorem", "inside theorem element"),
            (f'<div class="theorem"><ul><li data-lean-name="Demo.thm">Item.</li></ul></div>{good_dfn}', base_manifest, "theorem", "inside theorem element"),
            (f'<div class="theorem"><dfn id="d2" data-lean-name="Demo.t2">bad</dfn></div>{good_dfn}', base_manifest, "theorem", "inside theorem element"),
            (f'<p class="custom-thm" data-lean-name="Demo.ct">Custom.</p>{good_dfn}', base_manifest, "custom-thm", "inside theorem element"),
            # Anonymous `<div data-algorithm>` missing or duplicate `data-lean-name`
            (f'<div data-algorithm="a" data-lean-kind="algorithm"></div>{good_dfn}', base_manifest, "theorem", "without `data-lean-name`"),
            (
                '<div data-algorithm="a" data-lean-name="Demo.dup"></div>'
                '<div data-algorithm="b" data-lean-name="Demo.dup"></div>',
                {"symbols": {"a": {"lean_name": "Demo.dup", "data_lean_attrs": {"data-lean-name": "Demo.dup"}}}},
                "theorem",
                "duplicate anonymous <div data-algorithm>",
            ),
            # Manifest mismatches on `<dfn>`
            ('<dfn id="d1" data-lean-kind="const" data-lean-name="Demo.WRONG">c1</dfn>', base_manifest, "theorem", "mismatch on #d1"),
            (f'{good_dfn}<dfn id="d2" data-lean-name="Demo.extra">extra</dfn>', base_manifest, "theorem", "absent from manifest"),
            ('<dfn id="d1">c1</dfn>', base_manifest, "theorem", "missing in HTML"),
            # Manifest mismatches on anonymous `<div data-algorithm>`
            (
                f'{good_dfn}<div data-algorithm="x" data-lean-name="Demo.ghost"></div>',
                base_manifest,
                "theorem",
                "absent from manifest",
            ),
            (
                good_dfn,
                {
                    "symbols": {
                        **base_manifest["symbols"],
                        "anon1": {
                            "lean_name": "Demo.missingDiv",
                            "data_lean_attrs": {"data-lean-name": "Demo.missingDiv"},
                        },
                    }
                },
                "theorem",
                "no matching anonymous <div data-algorithm>",
            ),
        ]
        for html, manifest, theorem_class, expected in negative_cases:
            with self.assertRaises(CompileError) as error_context:
                check_html_reflection_parity(html, manifest, source_name="neg.bs", theorem_class=theorem_class)
            self.assertIn(expected, str(error_context.exception), f"For HTML {html!r}, got: {error_context.exception}")

    def test_lakefile_enables_warning_as_error(self) -> None:
        lakefile = (LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
        data = tomllib.loads(lakefile)
        self.assertEqual(data.get("leanOptions", {}).get("warningAsError"), True)

    def test_invariant_heading_ignore_and_plain_markdown_outside_opted_section(self) -> None:
        bs_source = make_spec(
            """
<h2 id="s-types" lean>Types</h2>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="box-s" lean-kind="struct" lean-name="BoxRec">box</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for=box id="box-lbl">label</dfn></dt>
  <dd>A <a>string</a>. It is initially the empty string.</dd>
</dl>

<h2 id="s-prose">Unopted Narrative Section</h2>

Invariant: Given <var>b</var> (a <a for=/>box</a>), <var>b</var>'s <a for=box>label</a> is not the empty string.

<h3 id="s-ignored" lean-ignore>Ignored Subsection</h3>

Invariant: A <a for=/>box</a>'s <a for=box>label</a> dances merrily in the rain.

<div>
<p class="invariant">A <a for=/>box</a>'s <a for=box>label</a> sings loudly in a nested div.</p>
</div>
""",
            shortname="inv-scope",
            extra_meta="Lean-Namespace: InvScope\n",
        )
        lean_code, _, _ = compile_spec_text(bs_source, source_name="inv-scope.bs")
        self.assertIn("def BoxRec.Invariant (record : BoxRec) : Prop :=", lean_code)
        self.assertIn('record.label ≠ ""', lean_code)
        self.assertNotIn("dances", lean_code)
        self.assertNotIn("sings", lean_code)

        # Scoped `lean-params` without `lean-kind` surfaces cleanly as CompileError.
        bad_scope = make_spec('<h2 lean-params="(c : Char)">Bad</h2>\n', shortname="bad-sc", extra_meta="Lean-Namespace: BadSc\n")
        with self.assertRaises(CompileError) as error_context:
            compile_spec_text(bad_scope, source_name="bad-sc.bs")
        self.assertIn("Scoped 'lean-params' on <h2> requires an active 'lean-kind'", str(error_context.exception))


class TestPass27DefaultPathsAndTerminationShorthand(unittest.TestCase):
    """Tests for T1 metadata-derived default CLI paths and T2 `Note: Termination:` shorthand."""

    def test_default_output_paths_from_metadata_with_and_without_theorems(self) -> None:
        with tempfile.TemporaryDirectory() as temp_dir:
            root = Path(temp_dir)
            # 1. Starter spec without theorems, default Lean-Root (`lean`), sibling Prelude.lean
            starter_dir = root / "starter"
            starter_dir.mkdir()
            (starter_dir / "lean" / "ToyDef").mkdir(parents=True)
            (starter_dir / "lean" / "ToyDef" / "Prelude.lean").write_text("module\n", encoding="utf-8")
            starter_bs_source = starter_dir / "toy-def.bs"
            starter_bs_source.write_text(
                make_spec(
                    """
<section id="s-sets" lean>
<h2>Sets</h2>
<p>A <dfn export id="c-dig">tiny digit</dfn> is a code point in the range U+0030 (0) to U+0039 (9), inclusive.</p>
</section>
""",
                    shortname="toy-def",
                    extra_meta="Lean-Namespace: ToyDef\n",
                ),
                encoding="utf-8",
            )
            self.assertEqual(b2l_cli.main(["--input", str(starter_bs_source)]), 0)
            gen_path = starter_dir / "lean" / "ToyDef" / "Generated.lean"
            man_path = starter_dir / "lean" / "toy-def.lean-manifest.json"
            ch_path = starter_dir / "lean" / "ToyDef" / "Challenge.lean"
            cmp_path = starter_dir / "lean" / "comparator.json"
            self.assertTrue(gen_path.is_file())
            self.assertTrue(man_path.is_file())
            self.assertFalse(ch_path.exists())
            self.assertFalse(cmp_path.exists())
            self.assertIn("public import ToyDef.Prelude", gen_path.read_text(encoding="utf-8"))
            self.assertEqual(b2l_cli.main(["--input", str(starter_bs_source), "--check"]), 0)

            # Explicit `--output` only writes `--output` (backward compatible).
            explicit_out = starter_dir / "custom" / "OnlyOut.lean"
            self.assertEqual(b2l_cli.main(["--input", str(starter_bs_source), "--output", str(explicit_out)]), 0)
            self.assertTrue(explicit_out.is_file())
            self.assertFalse((starter_dir / "custom" / "toy-def.lean-manifest.json").exists())

            # 2. Spec with custom `Lean-Root: formal` and an opted-in theorem emits Challenge.lean & comparator.json.
            theorem_dir = root / "thm"
            theorem_dir.mkdir()
            theorem_bs_source = theorem_dir / "toy-thm.bs"
            theorem_body = """
<section id="s-sets" lean>
<h2>Sets</h2>
<p>A <dfn export id="c-a">tiny digit</dfn> is a code point in the range U+0030 (0) to U+0039 (9), inclusive.</p>
<p>A <dfn export id="c-b">wide digit</dfn> is a code point in the range U+0030 (0) to U+0046 (F), inclusive.</p>
</section>
"""
            theorem_bs_source.write_text(
                make_spec(
                    theorem_body
                    + '<p class="theorem" id="thm-tiny-wide" lean>For any <var>c</var> (a <a>tiny digit</a>), <var>c</var> is a <a>wide digit</a>.</p>\n',
                    shortname="toy-thm",
                    extra_meta="Lean-Namespace: ToyThm\nLean-Root: formal\n",
                ),
                encoding="utf-8",
            )
            self.assertEqual(b2l_cli.main(["--input", str(theorem_bs_source)]), 0)
            generated_file = theorem_dir / "formal" / "ToyThm" / "Generated.lean"
            manifest_file = theorem_dir / "formal" / "toy-thm.lean-manifest.json"
            challenge_file = theorem_dir / "formal" / "ToyThm" / "Challenge.lean"
            comparator_file = theorem_dir / "formal" / "comparator.json"
            self.assertTrue(generated_file.is_file())
            self.assertTrue(manifest_file.is_file())
            self.assertTrue(challenge_file.is_file())
            self.assertTrue(comparator_file.is_file())
            self.assertEqual(b2l_cli.main(["--input", str(theorem_bs_source), "--check"]), 0)

            # Removing the theorem while Challenge.lean/comparator.json exist on disk still triggers `--check` drift.
            theorem_bs_source.write_text(
                make_spec(
                    theorem_body,
                    shortname="toy-thm",
                    extra_meta="Lean-Namespace: ToyThm\nLean-Root: formal\n",
                ),
                encoding="utf-8",
            )
            self.assertEqual(b2l_cli.main(["--input", str(theorem_bs_source), "--check"]), 1)

            # 3. Missing Lean-Namespace with omitted `--output` fails closed.
            no_namespace_bs_source = root / "no-ns.bs"
            no_namespace_bs_source.write_text(
                make_spec(
                    '<p><dfn export id="x" lean>tiny digit</dfn> is a code point in the range U+0030 (0) to U+0039 (9), inclusive.</p>\n',
                    shortname="no-ns",
                ),
                encoding="utf-8",
            )
            self.assertEqual(b2l_cli.main(["--input", str(no_namespace_bs_source)]), 1)

    def test_markdown_note_termination_shorthand_compiles_and_typechecks(self) -> None:
        bs_source = make_spec(
            """
<section id="s-alg" lean>
<h2>Loop</h2>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="t-cp" lean-kind="type" lean-manual="Char">code point</dfn> is a character.</p>
<p>A <dfn export id="c-sp">blank</dfn> is U+0020 SPACE.</p>
<div algorithm>
<p>To <dfn export id="fn-skip">skip prefix</dfn>, given a <a>string</a> <var>input</var>, run these steps. They return a <a>string</a>.</p>
<ol>
  <li>Let <var>position</var> be a pointer for <var>input</var>.</li>
  <li>Let <var>result</var> be the empty string.</li>
  <li>
    <p>While <var>position</var> does not point past the end of <var>input</var> and the code point at <var>position</var> within <var>input</var> is a <a>blank</a>:</p>

    Note: Termination: each iteration strictly decreases remaining code points in <var>input</var>.

    <ol>
      <li>Append the code point at <var>position</var> within <var>input</var> to <var>result</var>.</li>
      <li>Advance <var>position</var> to the next code point.</li>
    </ol>
  </li>
  <li>Return <var>result</var>.</li>
</ol>
</div>
</section>
""",
            shortname="note-term",
            extra_meta="Lean-Namespace: NoteTerm\n",
        )
        lean_code, _, _ = compile_spec_text(bs_source, source_name="note-term.bs")
        self.assertIn("def skipPrefix", lean_code)
        typecheck_lean(lean_code)


class TestPass29StringLikeValueTypeNarrowing(unittest.TestCase):
    """Pass 29: `StringLike.toString` and flow-sensitive `value_type == \"String\"` narrowing."""

    def test_early_return_guard_narrows_string_like_to_string_and_typechecks(self) -> None:
        bs_source = make_spec(
            """
<section id="s-narrow" lean>
<h2>Value-Type String Narrowing</h2>

<p>A <dfn export id="t-unit" lean-kind="type" lean-manual="RawUnit">raw unit</dfn> is an elementary code value.</p>
<p>A <dfn export id="t-raw" lean-kind="type" lean-manual="RawText">raw text</dfn> is a sequence of [=raw unit=]s.</p>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">clean string</dfn> holds valid characters.</p>

<p>A <dfn export id="s-good" lean-params="{C : Type} [CharLike C] (c : C)">good unit</dfn> is a [=raw unit=] in the range U+0000 to U+007F, inclusive.</p>
<p>A <dfn export id="p-valid-text" lean-name="isValidText" lean-value-type="String">valid text</dfn> is a [=raw text=] whose [=raw unit=]s are all [=good unit=]s.</p>

<p>A [=clean string=] <var>s</var> <dfn export id="p-nonempty-clean" lean-name="isNonemptyClean">is nonempty clean</dfn> if <var>s</var> is not the empty string.</p>

<div algorithm>
<p>To <dfn export id="op-check-clean">check clean</dfn> given a [=clean string=] <var>s</var>, run these steps. They return a boolean.</p>
<ol>
  <li>If <var>s</var> is the empty string, then return false.</li>
  <li>Return true.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-parse-clean">parse clean</dfn> given a [=clean string=] <var>s</var> and a boolean <var>strict</var>, run these steps. They return failure or a [=clean string=].</p>
<ol>
  <li>If <var>strict</var> and <var>s</var> is the empty string, then return failure.</li>
  <li>Return <var>s</var>.</li>
</ol>
</div>

<div algorithm>
<p>A [=raw text=] <var>x</var> is a <dfn export id="op-clean-entry">clean entry</dfn> if these steps return true:</p>
<ol>
  <li>If <var>x</var> is not a [=valid text=], then return false.</li>
  <li>Return the result of running [=check clean=] with <var>x</var>.</li>
</ol>
</div>

<div algorithm>
<p>A [=raw text=] <var>x</var> is a <dfn export id="op-strict-clean">strict clean entry</dfn> if these steps return true:</p>
<ol>
  <li>If <var>x</var> is not a [=valid text=], then return false.</li>
  <li>Let <var>res</var> be the result of running [=parse clean=] with <var>x</var> and true.</li>
  <li>If <var>res</var> is failure, then return false.</li>
  <li>Return true.</li>
</ol>
</div>

<div algorithm>
<p>A [=raw text=] <var>x</var> is a <dfn export id="op-pred-clean">predicate clean entry</dfn> if these steps return true:</p>
<ol>
  <li>If <var>x</var> is not a [=valid text=], then return false.</li>
  <li>If <var>x</var> [=is nonempty clean=], then return true.</li>
  <li>Return false.</li>
</ol>
</div>

<div algorithm>
<p>A [=raw text=] <var>x</var> is a <dfn export id="op-pos-branch">positive clean entry</dfn> if these steps return true:</p>
<ol>
  <li>If <var>x</var> is a [=valid text=], then return the result of running [=check clean=] with <var>x</var>.</li>
  <li>Return false.</li>
</ol>
</div>
</section>
""",
            shortname="narrow-str",
            extra_meta="Lean-Namespace: NarrowStr\n",
        )
        lean_code, manifest, _ = compile_spec_text(bs_source, source_name="narrow-str.bs")

        self.assertEqual(manifest["symbols"]["p-valid-text"]["value_type"], "String")
        self.assertIn("def cleanEntry (x : RawText) : Bool :=", lean_code)
        self.assertIn("def strictCleanEntry (x : RawText) : Bool :=", lean_code)
        self.assertIn("def predicateCleanEntry (x : RawText) : Bool :=", lean_code)
        self.assertIn("def positiveCleanEntry (x : RawText) : Bool :=", lean_code)
        self.assertIn("(checkClean (Bikeshed2Lean.StringLike.toString x))", lean_code)
        self.assertIn("(parseClean (Bikeshed2Lean.StringLike.toString x) true)", lean_code)
        self.assertIn("isNonemptyClean (Bikeshed2Lean.StringLike.toString x)", lean_code)

        preamble = """
namespace NarrowStr
structure RawUnit where
  val : Nat
  deriving DecidableEq, Inhabited

instance : Bikeshed2Lean.ValueIdentity RawUnit where

instance : Bikeshed2Lean.CharLike RawUnit where
  toNat u := u.val
  ofNat n := ⟨n⟩
  ofChar c := ⟨c.toNat⟩

structure RawText where
  units : List RawUnit
  deriving DecidableEq, Inhabited

instance : Bikeshed2Lean.ValueIdentity RawText where

instance : Bikeshed2Lean.StringLike RawText RawUnit where
  toChars s := s.units
  ofChars cs := ⟨cs⟩

def RawText.ofString (s : String) : RawText :=
  ⟨s.toList.map (fun c => ⟨c.toNat⟩)⟩
end NarrowStr
"""
        checks = """
namespace NarrowStr
#guard Bikeshed2Lean.StringLike.toString "abc" == "abc"
#guard cleanEntry (RawText.ofString "ok") == true
#guard cleanEntry (RawText.ofString "") == false
#guard cleanEntry ⟨[⟨0xD800⟩]⟩ == false
#guard strictCleanEntry (RawText.ofString "ok") == true
#guard strictCleanEntry (RawText.ofString "") == false
#guard strictCleanEntry ⟨[⟨0xD800⟩]⟩ == false
#guard predicateCleanEntry (RawText.ofString "ok") == true
#guard predicateCleanEntry (RawText.ofString "") == false
#guard predicateCleanEntry ⟨[⟨0xD800⟩]⟩ == false
#guard positiveCleanEntry (RawText.ofString "ok") == true
#guard positiveCleanEntry ⟨[⟨0xD800⟩]⟩ == false
example (s : String) : Bikeshed2Lean.StringLike.toString s = s := by simp
end NarrowStr
"""
        typecheck_lean(
            lean_code.replace("namespace NarrowStr\n", preamble + "\nnamespace NarrowStr\n", 1),
            checks=checks,
        )

    def test_declarative_and_header_refined_return_types_inferred_without_lean_ret(self) -> None:
        bs_source = make_spec(
            """
<section id="s-refret" lean>
<h2>Inferred Refined Return Types</h2>

<p>A <dfn export id="t-byte" lean-kind="type" lean-manual="UInt8">byte</dfn> is an 8-bit integer.</p>
<p>A <dfn export id="t-bs" lean-kind="type" lean-manual="List UInt8">byte sequence</dfn> is a list of bytes.</p>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds characters.</p>
<p>A <dfn export id="t-cp" lean-kind="type" lean-manual="Char">code point</dfn> is a character.</p>
<p>A <dfn export id="c-lo">low glyph</dfn> is a [=code point=] in the range U+0000 to U+00FF, inclusive.</p>
<p>A <dfn export id="c-tiny">tiny glyph</dfn> is a [=code point=] in the range U+0000 to U+007F, inclusive.</p>
<p>An <dfn export id="c-uhex">upper hex digit</dfn> is a [=code point=] in the range U+0030 (0) to U+0039 (9), inclusive, or in the range U+0041 (A) to U+0046 (F), inclusive.</p>
<p>A <dfn export id="p-lo-str" lean-name="isLowStr" lean-refined-type="LowStr">low string</dfn> is a [=string=] whose [=code point=]s are all [=low glyph=]s.</p>
<p>A <dfn export id="p-tiny-str" lean-name="isTinyStr" lean-refined-type="TinyStr">tiny string</dfn> is a [=string=] whose [=code point=]s are all [=tiny glyph=]s.</p>
<p>A <dfn export id="c-tiny-byte" lean-params="(b : UInt8)">tiny byte</dfn> is a [=byte=] in the range 0x00 to 0x7F, inclusive.</p>

<div algorithm>
<p>To <dfn export id="op-unpack">unpack bytes</dfn> a [=byte sequence=] <var>input</var>, run these steps. They return a [=low string=].</p>
<ol>
  <li>Return "<code>A</code>".</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-hex-byte">escape byte</dfn> a [=byte=] <var>b</var>, run these steps. They return a [=tiny string=].</p>
<ol>
  <li>Return "<code>%2F</code>".</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-unpack-tiny">unpack tiny bytes</dfn> a [=byte sequence=] <var>input</var>, run these steps. They return a [=tiny string=].</p>
<ol>
  <li>Return "<code>AB</code>".</li>
</ol>
</div>
</section>
""",
            shortname="ref-ret",
            extra_meta="Lean-Namespace: RefRet\n",
        )
        lean_code, manifest, _ = compile_spec_text(bs_source, source_name="ref-ret.bs")
        self.assertEqual(manifest["symbols"]["op-unpack"]["return_type"], "LowStr")
        self.assertEqual(manifest["symbols"]["op-hex-byte"]["return_type"], "TinyStr")
        self.assertEqual(manifest["symbols"]["op-unpack-tiny"]["return_type"], "TinyStr")
        self.assertIn("def unpackBytes (_input : List UInt8) : LowStr :=", lean_code)
        self.assertIn("def escapeByte (_b : UInt8) : TinyStr :=", lean_code)
        self.assertIn("def unpackTinyBytes (_input : List UInt8) : TinyStr :=", lean_code)
        typecheck_lean(
            lean_code,
            checks="""
namespace RefRet
#guard (unpackBytes [0x41, 0xFF]).val == "A"
#guard (escapeByte 0x2F).val == "%2F"
#guard (unpackTinyBytes [0x41, 0x42]).val == "AB"
end RefRet
""",
        )


class TestPass32ValueIdentitySeqLikeAndStructEquality(unittest.TestCase):
    """Tests for `ValueIdentity`, `SeqLike` nominal structs, `BitVec 128`, `is` vs `equals`, and type `equality` -> `BEq`."""

    @staticmethod
    def _assert_lean_fails(lean_code: str, *, expected_substrs: tuple[str, ...]) -> None:
        with tempfile.TemporaryDirectory(prefix="b2l_lean_neg_") as td:
            path = Path(td) / "NegTest.lean"
            path.write_text(lean_code, encoding="utf-8")
            process = subprocess.run(
                [str(LAKE_BIN), "--dir", str(LEAN_DIR), "env", "lean", str(path)],
                capture_output=True,
                text=True,
                check=False,
            )
            combined = process.stdout + "\n" + process.stderr
            if process.returncode == 0:
                raise AssertionError(f"Expected Lean typecheck failure, but succeeded!\n--- CODE ---\n{lean_code}")
            for sub in expected_substrs:
                if sub not in combined:
                    raise AssertionError(
                        f"Expected {sub!r} in Lean error output, got:\n{combined}\n--- CODE ---\n{lean_code}"
                    )

    def test_identity_succeeds_on_seqlike_uint128_primitives_enums_and_refinements(self) -> None:
        bs_source = make_spec(
            """
<section id="s-id-ok" lean>
<h2>Value Identity, Nominal SeqLike, and UInt128</h2>

<p>A value <var>a</var> <dfn export id="op-is" lt="is|identical to" lean-kind="algorithm" lean-manual="IdDemo.isIdentical">is</dfn> a value <var>b</var> if they are the same value.</p>
<p>A <dfn export id="t-byte" lean-kind="type" lean-manual="UInt8">octet</dfn> is an 8-bit integer.</p>
<p>A <dfn export id="t-u128" lean-kind="type" lean-manual="IdDemo.UInt128">128-bit unsigned integer</dfn> is an integer in the range 0 to 2<sup>128</sup> &minus; 1, inclusive.</p>
<p>An <dfn export id="t-oseq" lean-kind="type" lean-manual="IdDemo.OctetSeq">octet sequence</dfn> is a sequence of [=octets=].</p>
<p>A <dfn export id="t-q" lean-kind="type" lean-manual="IdDemo.Queue" lean-type="List">byte queue</dfn> is a list.</p>
<p>A <dfn export id="t-bag" lean-kind="type" lean-manual="IdDemo.Bag" lean-type="Type → Type">item bag</dfn> is a container.</p>
<p>A <dfn export id="t-codec" lean-kind="type" lean-manual="IdDemo.CodecTag">codec tag</dfn> is a tag.</p>
<p>The <dfn export id="v-primary" lean-kind="const" lean-manual="IdDemo.CodecTag.primary" lean-type="IdDemo.CodecTag">primary</dfn> tag.</p>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds characters.</p>
<p>A <dfn export id="t-cp" lean-kind="type" lean-manual="Char">code point</dfn> is a character.</p>
<p>To <dfn export id="fn-peek" lean-kind="algorithm" lean-manual="IdDemo.Queue.peekN" lean-params="{α : Type} (n : Nat) (q : Queue α)" lean-ret="List α">peeking</dfn> items from a queue.</p>
<p>An [=octet sequence=]'s <dfn export for="octet sequence" id="fn-oseq-len" lean-kind="algorithm" lean-manual="IdDemo.OctetSeq.len" lean-params="(s : OctetSeq)" lean-ret="Nat">length</dfn> is its byte count.</p>

<ul lean-name="ModeFlag">
  <li><dfn export id="f-fast">fast</dfn></li>
  <li><dfn export id="f-safe">safe</dfn></li>
</ul>

<p>A <dfn export id="c-lo">low glyph</dfn> is a [=code point=] in the range U+0000 to U+00FF, inclusive.</p>
<p>A <dfn export id="p-low-str" lean-name="isLowStr" lean-refined-type="LowStr">low string</dfn> is a [=string=] whose [=code point=]s are all [=low glyph=]s.</p>

<div algorithm>
<p>To <dfn export id="fn-shift-lower">shift lower</dfn> an [=octet sequence=] <var>input</var>, run these steps. They return an [=octet sequence=].</p>
<ol>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="fn-decode-oseq">decode octets</dfn> an [=octet sequence=] <var>input</var>, run these steps. They return a [=low string=].</p>
<ol>
  <li>Return "<code>AB</code>".</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="fn-encode-oseq">encode octets</dfn> a [=low string=] <var>input</var>, run these steps. They return an [=octet sequence=].</p>
<ol>
  <li>Let <var>out</var> be an empty [=octet sequence=].</li>
  <li>For each <var>c</var> of <var>input</var>:
    <ol>
      <li>Append a byte whose value is <var>c</var> to <var>out</var>.</li>
    </ol>
  </li>
  <li>Return <var>out</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="fn-check-ident">check identity</dfn> given a [=128-bit unsigned integer=] <var>x</var>, a [=128-bit unsigned integer=] <var>y</var>, a [=ModeFlag=] <var>m</var>, a [=low string=] <var>s1</var>, a [=low string=] <var>s2</var>, an [=octet sequence=] <var>b1</var>, and an [=octet sequence=] <var>b2</var>, run these steps. They return a boolean.</p>
<ol>
  <li>If <var>x</var> <a for=/>is</a> <var>y</var> and <var>m</var> is [=fast=] and <var>s1</var> is <a for=/>identical to</a> <var>s2</var> and <var>b1</var> is <a for=/>identical to</a> <var>b2</var>, then return true.</li>
  <li>Return false.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="fn-fits-u128">fits u128</dfn> given a nonnegative integer <var>n</var>, run these steps. They return a boolean.</p>
<ol>
  <li>If <var>n</var> is a [=128-bit unsigned integer=], then return true.</li>
  <li>Return false.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="fn-to-u128">to u128</dfn> given a nonnegative integer <var>n</var>, run these steps. They return a [=128-bit unsigned integer=].</p>
<ol>
  <li>Return <var>n</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="fn-assert-nat">checked id</dfn> given a nonnegative integer <var>a</var> and a nonnegative integer <var>b</var>, run these steps. They return a nonnegative integer.</p>
<ol>
  <li>Assert: <var>a</var> is <var>b</var>.</li>
  <li>Return <var>a</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="fn-copy-oseq">copy octets</dfn> given an [=octet sequence=] <var>input</var>, run these steps. They return an [=octet sequence=].</p>
<ol>
  <li>Let <var>output</var> be an empty [=octet sequence=].</li>
  <li>For each [=octet=] <var>byte</var> in <var>input</var>:
    <ol>
      <li>If <var>byte</var> is not 0x25 (%), then append <var>byte</var> to <var>output</var>.</li>
    </ol>
  </li>
  <li>Return <var>output</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="fn-has-bom">has header</dfn> given a [=byte queue=] of [=octets=] <var>q</var>, run these steps. They return a boolean.</p>
<ol>
  <li>Let <var>buf</var> be the result of [=peeking=] three bytes from <var>q</var>, converted to an octet sequence.</li>
  <li>If <var>buf</var> is 0xEF 0xBB 0xBF, then return true.</li>
  <li>Return false.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="fn-pass-raw">copy from raw</dfn> given a [=byte queue=] of [=octets=] <var>raw</var>, run these steps. They return an [=octet sequence=].</p>
<ol>
  <li>Return the result of [=copy octets=] given <var>raw</var>.</li>
</ol>
</div>

<p>A <dfn export id="t-list" lean-kind="type" lean-manual="List">list</dfn> is a list.</p>
<p>A <dfn export id="c-tiny-oct" lean-params="(b : UInt8)">tiny octet</dfn> is an [=octet=] in the range 0x00 to 0x7F, inclusive.</p>
<p>A <dfn export id="c-tiny-cp">tiny glyph</dfn> is a [=code point=] in the range U+0000 to U+007F, inclusive.</p>
<p>A <dfn export id="p-tiny-str" lean-name="isTinyStr" lean-refined-type="TinyStr">tiny string</dfn> is a [=string=] whose [=code point=]s are all [=tiny glyph=]s.</p>

<div algorithm>
<p>To <dfn export id="fn-first-lt">first octet less</dfn> given an [=octet sequence=] <var>a</var>, an [=octet sequence=] <var>b</var>, and a nonnegative integer <var>n</var>, run these steps. They return a boolean.</p>
<ol>
  <li>If the <var>n</var>th [=octet=] of <var>a</var> is less than the <var>n</var>th [=octet=] of <var>b</var>, then return true.</li>
  <li>Return false.</li>
</ol>
</div>

<div algorithm lean-ret="List OctetSeq">
<p>To <dfn export id="fn-collect-list">wrap single</dfn> given an [=octet sequence=] <var>x</var>:</p>
<ol>
  <li>Let <var>items</var> be a [=list=] of [=octet sequence=]s, initially empty.</li>
  <li>Append <var>x</var> to <var>items</var>.</li>
  <li>Return <var>items</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="fn-decode-tiny">decode tiny</dfn> an [=octet sequence=] <var>input</var>, run these steps. They return a [=tiny string=].</p>
<ol>
  <li>Assert: all bytes in <var>input</var> are [=tiny octet=]s.</li>
  <li>Return "<code>AB</code>".</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="fn-encode-tiny">encode tiny</dfn> a [=tiny string=] <var>input</var>, run these steps. They return an [=octet sequence=].</p>
<ol>
  <li>Return the [=encode octets=] of <var>input</var>.</li>
</ol>
</div>

<p class="theorem" id="thm-encode-tiny" lean-name="encodeTiny_returns_tinyOctets">For any <var>input</var> (a [=tiny string=]), all octets in the result of running [=encode tiny=] on <var>input</var> are [=tiny octets=].</p>
<p class="theorem" id="thm-decode-inverts-encode" lean-name="decodeTiny_inverts_encodeTiny">For any <var>input</var> (a [=tiny string=]), the result of running [=decode tiny=] on the result of running [=encode tiny=] on <var>input</var> = <var>input</var>.</p>
<p class="theorem" id="thm-encode-inverts-decode" lean-name="encodeTiny_inverts_decodeTiny" lean-signature="(input : OctetSeq) (precondition : (Bikeshed2Lean.SeqLike.toList input).all isTinyOctet = true) : encodeTiny (decodeTiny input precondition) = input">[=encode tiny=] is a left inverse of [=decode tiny=] on [=octet sequences=] whose [=octets=] are all [=tiny octets=].</p>

<div algorithm lean-ret="Nat">
<p>To <dfn export id="fn-while-q">count queue</dfn> given a [=string=] <var>input</var>:</p>
<ol>
  <li>Let <var>q</var> be <var>input</var> converted to a [=byte queue=].</li>
  <li>Let <var>n</var> be 1.</li>
  <li>While <var>n</var> is greater than 0:
    <p class="note">Termination: each iteration strictly decreases <var>n</var>.</p>
    <ol>
      <li>Set <var>q</var> to <var>q</var>.</li>
      <li>Decrease <var>n</var> by 1.</li>
    </ol>
  </li>
  <li>Return <var>n</var>.</li>
</ol>
</div>

<p>A [=ModeFlag=] <var>m</var> is <dfn export for="ModeFlag" id="p-flag-not-fast" lean-name="ModeFlag.isNotFast">not fast</dfn> if <var>m</var> is not [=fast=].</p>

<div algorithm lean-ret="Bool">
<p>To <dfn export id="fn-need-primary">need primary or flag</dfn> given a [=codec tag=] <var>tag</var> and a [=ModeFlag=] <var>flag</var>:</p>
<ol>
  <li>Assert: <var>tag</var> is [=primary=] or <var>flag</var> is not [=ModeFlag/not fast=].</li>
  <li>Return true.</li>
</ol>
</div>

<div algorithm lean-ret="Bool">
<p>To <dfn export id="fn-dispatch-tag">dispatch tag</dfn> given a [=codec tag=] <var>tag</var> and a [=ModeFlag=] <var>flag</var>:</p>
<ol>
  <li>If <var>tag</var> is not [=primary=] and <var>flag</var> is not [=fast=], then return false.</li>
  <li>Otherwise:
    <ol>
      <li>Assert: <var>flag</var> is <var>flag</var>.</li>
      <li>Return the result of [=need primary or flag=] given <var>tag</var> and <var>flag</var>.</li>
    </ol>
  </li>
</ol>
</div>
</section>
""",
            shortname="id-demo",
            extra_meta="Lean-Namespace: IdDemo\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="id-demo.bs")
        try:
            lean_code, manifest = compiler.compile()
            challenge_lean = compiler.render_challenge()
        finally:
            compiler.close()
        self.assertEqual(manifest["symbols"]["t-oseq"]["unit_meta"]["seq_elem_type"], "UInt8")
        self.assertIn("instance : Bikeshed2Lean.ValueIdentity ModeFlag where", lean_code)
        self.assertIn("instance : Bikeshed2Lean.ValueIdentity LowStr where", lean_code)
        self.assertIn("Bikeshed2Lean.isIdentical (x) (y)", lean_code)
        self.assertIn("Bikeshed2Lean.isIdentical (b1) (b2)", lean_code)
        self.assertIn(f"< {2**128}", lean_code)
        self.assertIn("BitVec.ofNat 128 n", lean_code)
        self.assertIn("(Bikeshed2Lean.SeqLike.empty : IdDemo.OctetSeq)", lean_code)
        self.assertIn("Bikeshed2Lean.SeqLike.ofList", lean_code)
        self.assertIn("((Bikeshed2Lean.SeqLike.ofList ((IdDemo.Queue.peekN 3 q))) : IdDemo.OctetSeq)", lean_code)
        self.assertIn("(Bikeshed2Lean.SeqLike.ofList [(0xEF : UInt8), (0xBB : UInt8), (0xBF : UInt8)])", lean_code)
        self.assertIn("(copyOctets (Bikeshed2Lean.SeqLike.ofList raw))", lean_code)
        self.assertIn("((Bikeshed2Lean.SeqLike.toList a)[n]!).toNat) < (((Bikeshed2Lean.SeqLike.toList b)[n]!).toNat)", lean_code)
        self.assertIn("let items := []", lean_code)
        self.assertIn("(Bikeshed2Lean.SeqLike.toList input).all isTinyOctet = true", lean_code)
        self.assertIn("(Bikeshed2Lean.SeqLike.toList (encodeTiny input)).all isTinyOctet = true", challenge_lean)
        self.assertIn("decodeTiny (encodeTiny input) (encodeTiny_returns_tinyOctets input) = input", challenge_lean)
        self.assertIn("(precondition : (Bikeshed2Lean.SeqLike.toList input).all isTinyOctet = true)", challenge_lean)
        self.assertNotIn(": IdDemo.Queue", lean_code)
        self.assertIn("@[b2l_pred] def ModeFlag.isNotFast", lean_code)
        self.assertIn(
            "def checkedId (a : Nat) (b : Nat) (_precondition : Bikeshed2Lean.isIdentical (a) (b) = true := by b2l_assert) : Nat :=",
            lean_code,
        )
        self.assertIn(
            "def needPrimaryOrFlag (tag : CodecTag) (flag : ModeFlag) (_precondition : Bikeshed2Lean.isIdentical (tag) (CodecTag.primary) = true ∨ ModeFlag.isNotFast flag = false := by b2l_assert) : Bool :=",
            lean_code,
        )
        self.assertIn(
            "have : Bikeshed2Lean.isIdentical (flag) (flag) = true := by b2l_assert",
            lean_code,
        )
        self.assertNotIn("let _ := Bikeshed2Lean.isIdentical", lean_code)

        preamble = """
namespace IdDemo
abbrev UInt128 := BitVec 128

structure OctetSeq where
  data : List UInt8
  deriving DecidableEq, Repr, Inhabited

instance : Bikeshed2Lean.ValueIdentity OctetSeq where

instance : Bikeshed2Lean.SeqLike OctetSeq UInt8 where
  toList := OctetSeq.data
  ofList := OctetSeq.mk

def OctetSeq.len (s : OctetSeq) : Nat := s.data.length

abbrev Queue (α : Type) := List α
def Queue.peekN {α : Type} (n : Nat) (q : Queue α) : List α := q.take n
abbrev Bag (α : Type) := List α

inductive CodecTag where
  | primary
  | alt
  deriving Repr

instance : BEq CodecTag where
  beq
    | .primary, .primary => true
    | .alt, .alt => true
    | _, _ => false

instance : Bikeshed2Lean.ValueIdentity CodecTag where
end IdDemo
"""
        checks = """
namespace IdDemo
#guard checkIdentity (BitVec.ofNat 128 7) (BitVec.ofNat 128 7) .fast ⟨"hi", rfl⟩ ⟨"hi", rfl⟩ ⟨[1, 2]⟩ ⟨[1, 2]⟩ == true
#guard fitsU128 (2^128 - 1) == true
#guard fitsU128 (2^128) == false
#guard toU128 42 == BitVec.ofNat 128 42
#guard (shiftLower ⟨[0x41, 0x62]⟩).data == [0x41, 0x62]
#guard (decodeOctets ⟨[0x41, 0x42]⟩).val == "AB"
#guard (encodeOctets ⟨"AB", rfl⟩).data == [0x41, 0x42]
#guard (copyOctets ⟨[0x41, 0x25, 0x42]⟩).data == [0x41, 0x42]
#guard hasHeader [0xEF, 0xBB, 0xBF, 0x41] == true
#guard hasHeader [0x41, 0x42] == false
#guard (copyFromRaw [0x41, 0x25, 0x42]).data == [0x41, 0x42]
#guard firstOctetLess ⟨[0x41, 0x42]⟩ ⟨[0x41, 0x43]⟩ 1 == true
#guard firstOctetLess ⟨[0x41, 0x43]⟩ ⟨[0x41, 0x42]⟩ 1 == false
#guard (wrapSingle ⟨[0x41]⟩).length == 1
#guard (decodeTiny ⟨[0x41, 0x42]⟩ (by decide)).val == "AB"
#guard (encodeTiny ⟨"AB", rfl⟩).data == [0x41, 0x42]
#guard countQueue "hi" == 0
#guard dispatchTag .alt .safe == false
#guard dispatchTag .alt .fast == true
#guard dispatchTag .primary .safe == true
theorem checkedId_eq (a : Nat) : checkedId a a (by simp) = a := rfl
theorem dite_isIdentical_generalize (cs : List Char) (i : Nat) :
    (if _h : Bikeshed2Lean.isIdentical cs[i]? (some 'a') then (1 : Nat) else 2) ≥ 1 := by
  simp only [Bikeshed2Lean.isIdentical]
  cases _h0 : cs[i]? with
  | none => simp
  | some c =>
    by_cases hc : c = 'a' <;> simp [hc]
end IdDemo
"""
        typecheck_lean(
            lean_code.replace("namespace IdDemo\n", preamble + "\nnamespace IdDemo\n", 1),
            checks=checks,
        )

    def test_identity_fails_lean_typecheck_on_list_prod_struct_mixed_and_list_assert(self) -> None:
        base_defs = """
<p>A <dfn export id="t-byte" lean-kind="type" lean-manual="UInt8">octet</dfn> is an 8-bit integer.</p>
<p>An <dfn export id="t-oseq" lean-kind="type" lean-manual="NegId.OctetSeq">octet sequence</dfn> is a sequence of [=octets=].</p>
<p>A <dfn export id="t-list" lean-kind="type" lean-manual="List">list</dfn> is a sequence.</p>
<p>A <dfn export id="t-pair" lean-kind="type" lean-manual="Prod">pair</dfn> is a tuple.</p>
<p>A <dfn export id="st-plain" lean-name="PlainRec">plain rec</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="plain rec" id="f-plain-n">count</dfn></dt>
  <dd>A nonnegative integer. It is initially 0.</dd>
</dl>
"""
        preamble = """
namespace NegId
structure OctetSeq where
  data : List UInt8
  deriving DecidableEq, Repr, Inhabited

instance : Bikeshed2Lean.ValueIdentity OctetSeq where

instance : Bikeshed2Lean.SeqLike OctetSeq UInt8 where
  toList := OctetSeq.data
  ofList := OctetSeq.mk
end NegId
"""
        cases: list[tuple[str, str, tuple[str, ...], tuple[str, ...]]] = [
            (
                "list-is",
                """
<div algorithm lean-params="(xs : List Nat) (ys : List Nat)" lean-ret="Bool">
<p>To <dfn export id="fn-bad">bad list is</dfn> given <var>xs</var> and <var>ys</var>:</p>
<ol><li>If <var>xs</var> is <var>ys</var>, then return true.</li><li>Return false.</li></ol>
</div>
""",
                ("ValueIdentity (List Nat)",),
                (),
            ),
            (
                "prod-is",
                """
<div algorithm lean-params="(p1 : Nat × Nat) (p2 : Nat × Nat)" lean-ret="Bool">
<p>To <dfn export id="fn-bad">bad prod is</dfn> given <var>p1</var> and <var>p2</var>:</p>
<ol><li>If <var>p1</var> is <var>p2</var>, then return true.</li><li>Return false.</li></ol>
</div>
""",
                ("ValueIdentity (Nat × Nat)",),
                (),
            ),
            (
                "struct-is",
                """
<div algorithm>
<p>To <dfn export id="fn-bad">bad struct is</dfn> given a [=plain rec=] <var>r1</var> and a [=plain rec=] <var>r2</var>:</p>
<ol><li>If <var>r1</var> is <var>r2</var>, then return true.</li><li>Return false.</li></ol>
</div>
""",
                ("ValueIdentity PlainRec",),
                (),
            ),
            (
                "mixed-seqlike-list-is",
                """
<div algorithm lean-params="(seq : OctetSeq) (raw : List UInt8)" lean-ret="Bool">
<p>To <dfn export id="fn-bad">bad mixed is</dfn> given <var>seq</var> and <var>raw</var>:</p>
<ol><li>If <var>seq</var> is <var>raw</var>, then return true.</li><li>Return false.</li></ol>
</div>
""",
                ("List UInt8", "OctetSeq"),
                (),
            ),
            (
                "list-assert-is",
                """
<div algorithm lean-params="(xs : List Nat) (ys : List Nat)" lean-ret="Nat">
<p>To <dfn export id="fn-bad">bad list assert</dfn> given <var>xs</var> and <var>ys</var>:</p>
<ol><li>Assert: <var>xs</var> is <var>ys</var>.</li><li>Return 0.</li></ol>
</div>
""",
                ("ValueIdentity (List Nat)",),
                ("(_precondition : Bikeshed2Lean.isIdentical (xs) (ys) = true := by b2l_assert)",),
            ),
            (
                "sm-dd-list-assert-is",
                """
<ul lean-name="SmErr"><li><dfn export id="err-sm">sm-err</dfn></li></ul>
<p>The <dfn export id="c-cur" lean-kind="const" lean-manual="c">c</dfn> is the current code point.</p>
<div algorithm="bad-sm-dd" lean-kind="state-machine" lean-name="badSmDd" lean-state-type="BadSmState" lean-params="(input : String) (xs : List Nat) (ys : List Nat)">
<p>The <dfn export id="fn-bad-sm-dd">bad sm dd</dfn> takes <var>input</var>, <var>xs</var>, and <var>ys</var>:</p>
<ol>
  <li>Let <var>state</var> be [=start state=].</li>
  <li>
    <p>Keep running the following state machine by switching on <var>state</var>:</p>
    <p class="note">Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: start state = 1.</p>
    <dl class="switch">
      <dt><dfn id="st-dd-start">start state</dfn></dt>
      <dd>
        <ol>
          <li>Assert: <var>xs</var> is <var>ys</var>.</li>
          <li>If [=c=] is the EOF code point, then return.</li>
          <li>Otherwise, [=sm-err=] validation error.</li>
        </ol>
      </dd>
    </dl>
  </li>
</ol>
</div>
""",
                ("ValueIdentity (List Nat)",),
                ("def badSmDdWith_stateAssert", "Bikeshed2Lean.isIdentical (xs) (ys) = true"),
            ),
            (
                "sm-ol-list-assert-is",
                """
<ul lean-name="SmErr"><li><dfn export id="err-sm">sm-err</dfn></li></ul>
<p>The <dfn export id="c-cur" lean-kind="const" lean-manual="c">c</dfn> is the current code point.</p>
<div algorithm="bad-sm-ol" lean-kind="state-machine" lean-name="badSmOl" lean-state-type="BadSmState" lean-params="(input : String) (xs : List Nat) (ys : List Nat)">
<p>The <dfn export id="fn-bad-sm-ol">bad sm ol</dfn> takes <var>input</var>, <var>xs</var>, and <var>ys</var>:</p>
<ol>
  <li>Assert: <var>xs</var> is <var>ys</var>.</li>
  <li>Let <var>state</var> be [=start state=].</li>
  <li>
    <p>Keep running the following state machine by switching on <var>state</var>:</p>
    <p class="note">Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: start state = 1.</p>
    <dl class="switch">
      <dt><dfn id="st-ol-start">start state</dfn></dt>
      <dd>
        <ol>
          <li>If [=c=] is the EOF code point, then return.</li>
          <li>Otherwise, [=sm-err=] validation error.</li>
        </ol>
      </dd>
    </dl>
  </li>
</ol>
</div>
""",
                ("ValueIdentity (List Nat)",),
                ("def badSmOlWith_initPre", "Bikeshed2Lean.isIdentical (xs) (ys) = true"),
            ),
        ]
        for label, algo_html, expected, expected_code in cases:
            with self.subTest(case=label):
                bs_source = make_spec(
                    f'<section id="s-neg" lean><h2>Neg</h2>{base_defs}{algo_html}</section>',
                    shortname=f"neg-{label}",
                    extra_meta="Lean-Namespace: NegId\n",
                )
                lean_code, _, _ = compile_spec_text(bs_source, source_name=f"neg-{label}.bs")
                self.assertNotIn("let _ := Bikeshed2Lean.isIdentical", lean_code)
                for snippet in expected_code:
                    self.assertIn(snippet, lean_code)
                full = lean_code.replace("namespace NegId\n", preamble + "\nnamespace NegId\n", 1)
                self._assert_lean_fails(full, expected_substrs=expected)

    def test_equality_succeeds_on_list_itemwise_custom_coarser_beq_and_fails_on_plain_struct(self) -> None:
        bs_source = make_spec(
            """
<p>A data type has an <dfn export id="op-equality" lean-kind="algorithm" lean-manual="EqDemo.isEqual">equality</dfn>.</p>
<p>A value <var>a</var> <dfn export id="op-equals" lt="equal|equals" lean-kind="algorithm" lean-manual="EqDemo.isEqual">equals</dfn> a value <var>b</var>.</p>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="t-list" lean-kind="type" lean-manual="List">list</dfn> is a list.</p>
<p>A struct's <dfn export for=struct id="op-itemwise" lean-ignore>itemwise equality</dfn> compares fields.</p>

<section id="s-item-unopted">
<h2>Standalone Item Equality</h2>
<p lean>An <dfn export id="st-item" lean-name="ItemRec">item rec</dfn> is a struct. It has the following items:</p>
<dl lean>
  <dt><dfn export for="item rec" id="f-item-k">key</dfn></dt>
  <dd>A [=string=]. It is initially the empty string.</dd>
  <dt><dfn export for="item rec" id="f-item-n">count</dfn></dt>
  <dd>A nonnegative integer. It is initially 0.</dd>
</dl>
<p lean>An [=item rec=]'s [=equality=] is <a for=struct>itemwise equality</a>.</p>
</section>

<section id="s-eq" lean>
<h2>Equality Forms</h2>

<p>An <dfn export id="st-outer" lean-name="OuterRec">outer rec</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="outer rec" id="f-outer-item">item</dfn></dt>
  <dd>An [=item rec=]. It is initially a new [=item rec=].</dd>
</dl>
<p>An [=outer rec=]'s [=equality=] is <a for=struct>itemwise equality</a>.</p>

<p>An <dfn export id="st-alias" lean-name="AliasRec" lean-deriving="DecidableEq, Repr, Inhabited">alias rec</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="alias rec" id="f-alias-key">key</dfn></dt>
  <dd>A [=string=]. It is initially the empty string.</dd>
  <dt><dfn export for="alias rec" id="f-alias-note">note</dfn></dt>
  <dd>A [=string=]. It is initially the empty string.</dd>
</dl>
<p>An [=alias rec=]'s [=equality=], given [=alias rec=]s <var>A</var> and <var>B</var>, returns true if <var>A</var> <a for="alias rec">equals</a> <var>B</var>; otherwise false.</p>

<p>A <dfn export id="st-step" lean-name="StepRec">step rec</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="step rec" id="f-step-tag">tag</dfn></dt>
  <dd>A [=string=]. It is initially the empty string.</dd>
</dl>

<div algorithm="step rec equality">
<p>A [=step rec=]'s [=equality=], given [=step rec=]s <var>a</var> and <var>b</var>, runs these steps:</p>
<ol>
  <li>If <var>a</var>'s [=step rec/tag=] is <var>b</var>'s [=step rec/tag=], then return true.</li>
  <li>Return false.</li>
</ol>
</div>

<p>A <dfn export id="st-plain" lean-name="PlainRec">plain rec</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="plain rec" id="f-plain-id">ident</dfn></dt>
  <dd>A nonnegative integer. It is initially 0.</dd>
</dl>

<div algorithm lean-params="(xs : List Nat) (ys : List Nat) (i1 : ItemRec) (i2 : ItemRec) (o1 : OuterRec) (o2 : OuterRec) (a1 : AliasRec) (a2 : AliasRec) (s1 : StepRec) (s2 : StepRec)" lean-ret="Bool">
<p>To <dfn export id="fn-all-eq">check all equal</dfn> given <var>xs</var>, <var>ys</var>, <var>i1</var>, <var>i2</var>, <var>o1</var>, <var>o2</var>, <var>a1</var>, <var>a2</var>, <var>s1</var>, and <var>s2</var>:</p>
<ol>
  <li>If <var>xs</var> <a for=/>equals</a> <var>ys</var> and <var>i1</var> <a for=/>equals</a> <var>i2</var> and <var>o1</var> <a for=/>equals</a> <var>o2</var> and <var>a1</var> <a for=/>equals</a> <var>a2</var> and <var>s1</var> <a for=/>equals</a> <var>s2</var>, then return true.</li>
  <li>Return false.</li>
</ol>
</div>

<div algorithm>
<p>To determine whether an [=alias rec=] <var>A</var> <dfn export for="alias rec" id="fn-alias-equals" lt=equal>equals</dfn> an [=alias rec=] <var>B</var>, with an optional boolean <dfn export for="alias rec/equals"><var>strict note</var></dfn> with default false, run these steps:</p>
<ol>
  <li>If <var>strict note</var> is true and <var>A</var>'s [=alias rec/note=] is not <var>B</var>'s [=alias rec/note=], then return false.</li>
  <li>Return true if <var>A</var>'s [=alias rec/key=] is <var>B</var>'s [=alias rec/key=]; otherwise false.</li>
</ol>
</div>
</section>
""",
            shortname="eq-demo",
            extra_meta="Lean-Namespace: EqDemo\n",
        )
        lean_code, _, html = compile_spec_text(bs_source, source_name="eq-demo.bs")
        # Verify default struct deriving omits DecidableEq while explicit lean-deriving is honored.
        self.assertIn("structure ItemRec where", lean_code)
        self.assertIn("structure PlainRec where\n  ident : Nat := 0\n  deriving Repr, Inhabited", lean_code)
        self.assertIn("structure AliasRec where\n  key : String := \"\"\n  note : String := \"\"\n  deriving DecidableEq, Repr, Inhabited", lean_code)
        # Verify `<p lean>` emitted zero `data-lean-*` on `<p>` in published HTML.
        self.assertNotIn("<p data-lean", html)
        # Verify BEq instances generated and deferred cleanly after `equals` helper.
        self.assertIn("instance : BEq ItemRec where\n  beq left right := (left.key == right.key) && (left.count == right.count)", lean_code)
        self.assertIn("instance : BEq OuterRec where\n  beq left right := (left.item == right.item)", lean_code)
        self.assertIn("instance : BEq AliasRec where\n  beq left right := aliasRecEqual left right", lean_code)
        self.assertIn("instance : BEq StepRec where\n  beq := stepRecEquality", lean_code)
        self.assertLess(lean_code.index("def aliasRecEqual "), lean_code.index("instance : BEq AliasRec where"))
        self.assertLess(lean_code.index("instance : BEq AliasRec where"), lean_code.index("def checkAllEqual "))

        checks = """
namespace EqDemo
#guard checkAllEqual [1, 2] [1, 2] ⟨"k", 1⟩ ⟨"k", 1⟩ ⟨⟨"k", 1⟩⟩ ⟨⟨"k", 1⟩⟩ ⟨"x", "n1"⟩ ⟨"x", "n2"⟩ ⟨"t"⟩ ⟨"t"⟩ == true
-- Coarser custom BEq overrides DecidableEq: equal under `==` even though `≠` propositionally!
#guard (({ key := "x", note := "n1" } : AliasRec) == ({ key := "x", note := "n2" } : AliasRec)) == true
example : ({ key := "x", note := "n1" } : AliasRec) ≠ ({ key := "x", note := "n2" } : AliasRec) := by decide
end EqDemo
"""
        typecheck_lean(lean_code, checks=checks)

        # Negative test: `equals` on a plain struct without `equality` MUST fail Lean typechecking.
        neg_bs_source = make_spec(
            """
<section id="s-neg-eq" lean>
<h2>Plain Struct Equals</h2>
<p>A value <var>a</var> <dfn export id="op-neg-eq" lt="equal|equals" lean-kind="algorithm" lean-manual="NegEq.isEqual">equals</dfn> a value <var>b</var>.</p>
<p>A <dfn export id="st-plain" lean-name="PlainRec">plain rec</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="plain rec" id="f-plain-id">ident</dfn></dt>
  <dd>A nonnegative integer. It is initially 0.</dd>
</dl>
<div algorithm>
<p>To <dfn export id="fn-bad-eq">bad struct eq</dfn> given a [=plain rec=] <var>p1</var> and a [=plain rec=] <var>p2</var>, run these steps. They return a boolean.</p>
<ol>
  <li>If <var>p1</var> <a for=/>equals</a> <var>p2</var>, then return true.</li>
  <li>Return false.</li>
</ol>
</div>
</section>
""",
            shortname="neg-eq",
            extra_meta="Lean-Namespace: NegEq\n",
        )
        neg_lean, _, _ = compile_spec_text(neg_bs_source, source_name="neg-eq.bs")
        self._assert_lean_fails(neg_lean, expected_substrs=("BEq PlainRec",))


class TestPass33AliasingAndContainerHelpers(unittest.TestCase):
    """Pass 33: `Lean-Aliasing` contract enforcement, value-returning `mut-self`, indexed `remove_all`, and list helpers."""

    def test_aliasing_metadata_note_and_cross_spec_validation(self) -> None:
        base_body = "<section lean><h2>Demo</h2><p>The <dfn export id='c-one'>unit count</dfn> is 1.</p></section>\n"

        # Missing Lean-Aliasing fails closed.
        with self.assertRaises(CompileError) as error_context:
            compile_spec_text(make_spec(base_body, extra_meta="Lean-Namespace: AliasNeg\n", aliasing=None))
        self.assertIn("Missing required 'Lean-Aliasing'", str(error_context.exception))

        # alias-via-store (spec-level and algorithm-level) fails closed.
        with self.assertRaises(CompileError) as error_context:
            compile_spec_text(make_spec(base_body, extra_meta="Lean-Namespace: AliasNeg\n", aliasing="alias-via-store"))
        self.assertIn("not yet implemented", str(error_context.exception))

        per_algo_store = (
            "<section lean><h2>Demo</h2>"
            "<div algorithm lean-aliasing='alias-via-store' lean-ret='Nat'>"
            "<p>To <dfn export id='op-st'>read one</dfn>:</p><ol><li>Return 1.</li></ol></div></section>\n"
        )
        with self.assertRaises(CompileError) as error_context:
            compile_spec_text(make_spec(per_algo_store, extra_meta="Lean-Namespace: AliasNeg\n"))
        self.assertIn("not yet implemented", str(error_context.exception))

        # no-aliasing rejects missing, ignored, heading-ignored, informative, empty-text, and valued lean-aliasing-note.
        bad_notes = [
            ("", "lean-aliasing-note"),
            ("<p lean-ignore lean-aliasing-note>Ignored note.</p>\n", "lean-aliasing-note"),
            ("<h2 lean-ignore>Skip</h2>\n<p lean-aliasing-note>Under ignored heading.</p>\n", "lean-aliasing-note"),
            ("<p class='note' lean-aliasing-note>Informative only.</p>\n", "lean-aliasing-note"),
            ("<p lean-aliasing-note>   </p>\n", "lean-aliasing-note"),
            ("<p lean-aliasing-note='yes'>Has value.</p>\n", "boolean attribute and takes no value"),
        ]
        for note_html, expected in bad_notes:
            bs_source = make_spec(
                note_html + base_body,
                extra_meta="Lean-Namespace: AliasNeg\n",
                aliasing="no-aliasing",
                include_aliasing_note=False,
            )
            with self.assertRaises(CompileError, msg=f"Expected failure for {note_html!r}") as error_context:
                compile_spec_text(bs_source)
            self.assertIn(expected, str(error_context.exception))

        # Valid lean-aliasing-note is stripped from HTML and does not opt in contained <dfn>s.
        ok_bs_source = make_spec(
            "<p lean-aliasing-note>Values never alias <dfn id='plain-term'>plain term</dfn>.</p>\n" + base_body,
            extra_meta="Lean-Namespace: AliasOk\n",
            aliasing="no-aliasing",
            include_aliasing_note=False,
        )
        _, ok_manifest, ok_html = compile_spec_text(ok_bs_source)
        self.assertEqual(ok_manifest["aliasing"], "no-aliasing")
        self.assertNotIn("plain-term", ok_manifest["symbols"])
        self.assertNotIn("aliasing-note", ok_html)

        # lean-aliasing="both" rejected outside explicit-in-place-algorithms.
        bad_both = (
            "<section lean><h2>Demo</h2>"
            "<div algorithm lean-aliasing='both' lean-ret='Nat'>"
            "<p>To <dfn export id='op-b'>get one</dfn>:</p><ol><li>Return 1.</li></ol></div></section>\n"
        )
        with self.assertRaises(CompileError) as error_context:
            compile_spec_text(make_spec(bad_both, extra_meta="Lean-Namespace: AliasNeg\n"))
        self.assertIn('lean-aliasing="both"', str(error_context.exception))

        # Cross-spec import rejecting alias-via-store at manifest level and symbol level.
        with tempfile.TemporaryDirectory(prefix="b2l_alias_imp_") as temp_dir:
            for fname, payload in [
                (
                    "store-mod.lean-manifest.json",
                    {"schema_version": 1, "spec": "storemod", "aliasing": "alias-via-store", "base_urls": [], "symbols": {}},
                ),
                (
                    "store-sym.lean-manifest.json",
                    {
                        "schema_version": 1,
                        "spec": "storesym",
                        "aliasing": "explicit-in-place-algorithms",
                        "base_urls": [],
                        "symbols": {
                            "op-x": {
                                "spec": "storesym",
                                "id": "op-x",
                                "lean_name": "StoreSym.opX",
                                "kind": "algorithm",
                                "aliasing": "alias-via-store",
                            }
                        },
                    },
                ),
            ]:
                manifest_path = Path(temp_dir) / fname
                manifest_path.write_text(json.dumps(payload), encoding="utf-8")
                with self.assertRaises(CompileError, msg=f"Expected rejection for {fname}") as error_context:
                    compile_spec_text(ok_bs_source, import_manifests=[manifest_path])
                self.assertIn("alias-via-store", str(error_context.exception))

    def test_explicit_in_place_algorithms_enforcement(self) -> None:
        header = (
            "<section lean><h2>Core</h2>"
            "<p>A <dfn export id='t-list' lean-kind='type' lean-manual='List'>bag</dfn> is a list.</p>"
            "<p>A <dfn export id='t-pos' lean-kind='type' lean-manual='Nat'>cursor</dfn> is a position variable.</p>"
        )
        for body, expected in [
            (
                header
                + "<div algorithm><p>To <dfn export id='op-no-eff' lean-params='{α : Type} (xs : List α) (x : α)'>add item</dfn>:</p>"
                "<ol><li>Append <var>x</var> to <var>xs</var>.</li></ol></div></section>",
                "without declaring",
            ),
            (
                header
                + "<div algorithm><p>To <dfn export id='op-pos-no-eff' lean-params='(input : String) (pos : Nat)'>bump</dfn>:</p>"
                "<ol><li>Increase <var>pos</var> by 1.</li></ol></div></section>",
                "without declaring",
            ),
            (
                header
                + "<div algorithm lean-effect='mut-self'><p>To <dfn export id='op-no-both' lean-params='{α : Type} (xs : List α) (x : α)'>add item</dfn>:</p>"
                "<ol><li>Append <var>x</var> to <var>xs</var>.</li></ol></div></section>",
                'lean-aliasing="both"',
            ),
        ]:
            bs_source = make_spec(body, extra_meta="Lean-Namespace: ExplNeg\n", aliasing="explicit-in-place-algorithms")
            with self.assertRaises(CompileError) as error_context:
                compile_spec_text(bs_source)
            self.assertIn(expected, str(error_context.exception))

    def test_value_returning_mut_self_indexed_remove_and_resolved_list_helpers(self) -> None:
        core_bs_source = make_spec(
            """
<section lean lean-aliasing="both">
<h2>Core Containers</h2>
<p>A <dfn export id="t-bag" lean-kind="type" lean-manual="List">bag</dfn> is a list.</p>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">text</dfn> holds characters.</p>
<p>A <dfn export id="t-num" lean-kind="type" lean-manual="Nat">count</dfn> is a natural number.</p>
<p>An <dfn export id="t-byte" lean-kind="type" lean-manual="UInt8">octet</dfn> is an 8-bit integer.</p>
<p>An <dfn export id="t-oseq" lean-kind="type" lean-manual="SeqDemo.OctetBuf">octet buf</dfn> is a sequence of [=octets=].</p>

<ul lean-name="DemoErr">
  <li><dfn export id="e-empty">empty-err</dfn></li>
</ul>

<div algorithm lean-effect="mut-self">
<p>To <dfn export for="bag" id="bag-push" lean-name="bagPush" lean-params="{α : Type} (xs : List α) (item : α)">append</dfn> an item <var>item</var> to a [=bag=] <var>xs</var>:</p>
<ol>
  <li>Append <var>item</var> to <var>xs</var>.</li>
</ol>
</div>

<div algorithm lean-effect="mut-self">
<p>To <dfn export for="bag" id="bag-front" lean-name="bagFront" lean-params="{α : Type} (xs : List α) (item : α)">prepend</dfn> an item <var>item</var> to a [=bag=] <var>xs</var>:</p>
<ol>
  <li>Prepend <var>item</var> to <var>xs</var>.</li>
</ol>
</div>

<div algorithm lean-effect="mut-self">
<p>To <dfn export for="bag" id="bag-drop" lean-name="bagDrop" lean-params="{α : Type} (xs : List α) (cond : Nat → α → Bool)">remove</dfn> matching items from a [=bag=] <var>xs</var>, run these steps. They return a boolean.</p>
<ol>
  <li>Let <var>before</var> be <var>xs</var>'s length.</li>
  <li>Remove all items from <var>xs</var> that match <var>cond</var>.</li>
  <li>If <var>xs</var>'s length is less than <var>before</var>, then return true.</li>
  <li>Return false.</li>
</ol>
</div>

<div algorithm lean-effect="mut-self">
<p>To <dfn export id="bag-pop-last" lean-name="bagPopLast" lean-params="{α : Type} (xs : List α)">trim tail</dfn> of a [=bag=] <var>xs</var>:</p>
<ol>
  <li>[=bag/Remove=] <var>xs</var>'s last item, if any.</li>
</ol>
</div>

<div algorithm lean-effect="mut-self">
<p>To <dfn export id="uniq-add" lean-name="uniqAdd" lean-params="{α : Type} [BEq α] (set : List α) (item : α)">insert unique</dfn> an item <var>item</var> into <var>set</var>:</p>
<ol>
  <li>If <var>set</var> contains <var>item</var>, then return.</li>
  <li>[=bag/Append=] <var>item</var> to <var>set</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="bag-copy-head" lean-name="bagCopyHead" lean-params="{α : Type} (xs : List α) (x : α)" lean-ret="List α">fresh single</dfn> for <var>xs</var> and <var>x</var>:</p>
<ol>
  <li>Let <var>copy</var> be a new [=bag=] of the same kind as <var>xs</var>.</li>
  <li>[=bag/Append=] <var>x</var> to <var>copy</var>.</li>
  <li>Return <var>copy</var>.</li>
</ol>
</div>

<div algorithm lean-effect="parse" lean-params="(input : String) (xs : List String)" lean-ret="List String">
<p>To <dfn export id="parse-edit" lean-name="parseEdit">parse edit</dfn>:</p>
<ol>
  <li>If <var>input</var> is the empty string, then [=empty-err=] validation error and return failure.</li>
  <li>[=bag/Append=] <var>input</var> to <var>xs</var>.</li>
  <li>[=bag/Prepend=] "<code>head</code>" to <var>xs</var>.</li>
  <li>[=bag/Remove=] the last item from <var>xs</var>.</li>
  <li>Return <var>xs</var>.</li>
</ol>
</div>

<div algorithm lean-effect="parse" lean-params="(input : String) (buf : OctetBuf)" lean-ret="OctetBuf">
<p>To <dfn export id="parse-edit-buf" lean-name="parseEditBuf">parse edit buf</dfn>:</p>
<ol>
  <li>If <var>input</var> is the empty string, then [=empty-err=] validation error and return failure.</li>
  <li>[=bag/Append=] 0x41 to <var>buf</var>.</li>
  <li>Return <var>buf</var>.</li>
</ol>
</div>

<p>A <dfn export id="sum-trail" lean-name="TrailVal">trail</dfn> is one of the following:</p>
<ul>
  <li>a <dfn export for="trail" id="sum-trail-raw">raw trail</dfn> (a string)</li>
  <li>a list of strings</li>
</ul>
<p>A <dfn export id="st-carrier" lean-name="Carrier">carrier</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="carrier" id="f-trail" lean-type="TrailVal">trail</dfn></dt>
  <dd>A [=trail=], initially an empty list.</dd>
  <dt><dfn export for="carrier" id="f-tags" lean-type="List String">tags</dfn></dt>
  <dd>A list of strings, initially empty.</dd>
</dl>
<p>A [=carrier=] <var>carrier</var> <dfn export for="carrier" id="p-has-raw" lean-name="Carrier.hasRaw">has a raw trail</dfn> if <var>carrier</var>'s [=carrier/trail=] is a [=raw trail=].</p>
<p class="invariant" id="inv-carrier-trail">Given <var>c</var> (a [=carrier=]), <var>c</var>'s [=carrier/trail=] is not a [=raw trail=].</p>

<div algorithm="run-carrier" lean-kind="state-machine" lean-name="runCarrier" lean-state-type="CarrierState">
<p>The <dfn export id="sm-carrier">carrier machine</dfn> takes a string <var>input</var>, an optional [=carrier=] <var>carrier</var>, and an optional state override <var>state override</var>:</p>
<ol>
  <li>If <var>carrier</var> is not given:
    <ol>
      <li>Set <var>carrier</var> to a new [=carrier=].</li>
    </ol>
  </li>
  <li>Let <var>state</var> be <var>state override</var> if given, or [=start state=] otherwise.</li>
  <li>
    <p>Keep running the following state machine by switching on <var>state</var>:</p>
    <p class="note">Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: start state = 1.</p>
    <dl class="switch">
      <dt><dfn id="st-start">start state</dfn></dt>
      <dd>
        <ol>
          <li>If <var>carrier</var> does not [=carrier/has a raw trail=], then [=bag/append=] "<code>seg</code>" to <var>carrier</var>'s [=carrier/trail=].</li>
          <li>[=bag/Append=] "<code>tag</code>" to <var>carrier</var>'s [=carrier/tags=].</li>
          <li>[=empty-err=] error.</li>
          <li>Return.</li>
        </ol>
      </dd>
    </dl>
  </li>
  <li>Return <var>carrier</var>.</li>
</ol>
</div>
</section>
""",
            shortname="seq-demo",
            extra_meta="Lean-Namespace: SeqDemo\n",
            aliasing="explicit-in-place-algorithms",
        )
        lean_code, manifest, _ = compile_spec_text(core_bs_source, source_name="seq-demo.bs")
        self.assertEqual(manifest["aliasing"], "explicit-in-place-algorithms")
        self.assertNotIn("aliasing", manifest["symbols"]["t-bag"])
        self.assertEqual(manifest["symbols"]["bag-drop"]["aliasing"], "both")
        self.assertEqual(manifest["symbols"]["bag-drop"]["return_type"], "Bool × (List α)")
        self.assertIn("def bagDrop {α : Type} (xs : List α) (cond : Nat → α → Bool) : Bool × (List α) :=", lean_code)
        self.assertIn("Bikeshed2Lean.filterIdx (fun idx item => !(cond idx item)) xs", lean_code)
        self.assertIn("(bagDrop xs (fun idx _ => idx == xs.length - 1)).2", lean_code)
        self.assertIn("(bagPush xs (input))", lean_code)
        self.assertIn('(bagFront xs ("head"))', lean_code)
        self.assertIn("(bagDrop xs (fun idx _ => idx == xs.length - 1)).2", lean_code)
        self.assertIn("Bikeshed2Lean.SeqLike.push buf (0x41)", lean_code)
        self.assertIn('(bagPush items ("seg"))', lean_code)
        self.assertIn('(bagPush env.carrier.tags ("tag"))', lean_code)

        preamble = """
namespace SeqDemo
structure OctetBuf where
  toList : List UInt8
  deriving DecidableEq, Repr, Inhabited

instance : Bikeshed2Lean.SeqLike OctetBuf UInt8 where
  toList := OctetBuf.toList
  ofList := OctetBuf.mk
end SeqDemo
"""
        checks = """
namespace SeqDemo
#guard bagDrop [10, 20, 30] (fun i _ => i == 1) == (true, [10, 30])
#guard bagDrop [10, 20, 30] (fun _ x => x == 99) == (false, [10, 20, 30])
#guard bagPopLast [1, 2, 3] == [1, 2]
#guard uniqAdd [1, 2] 2 == [1, 2]
#guard uniqAdd [1, 2] 3 == [1, 2, 3]
#guard bagCopyHead [1, 2] 9 == [9]
#guard (parseEdit "tail" ["mid"]).value == some ["head", "mid"]
#guard (parseEditBuf "x" ⟨[]⟩).value.map OctetBuf.toList == some [0x41]
example (xs : List Nat) : (bagDrop xs (fun i _ => i == xs.length - 1)).2 = xs.dropLast := by
  simp only [bagDrop, Bikeshed2Lean.filterIdx_dropLast]
  split <;> rfl
example (p : Nat → Bool) (xs : List Nat) : Bikeshed2Lean.filterIdx (fun _ x => p x) xs = xs.filter p := by
  simp
end SeqDemo
"""
        typecheck_lean(
            lean_code.replace("namespace SeqDemo\n", preamble + "\nnamespace SeqDemo\n", 1),
            checks=checks,
        )


class TestPass39IdRunDoPureCodegen(unittest.TestCase):
    """Pass 39: pure imperative algorithms compile via `Id.run do` without CPS tail duplication."""

    def test_id_run_do_multi_if_decoder_zero_tail_duplication_and_rfl_reduction(self) -> None:
        bs_source = make_spec(
            """
<section id="frame-codec" lean>
<h2>Frame Codec</h2>

<p>A <dfn export id="t-out" lean-kind="type" lean-name="FrameOut">frame output</dfn> is an outcome value.</p>
<p>A <dfn export id="c-err" lean-kind="const" lean-name="FrameOut.err" lean-manual="FrameOut.err">fault</dfn>.</p>
<p>A <dfn export id="c-done" lean-kind="const" lean-name="FrameOut.done" lean-manual="FrameOut.done">finished</dfn>.</p>
<p>A <dfn export id="c-cont" lean-kind="const" lean-name="FrameOut.cont" lean-manual="FrameOut.cont">continue</dfn>.</p>
<p>An <dfn export id="c-eof" lean-kind="const" lean-name="none" lean-manual="none">end-of-stream</dfn>.</p>

<h3 id="frame-decoder" dfn algorithm export lean-name="frameDecoder" lean-state-type="FrameState" lean-params="(state : FrameState) (byte : Option UInt8)" lean-ret="FrameOut × FrameState">Frame decoder</h3>

<p>A [=frame decoder=] has an associated:</p>
<dl lean-kind="struct" lean-name="FrameState">
  <dt><dfn id="fs-accum">accum</dfn></dt>
  <dt><dfn id="fs-seen">seen</dfn></dt>
  <dt><dfn id="fs-needed">needed</dfn></dt>
  <dd>Each a nonnegative integer, initially 0.</dd>
  <dt><dfn id="fs-lower">lower bound</dfn></dt>
  <dd>A byte, initially 0x80.</dd>
  <dt><dfn id="fs-upper">upper bound</dfn></dt>
  <dd>A byte, initially 0xBF.</dd>
</dl>

<p>A [=frame decoder=]'s handler, given a <var>byte</var>, runs these steps:</p>
<ol>
  <li>If <var>byte</var> is [=end-of-stream=] and [=needed=] is not 0, then set [=needed=] to 0 and return [=fault=].</li>
  <li>If <var>byte</var> is [=end-of-stream=], then return [=finished=].</li>
  <li>If [=needed=] is 0, then:
    <ol>
      <li>If <var>byte</var> is in the range 0x00 to 0x7F, inclusive, then return <var>byte</var>.</li>
      <li>Otherwise, if <var>byte</var> is in the range 0xE0 to 0xEF, inclusive:
        <ol>
          <li>If <var>byte</var> is 0xE0, then set [=lower bound=] to 0xA0.</li>
          <li>If <var>byte</var> is 0xED, then set [=upper bound=] to 0x9F.</li>
          <li>Set [=needed=] to 2.</li>
          <li>Set [=accum=] to <var>byte</var> &amp; 0xF.</li>
        </ol>
      </li>
      <li>Otherwise, if <var>byte</var> is in the range 0xF0 to 0xF4, inclusive:
        <ol>
          <li>If <var>byte</var> is 0xF0, then set [=lower bound=] to 0x90.</li>
          <li>If <var>byte</var> is 0xF4, then set [=upper bound=] to 0x8F.</li>
          <li>Set [=needed=] to 3.</li>
          <li>Set [=accum=] to <var>byte</var> &amp; 0x7.</li>
        </ol>
      </li>
      <li>Otherwise, return [=fault=].</li>
      <li>Return [=continue=].</li>
    </ol>
  </li>
  <li>If <var>byte</var> is not in the range [=lower bound=] to [=upper bound=], inclusive:
    <ol>
      <li>Set [=accum=] to 0 and set [=needed=] to 0.</li>
      <li>Set [=seen=] to 0.</li>
      <li>Set [=lower bound=] to 0x80 and set [=upper bound=] to 0xBF.</li>
      <li>Return [=fault=].</li>
    </ol>
  </li>
  <li>Set [=lower bound=] to 0x80 and set [=upper bound=] to 0xBF.</li>
  <li>Set [=accum=] to ([=accum=] &lt;&lt; 6) | (<var>byte</var> &amp; 0x3F).</li>
  <li>Increase [=seen=] by 1.</li>
  <li>If [=seen=] is not [=needed=], then return [=continue=].</li>
  <li>Let <var>val</var> be [=accum=].</li>
  <li>Set [=accum=] to 0 and set [=needed=] to 0.</li>
  <li>Set [=seen=] to 0.</li>
  <li>Return <var>val</var>.</li>
</ol>
</section>
""",
            shortname="frame-codec",
            extra_meta="Lean-Namespace: FrameCodec\n",
        )
        lean_code, _, _ = compile_spec_text(bs_source, source_name="frame-codec.bs")
        self.assertIn("def frameDecoder (state : FrameState) (byte : Option UInt8) : FrameOut × FrameState := Id.run do", lean_code)
        self.assertIn("let mut state := state", lean_code)
        self.assertIn("else if (0xE0 ≤ byte && byte ≤ 0xEF) then", lean_code)
        self.assertIn("else if (0xF0 ≤ byte && byte ≤ 0xF4) then", lean_code)
        # Zero CPS tail duplication: each shared trailing state update appears exactly once.
        self.assertEqual(lean_code.count("state := { state with needed := 2 }"), 1)
        self.assertEqual(lean_code.count("state := { state with needed := 3 }"), 1)
        self.assertEqual(lean_code.count("return (FrameOut.cont, state)"), 2)

        preamble = """
namespace FrameCodec
inductive FrameOut where
  | err
  | done
  | cont
  | val (n : Nat)
  deriving DecidableEq, Repr, Inhabited

instance : Coe UInt8 FrameOut := ⟨fun b => .val b.toNat⟩
instance : Coe Nat FrameOut := ⟨FrameOut.val⟩
end FrameCodec
"""
        checks = """
namespace FrameCodec
example : (frameDecoder {} (some 0x41)).1 = .val 0x41 := rfl
example :
    let (r1, s1) := frameDecoder {} (some 0xE0)
    let (r2, s2) := frameDecoder s1 (some 0xA0)
    let (r3, s3) := frameDecoder s2 (some 0x80)
    (r1, r2, r3, s3.needed) = (.cont, .cont, .val 0x800, 0) := rfl
example :
    let (_, s1) := frameDecoder {} (some 0xE0)
    (frameDecoder s1 (some 0x80)).1 = .err := by decide
example :
    let (_, s1) := frameDecoder {} (some 0xED)
    (frameDecoder s1 (some 0xA0)).1 = .err := rfl
example : (frameDecoder { needed := 2 } none) = (.err, { needed := 0 }) := rfl
example : (frameDecoder {} none) = (.done, {}) := rfl
end FrameCodec
"""
        typecheck_lean(
            lean_code.replace("namespace FrameCodec\n", preamble + "\nnamespace FrameCodec\n", 1),
            checks=checks,
        )

    def test_id_run_do_native_for_loops_plain_fast_paths_and_keyword_mut_param(self) -> None:
        bs_source = make_spec(
            """
<section id="do-loops" lean>
<h2>Do Loops and Plain Fast Paths</h2>

<p>A <dfn export id="t-item" lean-kind="struct" lean-name="BoxItem">box item</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="box item" id="f-val">count</dfn></dt>
  <dd>A nonnegative integer, initially 0.</dd>
</dl>

<div algorithm lean-name="doubleCount" lean-params="(n : Nat)" lean-ret="Nat">
<p>To <dfn export id="op-double">double count</dfn> given a number <var>n</var>:</p>
<ol>
  <li>Let <var>out</var> be <var>n</var> + <var>n</var>.</li>
  <li>Return <var>out</var>.</li>
</ol>
</div>

<div algorithm lean-name="BoxItem.bump" lean-effect="mut-self" lean-params="(rec : BoxItem)">
<p>To <dfn export id="op-bump">bump</dfn> a [=box item=] <var>rec</var>:</p>
<ol>
  <li>Increment <var>rec</var>'s [=box item/count=] by 1.</li>
</ol>
</div>

<div algorithm lean-name="bumpIfPos" lean-params="(rec : BoxItem) (flag : Bool)" lean-ret="BoxItem">
<p>To <dfn export id="op-bump-if">bump if pos</dfn> given a [=box item=] <var>rec</var> and a boolean <var>flag</var>, updating <var>rec</var>:</p>
<ol>
  <li>If <var>flag</var> is true, then [=bump=] <var>rec</var>.</li>
  <li>Return <var>rec</var>.</li>
</ol>
</div>

<div algorithm lean-name="sumUntilStop" lean-params="(nums : List Nat)" lean-ret="Nat">
<p>To <dfn export id="op-sum-stop">sum until stop</dfn> given a list <var>nums</var>:</p>
<ol>
  <li>Let <var>acc</var> be 0.</li>
  <li>For each <var>x</var> of <var>nums</var>:
    <ol>
      <li>If <var>x</var> is 0, then continue.</li>
      <li>If <var>x</var> is 99, then break.</li>
      <li>If <var>x</var> is 77, then return 77.</li>
      <li>Increase <var>acc</var> by <var>x</var>.</li>
    </ol>
  </li>
  <li>Return <var>acc</var>.</li>
</ol>
</div>

<div algorithm lean-name="copyPairs" lean-params="(pairs : List (String × Nat))" lean-ret="List (String × Nat)">
<p>To <dfn export id="op-copy-pairs">copy pairs</dfn> given a map <var>pairs</var>:</p>
<ol>
  <li>Let <var>out</var> be the empty map.</li>
  <li>For each <var>k</var> → <var>v</var> of <var>pairs</var>:
    <ol>
      <li>Set <var>out</var>[<var>k</var>] to <var>v</var>.</li>
    </ol>
  </li>
  <li>Return <var>out</var>.</li>
</ol>
</div>
</section>
""",
            shortname="do-loops",
            extra_meta="Lean-Namespace: DoLoops\n",
        )
        lean_code, _, _ = compile_spec_text(bs_source, source_name="do-loops.bs")
        # All pure imperative algorithms uniformly compile in `Id.run do`.
        self.assertIn("def doubleCount (n : Nat) : Nat := Id.run do\n  let out := (n + n)\n  return out", lean_code)
        self.assertIn("def BoxItem.bump (rec_ : BoxItem) : BoxItem := Id.run do\n", lean_code)
        # Reserved-keyword parameter `rec` -> `rec_` is properly marked `let mut rec_ := rec_` and mutated.
        self.assertIn("def bumpIfPos (rec_ : BoxItem) (flag : Bool) : BoxItem := Id.run do", lean_code)
        self.assertIn("let mut rec_ := rec_", lean_code)
        self.assertIn("rec_ := (BoxItem.bump rec_)", lean_code)
        # Native `for ... in ... do` with `continue`, `break`, early `return`, and map iteration; zero `forEachLoop`.
        self.assertIn("for x in nums do", lean_code)
        self.assertIn("continue", lean_code)
        self.assertIn("break", lean_code)
        self.assertIn("return 77", lean_code)
        self.assertIn("for (k, v) in pairs do", lean_code)
        self.assertNotIn("Bikeshed2Lean.forEachLoop", lean_code)

        checks = """
namespace DoLoops
example : doubleCount 4 = 8 := rfl
example : bumpIfPos { count := 2 } true = { count := 3 } := rfl
example : bumpIfPos { count := 2 } false = { count := 2 } := rfl
example : sumUntilStop [1, 0, 2, 99, 10] = 3 := rfl
example : sumUntilStop [1, 77, 2] = 77 := rfl
example : copyPairs [("a", 1), ("b", 2)] = [("a", 1), ("b", 2)] := rfl
end DoLoops
"""
        typecheck_lean(lean_code, checks=checks)

    def test_id_run_do_dependent_if_keeps_else_and_plain_guard_flattens(self) -> None:
        bs_source = make_spec(
            """
<section id="dep-guards" lean>
<h2>Dependent vs Non-Dependent Guards</h2>

<p>A <dfn export id="c-lo" lean-kind="set" lean-params="{C : Type} [CharLike C] (c : C)" lean-name="isLoChar">lo char</dfn> is a code point in the range U+0061 to U+007A, inclusive.</p>
<p>A <dfn export id="s-lo" lean-kind="predicate" lean-name="isLoString" lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S)" lean-refined-type="LoStr">lo string</dfn> is a string whose code points are all [=lo char=]s.</p>

<div algorithm lean-name="needNonEmpty" lean-params="(s : String)" lean-ret="String">
<p>To <dfn export id="op-need-ne">need non empty</dfn> given a string <var>s</var>:</p>
<ol>
  <li>Assert: <var>s</var> is not the empty string.</li>
  <li>Return <var>s</var>.</li>
</ol>
</div>

<div algorithm lean-name="dependentGuard" lean-params="(s : String)" lean-ret="String">
<p>To <dfn export id="op-dep-guard">dependent guard</dfn> given a string <var>s</var>:</p>
<ol>
  <li>If <var>s</var> is the empty string, then return failure.</li>
  <li>Let <var>checked</var> be the result of [=need non empty=] given <var>s</var>.</li>
  <li>Return <var>checked</var>.</li>
</ol>
</div>

<div algorithm lean-name="flatGuard" lean-params="(s : String)" lean-ret="LoStr">
<p>To <dfn export id="op-flat-guard">flat guard</dfn> given a string <var>s</var>:</p>
<ol>
  <li>If <var>s</var> is the empty string, then return failure.</li>
  <li>If <var>s</var> is not a [=lo string=], then return failure.</li>
  <li>Return <var>s</var>.</li>
</ol>
</div>

<div algorithm lean-name="plainFlatGuard" lean-params="(s : String)" lean-ret="String">
<p>To <dfn export id="op-plain-flat-guard">plain flat guard</dfn> given a string <var>s</var>:</p>
<ol>
  <li>If <var>s</var> is the empty string, then return failure.</li>
  <li>Return <var>s</var>.</li>
</ol>
</div>
</section>
""",
            shortname="dep-guards",
            extra_meta="Lean-Namespace: DepGuards\n",
        )
        lean_code, _, _ = compile_spec_text(bs_source, source_name="dep-guards.bs")
        # `dependentGuard`: `rest` references `branchCondition` for `needNonEmpty`'s precondition -> explicit `else`.
        dep_block = lean_code.split("def dependentGuard")[1].split("def flatGuard")[0]
        self.assertIn("if branchCondition :", dep_block)
        self.assertIn("else\n", dep_block)
        # `flatGuard`: first guard (`s == ""`) is not needed by `rest` -> flat without `else`;
        # second guard (`!(isLoString s)`) IS needed by `return ⟨s, ...⟩` -> dependent `if branchCondition :` with `else`.
        flat_block = lean_code.split("def flatGuard")[1].split("def plainFlatGuard")[0]
        self.assertIn('if (Bikeshed2Lean.isIdentical (s) ("")) then\n    return none\n  if branchCondition :', flat_block)
        # `plainFlatGuard`: no ambient tactics or proof consumers in continuation -> flattens without `else`.
        plain_block = lean_code.split("def plainFlatGuard")[1]
        self.assertNotIn("if branchCondition :", plain_block)
        self.assertNotIn("else", plain_block)

        checks = """
namespace DepGuards
example : dependentGuard "" = none := rfl
example : dependentGuard "abc" = some "abc" := rfl
example : (flatGuard "").isNone = true := rfl
example : (flatGuard "ABC").isNone = true := rfl
example : (flatGuard "abc").map LoStr.val = some "abc" := rfl
example : plainFlatGuard "" = none := rfl
example : plainFlatGuard "abc" = some "abc" := rfl
end DepGuards
"""
        typecheck_lean(lean_code, checks=checks)

    def test_id_run_do_nested_loops_and_while_term_var_regressions(self) -> None:
        bs_source = make_spec(
            """
<section id="nested-regressions" lean>
<h2>Nested Loops and Termination-Var Regressions</h2>

<p>A <dfn export id="c-tag-skip" lean-kind="const" lean-ctor="skip" lean-manual="NestedReg.ModeTag.skip">skip mode</dfn> or <dfn export id="c-tag-step" lean-kind="const" lean-ctor="step" lean-value-type="Nat" lean-manual="NestedReg.ModeTag.step">step mode</dfn>.</p>

<div algorithm lean-name="forInWhileTermVar" lean-params="(fast : Bool) (n : Nat) (xs : List Nat)" lean-ret="Nat × Nat">
<p>To <dfn export id="op-for-in-while">for in while</dfn> given a boolean <var>fast</var>, a number <var>n</var>, and a list <var>xs</var>:</p>
<ol>
  <li>Let <var>total</var> be 0.</li>
  <li>While <var>n</var> is greater than 0:
    <p class="note">Termination: each iteration strictly decreases <var>n</var>.</p>
    <ol>
      <li>If <var>fast</var> is true:
        <ol>
          <li>For each <var>x</var> of <var>xs</var>:
            <ol>
              <li>Increase <var>total</var> by <var>x</var>.</li>
              <li>Set <var>n</var> to 0.</li>
            </ol>
          </li>
          <li>Return (<var>n</var>, <var>total</var>).</li>
        </ol>
      </li>
      <li>Decrease <var>n</var> by 1.</li>
    </ol>
  </li>
  <li>Return (<var>n</var>, <var>total</var>).</li>
</ol>
</div>

<div algorithm lean-name="mapForInWhileTermVar" lean-params="(fast : Bool) (n : Nat) (pairs : List (Nat × Nat))" lean-ret="Nat × Nat">
<p>To <dfn export id="op-map-for-in-while">map for in while</dfn> given a boolean <var>fast</var>, a number <var>n</var>, and a map <var>pairs</var>:</p>
<ol>
  <li>Let <var>total</var> be 0.</li>
  <li>While <var>n</var> is greater than 0:
    <p class="note">Termination: each iteration strictly decreases <var>n</var>.</p>
    <ol>
      <li>If <var>fast</var> is true:
        <ol>
          <li>For each <var>k</var> → <var>v</var> of <var>pairs</var>:
            <ol>
              <li>Increase <var>total</var> by <var>k</var> + <var>v</var>.</li>
              <li>Set <var>n</var> to 0.</li>
            </ol>
          </li>
          <li>Return (<var>n</var>, <var>total</var>).</li>
        </ol>
      </li>
      <li>Decrease <var>n</var> by 1.</li>
    </ol>
  </li>
  <li>Return (<var>n</var>, <var>total</var>).</li>
</ol>
</div>

<div algorithm lean-name="variantIfInWhileTermVar" lean-params="(tag : ModeTag) (n : Nat)" lean-ret="Nat">
<p>To <dfn export id="op-var-in-while">variant if in while</dfn> given a <var>tag</var> and a number <var>n</var>:</p>
<ol>
  <li>Let <var>total</var> be 0.</li>
  <li>While <var>n</var> is greater than 0:
    <p class="note">Termination: each iteration strictly decreases <var>n</var>.</p>
    <ol>
      <li>If <var>tag</var> is [=step mode=]:
        <ol>
          <li>Set <var>n</var> to 0.</li>
        </ol>
      </li>
      <li>If <var>n</var> is 0, then return <var>total</var>.</li>
      <li>Increase <var>total</var> by 1.</li>
      <li>Decrease <var>n</var> by 1.</li>
    </ol>
  </li>
  <li>Return <var>total</var>.</li>
</ol>
</div>

<div algorithm lean-name="nestedForInSkipLoop" lean-params="(bytes : List UInt8) (weights : List Nat) (bonuses : List (Nat × Nat))" lean-ret="Nat">
<p>To <dfn export id="op-nested-for-skip">nested for in skip</dfn> given a list <var>bytes</var>, a list <var>weights</var>, and a map <var>bonuses</var>:</p>
<ol>
  <li>Let <var>total</var> be 0.</li>
  <li>For each <var>byte</var> of <var>bytes</var>:
    <ol>
      <li>If <var>byte</var> is 0xFF:
        <ol>
          <li>Continue.</li>
        </ol>
      </li>
      <li>For each <var>w</var> of <var>weights</var>:
        <ol>
          <li>If <var>w</var> is 99, then return 999.</li>
          <li>Increase <var>total</var> by <var>w</var>.</li>
        </ol>
      </li>
      <li>For each <var>k</var> → <var>v</var> of <var>bonuses</var>:
        <ol>
          <li>Increase <var>total</var> by <var>k</var> + <var>v</var>.</li>
        </ol>
      </li>
    </ol>
  </li>
  <li>Return <var>total</var>.</li>
</ol>
</div>

<div algorithm lean-name="whileInSkipLoop" lean-params="(counts : List Nat)" lean-ret="Nat">
<p>To <dfn export id="op-while-in-skip">while in skip</dfn> given a list <var>counts</var>:</p>
<ol>
  <li>Let <var>total</var> be 0.</li>
  <li>For each <var>cnt</var> of <var>counts</var>:
    <ol>
      <li>If <var>cnt</var> is 99:
        <ol>
          <li>Continue.</li>
          <li>Continue.</li>
        </ol>
      </li>
      <li>Let <var>rem</var> be <var>cnt</var>.</li>
      <li>While <var>rem</var> is greater than 0:
        <p class="note">Termination: each iteration strictly decreases <var>rem</var>.</p>
        <ol>
          <li>If <var>rem</var> is 7, then return 777.</li>
          <li>Increase <var>total</var> by 1.</li>
          <li>Decrease <var>rem</var> by 1.</li>
        </ol>
      </li>
    </ol>
  </li>
  <li>Return <var>total</var>.</li>
</ol>
</div>
</section>
""",
            shortname="nested-reg",
            extra_meta="Lean-Namespace: NestedReg\n",
        )
        lean_code, _, _ = compile_spec_text(bs_source, source_name="nested-reg.bs")
        # Bug 1: `for` / `foreach_map` mutating a `termination_by` var inside `while` lowers via `forEachLoop`, never dropping updates.
        for_while_block = lean_code.split("def forInWhileTermVar")[1].split("def mapForInWhileTermVar")[0]
        self.assertIn("Bikeshed2Lean.forEachLoop", for_while_block)
        self.assertNotIn("for x in xs do", for_while_block)
        map_while_block = lean_code.split("def mapForInWhileTermVar")[1].split("def variantIfInWhileTermVar")[0]
        self.assertIn("Bikeshed2Lean.forEachLoop", map_while_block)
        self.assertNotIn("for (k, v) in pairs do", map_while_block)
        # Bug 2: variant `if` (`match tag with | .step _ => ...`) inside `while` mutating `n` stays CPS (never flat `| _ => pure ()`).
        var_while_block = lean_code.split("def variantIfInWhileTermVar")[1].split("def nestedForInSkipLoop")[0]
        self.assertIn("match tag with", var_while_block)
        self.assertNotIn("| _ => pure ()", var_while_block)
        # Bug 3: nested `foreach` and `foreach_map` inside `Id.run do` use native `for ... in ... do` + `return (999)`.
        nested_skip_block = lean_code.split("def nestedForInSkipLoop")[1].split("def whileInSkipLoop")[0]
        self.assertIn("for w in weights do", nested_skip_block)
        self.assertIn("for (k, v) in bonuses do", nested_skip_block)
        self.assertNotIn("Bikeshed2Lean.forEachLoop ", nested_skip_block)
        self.assertIn("return 999", nested_skip_block)
        # Bug 4: `while` nested inside `for ... in ... do` forwards `.earlyReturn` via `return value`.
        while_skip_block = lean_code.split("def whileInSkipLoop")[1]
        self.assertIn("| .earlyReturn value => return value", while_skip_block)

        preamble = """
namespace NestedReg
inductive ModeTag where
  | skip
  | step (k : Nat)
  deriving DecidableEq, Repr, Inhabited
end NestedReg
"""
        checks = """
namespace NestedReg
#guard forInWhileTermVar true 5 [1, 2, 3] == (0, 6)
#guard forInWhileTermVar false 5 [1, 2, 3] == (0, 0)
#guard mapForInWhileTermVar true 4 [(1, 2), (3, 5)] == (0, 11)
#guard variantIfInWhileTermVar (.step 1) 5 == 0
#guard variantIfInWhileTermVar .skip 4 == 4
example : nestedForInSkipLoop [0x01, 0xFF, 0x02, 0x03] [1, 2] [(1, 10)] = 42 := rfl
example : nestedForInSkipLoop [0x01, 0x02] [99] [] = 999 := rfl
#guard whileInSkipLoop [2, 99, 5, 1] == 8
#guard whileInSkipLoop [2, 7, 1] == 777
end NestedReg
"""
        typecheck_lean(
            lean_code.replace("namespace NestedReg\n", preamble + "\nnamespace NestedReg\n", 1),
            checks=checks,
        )


class TestPass41SingleBlockAndInvariantGroups(unittest.TestCase):
    """Tests for strict 1-per-block theorems/invariants, `<dfn lean-invariant>` + `<ul>` groups, Pattern 3b parenthetical, and manual `<div algorithm>`."""

    def test_named_invariant_groups_mixed_ul_sum_struct_extension_and_lean_typecheck(self) -> None:
        from b2l.symbols import ParamSpec, is_proof_param

        # Proof-param classifier recognizes named `*Invariant` predicates while excluding `*_Invariants` witness bundles.
        self.assertTrue(is_proof_param(ParamSpec(name="h", type="BaseRouteInvariant r")))
        self.assertTrue(is_proof_param(ParamSpec(name="h", type="BadgeInvariants b")))
        self.assertFalse(is_proof_param(ParamSpec(name="invariants", type="parseRouteWith_Invariants")))

        bs_source = make_spec(
            """
<section id="s-types" lean>
<h2>Types</h2>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="t-cp" lean-kind="type" lean-manual="Char">rune</dfn> is a character.</p>
<p>A <dfn export id="t-list" lean-kind="type" lean-manual="List">list</dfn> holds ordered items.</p>
<p>A <dfn export id="c-bad-named">banned named rune</dfn> is U+0020.</p>
<p>A <dfn export id="c-bad-raw">banned raw rune</dfn> is U+0000.</p>
<p>A <dfn export id="c-small-rune">small rune</dfn> is a [=rune=] in the range U+0061 to U+007A, inclusive.</p>
<p>A <dfn export id="p-tag-str" lean-name="isTagString" lean-refined-type="TagStr">tag string</dfn> is a [=string=] whose [=runes=] are all [=small runes=].</p>

<p>An <dfn export id="t-endpoint" lean-kind="sum" lean-name="Endpoint">endpoint</dfn> is one of the following:</p>
<ul>
  <li>a <dfn export for="endpoint" id="t-ep-named" lean-ctor="named">named endpoint</dfn> (a [=string=])</li>
  <li>a <dfn export for="endpoint" id="t-ep-raw" lean-ctor="raw">raw endpoint</dfn> (a [=string=])</li>
  <li>a <dfn export for="endpoint" id="t-ep-quad" lean-ctor="quad">quad addr</dfn> (a [=list=] of [=runes=])</li>
</ul>

<p>A <dfn export id="t-trail" lean-kind="sum" lean-name="Trail">trail</dfn> is one of the following:</p>
<ul>
  <li>a <dfn export for="trail" id="t-trail-raw" lean-ctor="raw">raw trail</dfn> (a [=string=])</li>
  <li>a [=list=] of [=strings=]</li>
</ul>

<p>A <dfn export id="t-route" lean-kind="struct" lean-name="RouteRec">route</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="route" id="f-route-tag">tag</dfn></dt>
  <dd>A [=tag string=].</dd>
  <dt><dfn export for="route" id="f-route-ep">endpoint</dfn></dt>
  <dd>Null or an [=/endpoint=]. It is initially null.</dd>
  <dt><dfn export for="route" id="f-route-trail">trail</dfn></dt>
  <dd>A [=/trail=].</dd>
</dl>

<p>A <dfn export id="t-badge" lean-kind="struct" lean-name="BadgeRec">badge</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="badge" id="f-badge-label">label</dfn></dt>
  <dd>A [=string=]. It is initially the empty string.</dd>
</dl>
</section>

<section id="s-narrative">
<h2>Narrative Invariants (Outside Opted-In Section)</h2>

<p class="invariant" id="inv-ep-named">Given <var>ep</var> (a [=named endpoint=]), <var>ep</var> does not contain any [=banned named rune=].</p>

<p>An [=/endpoint=]'s <dfn lean-invariant for="endpoint" lean-name="Endpoint.Invariant">endpoint invariants</dfn> are:</p>
<ul>
  <li><a href="#inv-ep-named">The named-endpoint banned-rune invariant</a>.</li>
  <li><p class="invariant" id="inv-ep-raw">Given <var>ep</var> (a [=raw endpoint=]), <var>ep</var> does not contain any [=banned raw rune=].</p></li>
  <li class="invariant" id="inv-ep-quad">Given <var>q</var> (a [=quad addr=]), <var>q</var> has 4 [=runes=].</li>
</ul>

<p>An [=/endpoint=]'s <dfn lean-invariant for="endpoint" lean-name="StrictEndpointInvariant">strict endpoint invariants</dfn> are:</p>
<ul>
  <li>All [=endpoint/endpoint invariants=].</li>
  <li><p class="invariant" id="inv-ep-named-ne">Given <var>ep</var> (a [=named endpoint=]), <var>ep</var> is non-empty.</p></li>
</ul>

<p class="invariant" id="inv-route-tag">Given <var>r</var> (a [=route=]), <var>r</var>'s [=route/tag=] is not the empty string.</p>

<p>A [=route=]'s <dfn lean-invariant for="route" lean-name="BaseRouteInvariant">base route invariants</dfn> are:</p>
<ul>
  <li>All [=route/route invariants=].</li>
  <li><p class="invariant" id="inv-base-local-nonempty">Given <var>r</var> (a [=route=]), if <var>r</var>'s [=route/tag=] is "<code>local</code>", then <var>r</var>'s [=route/trail=] is a non-empty [=list=].</p></li>
</ul>

<p>A [=route=]'s <dfn lean-invariant for="route" lean-name="RouteRec.Invariant">route invariants</dfn> are:</p>
<ul>
  <li><a href="#inv-route-tag">The non-empty tag invariant</a>.</li>
  <li><p class="invariant" id="inv-route-ep">Given <var>r</var> (a [=route=]), if <var>r</var>'s [=route/endpoint=] is non-null, then <var>r</var>'s [=route/endpoint=] satisfies the [=endpoint/endpoint invariants=].</p></li>
  <li><div class="invariant" id="inv-route-local-list"><p>Given <var>r</var> (a [=route=]), if <var>r</var>'s [=route/tag=] is "<code>local</code>", then <var>r</var>'s [=route/trail=] is a [=list=].</p></div></li>
</ul>

<p>A [=badge=]'s <dfn lean-invariant for="badge">badge invariants</dfn> are:</p>
<ul>
  <li><p class="invariant" id="inv-badge-label">Given <var>b</var> (a [=badge=]), <var>b</var>'s [=badge/label=] is not the empty string.</p></li>
</ul>
</section>
""",
            shortname="inv-grp",
            extra_meta="Lean-Namespace: InvGrp\n",
        )

        compiler = SpecCompiler(content=bs_source, source_name="inv-grp.bs")
        try:
            lean_code, manifest = compiler.compile()
            html_out = compiler.loaded.spec.serialize() or ""
        finally:
            compiler.close()

        # Verify manifest symbols and canonical `invariant_fn` (extension groups must NOT overwrite base `invariant_fn`).
        symbols = manifest["symbols"]
        self.assertEqual(symbols["t-endpoint"]["invariant_fn"], "Endpoint.Invariant")
        self.assertEqual(symbols["t-route"]["invariant_fn"], "RouteRec.Invariant")
        self.assertEqual(symbols["t-badge"]["invariant_fn"], "BadgeInvariants")

        self.assertIn("invariant-endpoint-endpoint-invariants", symbols)
        self.assertEqual(symbols["invariant-endpoint-endpoint-invariants"]["kind"], "invariant")
        self.assertEqual(symbols["invariant-endpoint-endpoint-invariants"]["lean_name"], "InvGrp.Endpoint.Invariant")
        self.assertEqual(symbols["invariant-endpoint-endpoint-invariants"]["type"], "Endpoint → Prop")

        self.assertIn("invariant-route-base-route-invariants", symbols)
        self.assertEqual(symbols["invariant-route-base-route-invariants"]["kind"], "invariant")
        self.assertEqual(symbols["invariant-route-base-route-invariants"]["lean_name"], "InvGrp.BaseRouteInvariant")
        self.assertEqual(symbols["invariant-route-base-route-invariants"]["type"], "RouteRec → Prop")

        self.assertIn("invariant-badge-badge-invariants", symbols)
        self.assertEqual(symbols["invariant-badge-badge-invariants"]["kind"], "invariant")
        self.assertEqual(symbols["invariant-badge-badge-invariants"]["lean_name"], "InvGrp.BadgeInvariants")
        self.assertIn('data-dfn-type="lean-invariant"', html_out)
        self.assertIn('data-noexport id="invariant-badge-badge-invariants"', html_out)

        # Verify topological ordering in generated Lean (even though BaseRouteInvariant appeared BEFORE RouteRec.Invariant in .bs!).
        self.assertLess(lean_code.index("def Endpoint.Invariant"), lean_code.index("def StrictEndpointInvariant"))
        self.assertLess(lean_code.index("def Endpoint.Invariant"), lean_code.index("def RouteRec.Invariant"))
        self.assertLess(lean_code.index("def RouteRec.Invariant"), lean_code.index("def BaseRouteInvariant"))

        # Verify emitted Lean clauses and provenance docstrings citing `#<group-id>` and contributing `#<inv-id>` anchors.
        self.assertIn("(`#invariant-endpoint-endpoint-invariants`; clauses: `#inv-ep-named`, `#inv-ep-raw`, `#inv-ep-quad`).", lean_code)
        self.assertIn("(`#invariant-endpoint-strict-endpoint-invariants`; clauses: `#invariant-endpoint-endpoint-invariants`, `#inv-ep-named-ne`).", lean_code)
        self.assertIn("(`#invariant-route-route-invariants`; clauses: `#inv-route-tag`, `#inv-route-ep`, `#inv-route-local-list`).", lean_code)
        self.assertIn("(`#invariant-route-base-route-invariants`; clauses: `#invariant-route-route-invariants`, `#inv-base-local-nonempty`).", lean_code)
        self.assertIn("Option.elim record.endpoint True Endpoint.Invariant", lean_code)
        self.assertIn('RouteRec.Invariant record ∧ (record.tag.val = "local" → (∃ items, record.trail = .list items ∧ items ≠ []))', lean_code)
        self.assertIn("Endpoint.Invariant value ∧", lean_code)

        # Verify invariants are tagged `@[b2l_inv]` for `b2l_assert` / `b2l_impossible`.
        self.assertIn("@[b2l_inv] def Endpoint.Invariant", lean_code)
        self.assertIn("@[b2l_inv] def RouteRec.Invariant", lean_code)
        self.assertIn("@[b2l_inv] def BaseRouteInvariant", lean_code)

        # Typecheck generated Lean with `-DwarningAsError=true` and verify definitional alpha-equivalence!
        checks = """
namespace InvGrp
example (r : RouteRec) :
    BaseRouteInvariant r =
      (RouteRec.Invariant r ∧ (r.tag.val = "local" → ∃ segments, r.trail = .list segments ∧ segments ≠ [])) :=
  rfl

example : BadgeInvariants { label := "ok" } := by
  simp [BadgeInvariants]

example : StrictEndpointInvariant (.named "ok") := by
  simp [StrictEndpointInvariant, Endpoint.Invariant, isBannedNamedRune]
end InvGrp
"""
        typecheck_lean(lean_code, checks=checks)

    def test_invariant_and_theorem_self_links_ignored_by_compiler(self) -> None:
        bs_source = make_spec(
            """
<section id="s-types" lean>
<h2>Types</h2>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="t-num" lean-kind="type" lean-manual="Nat">count</dfn> is a nonnegative integer.</p>
<p>A <dfn export id="t-widget" lean-kind="struct" lean-name="Widget">widget</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="widget" id="f-widget-code">code</dfn></dt>
  <dd>A [=count=].</dd>
  <dt><dfn export for="widget" id="f-widget-label">label</dfn></dt>
  <dd>A [=string=].</dd>
</dl>
</section>

<section id="s-inv">
<h2>Invariants and Theorems with Self-Links</h2>

<div class="invariant" id="inv-bulleted">
  <p>Given <var>w</var> (a [=widget=]):</p>
  <ul class="brief">
    <li><var>w</var>'s [=widget/code=] is not 0;</li>
    <li><var>w</var>'s [=widget/label=] is not the empty string.</li>
  </ul>
</div>

<p>A [=widget=]'s <dfn lean-invariant for="widget" lean-name="Widget.Invariant">widget invariants</dfn> are:</p>
<ul>
  <li id="li-inv-wrap"><p class="invariant" id="inv-li-inner">Given <var>w</var> (a [=widget=]), <var>w</var>'s [=widget/code=] is not 0.</p></li>
  <li><a href="#inv-bulleted">The bulleted widget invariants</a>.</li>
</ul>

<p class="theorem" id="thm-selflink" lean-name="widgetInvariant_code_nz">For any <var>w</var> (a [=widget=]) such that <var>w</var> satisfies the [=widget/widget invariants=], <var>w</var>'s [=widget/code=] is not 0.</p>
</section>
""",
            shortname="sl-inv",
            extra_meta="Lean-Namespace: SlInv\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="sl-inv.bs")
        try:
            lean_code, _manifest = compiler.compile()
            ch_code = compiler.render_challenge()
            html_out = compiler.loaded.spec.serialize() or ""
        finally:
            compiler.close()

        self.assertIn('<a class="self-link" href="#inv-bulleted"></a>', html_out)
        self.assertIn('<a class="self-link" href="#li-inv-wrap"></a>', html_out)
        self.assertIn('<a class="self-link" href="#inv-li-inner"></a>', html_out)
        self.assertIn('<a class="self-link" href="#thm-selflink"></a>', html_out)
        self.assertIn("def Widget.Invariant", lean_code)
        self.assertIn("record.code ≠ 0", lean_code)
        self.assertIn('record.label ≠ ""', lean_code)
        self.assertIn("public theorem widgetInvariant_code_nz", ch_code)
        self.assertIn("`#thm-selflink`", ch_code)

        checks = """
namespace SlInv
example (w : Widget) (h : Widget.Invariant w) : w.code ≠ 0 := h.left
end SlInv
"""
        typecheck_lean(lean_code, checks=checks)

    def test_manual_algo_div_and_pattern3b_parenthetical(self) -> None:
        bs_source = make_spec(
            """
<section id="s-misc" lean>
<h2>Manual Div Algorithm and Parenthetical Theorem</h2>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="t-bool" lean-kind="type" lean-manual="Bool">boolean</dfn> is true or false.</p>
<p>A <dfn export id="c-lo">small rune</dfn> is a code point in the range U+0061 to U+007A, inclusive.</p>
<p>A <dfn export id="p-small" lean-name="isSmallString">small string</dfn> is a [=string=] whose code points are all [=small rune=]s.</p>

<div algorithm>
<p>To <dfn export id="op-manual-div" lean-kind="algorithm" lean-manual="P41Misc.manualNormalize" lean-params="(input : String) (mode : Bool)" lean-ret="String">manual normalizer</dfn>, given a [=string=] <var>input</var> and a [=boolean=] <var>mode</var>:</p>
<ol>
  <li>Perform arbitrary uncompilable prose steps that must be skipped completely!</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-manual-sm" lean-kind="algorithm" lean-manual="P41Misc.manualMachine" lean-params="(input : String)" lean-ret="String">manual machine</dfn>, given a [=string=] <var>input</var>:</p>
<ol>
  <li>Switch on state:
    <dl class="switch">
      <dt><dfn id="phantom-state">phantom state</dfn></dt>
      <dd>Uncompilable prose step inside manual state machine.</dd>
    </dl>
  </li>
</ol>
</div>

<p class="theorem" id="thm-p3b-paren" lean-name="manualNormalize_returns_smallString">For any <var>input</var> (a [=string=]) and <var>mode</var> (a [=boolean=]), the result of running [=manual normalizer=] with <var>input</var> and <var>mode</var> is a [=small string=].</p>
</section>
""",
            shortname="p41-misc",
            extra_meta="Lean-Namespace: P41Misc\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="p41-misc.bs")
        try:
            lean_code, manifest = compiler.compile()
            challenge_lean = compiler.render_challenge()
        finally:
            compiler.close()

        self.assertIn("op-manual-div", manifest["symbols"])
        self.assertEqual(manifest["symbols"]["op-manual-div"]["lean_name"], "P41Misc.manualNormalize")
        self.assertEqual(manifest["symbols"]["op-manual-div"]["manual"], "P41Misc.manualNormalize")
        self.assertNotIn("def manualNormalize", lean_code)
        self.assertIn("op-manual-sm", manifest["symbols"])
        self.assertNotIn("phantom-state", manifest["symbols"])
        self.assertNotIn("def manualMachine", lean_code)
        self.assertIn(
            "public theorem manualNormalize_returns_smallString (input : String) (mode : Bool) : isSmallString (manualNormalize input mode) = true := by",
            challenge_lean,
        )

    def test_strict_single_invariant_and_invariant_group_fail_closed(self) -> None:
        base_defs = """
<section id="s-base" lean>
<h2>Base</h2>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="t-box" lean-kind="struct" lean-name="BoxRec">box</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="box" id="f-box-label">label</dfn></dt>
  <dd>A [=string=]. It is initially the empty string.</dd>
</dl>
<p>A <dfn export id="t-tag" lean-kind="struct" lean-name="TagRec">tag</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="tag" id="f-tag-name">name</dfn></dt>
  <dd>A [=string=]. It is initially the empty string.</dd>
</dl>
</section>
"""
        bad_cases = [
            # Multi-sentence `.invariant`
            (
                base_defs + '<p class="invariant" id="inv-2s">A [=box=]\'s [=box/label=] is not the empty string. A [=box=]\'s [=box/label=] is not "<code>x</code>".</p>',
                "must contain a single sentence",
            ),
            # Multi-<p> `<div class=invariant>`
            (
                base_defs + '<div class="invariant" id="inv-2p"><p>A [=box=]\'s [=box/label=] is not the empty string.</p><p>A [=box=]\'s [=box/label=] is not "<code>x</code>".</p></div>',
                "must contain a single `<p>` or `<li>` item",
            ),
            # Multi-<li> `<div class=invariant>`
            (
                base_defs + '<div class="invariant" id="inv-2li"><ul><li>A [=box=]\'s [=box/label=] is not the empty string.</li><li>A [=box=]\'s [=box/label=] is not "<code>x</code>".</li></ul></div>',
                "must contain a single `<p>` or `<li>` item",
            ),
            # Empty `id` on `.invariant`
            (
                base_defs + '<p class="invariant" id="">A [=box=]\'s [=box/label=] is not the empty string.</p>',
                "must have a non-empty 'id' attribute",
            ),
            # Whitespace `id` on `.invariant`
            (
                base_defs + '<p class="invariant" id="bad id">A [=box=]\'s [=box/label=] is not the empty string.</p>',
                "must not contain whitespace",
            ),
            # Descendant Lean opt-in attr inside `.invariant`
            (
                base_defs + '<p class="invariant" id="inv-desc"><span lean>A [=box=]\'s [=box/label=] is not the empty string.</span></p>',
                "Lean opt-in attributes are not allowed on descendants of an invariant block",
            ),
            # Missing `for=` on `<dfn lean-invariant>` (P21)
            (
                base_defs + '<p>The <dfn lean-invariant>box invariants</dfn>:</p><ul><li><p class="invariant" id="inv-nofor">Given <var>b</var> (a [=box=]), <var>b</var>\'s [=box/label=] is not the empty string.</p></li></ul>',
                'must declare `for="<type>"`',
            ),
            # Missing following `<ul>` after `<dfn lean-invariant>`
            (
                base_defs + '<p>The <dfn lean-invariant for="box">box invariants</dfn> hold.</p><p>Not a list.</p>',
                "must be immediately followed by a `<ul>`",
            ),
            # Empty `<ul>` after `<dfn lean-invariant>`
            (
                base_defs + '<p>The <dfn lean-invariant for="box">box invariants</dfn>:</p><ul></ul>',
                "has an empty `<ul>`",
            ),
            # Plain prose `<li>` without `.invariant` or link
            (
                base_defs + '<p>The <dfn lean-invariant for="box">box invariants</dfn>:</p><ul><li>Given <var>b</var> (a [=box=]), <var>b</var>\'s [=box/label=] is not the empty string.</li></ul>',
                "must contain an inline `.invariant` element",
            ),
            # Conditional prose on a non-`.invariant` reference `<li>`
            (
                base_defs
                + '<p class="invariant" id="inv-b1">Given <var>b</var> (a [=box=]), <var>b</var>\'s [=box/label=] is not the empty string.</p>'
                + '<p>The <dfn lean-invariant for="box">box invariants</dfn>:</p><ul><li>If valid, <a href="#inv-b1">the label invariant</a>.</li></ul>',
                "must be written as a `.invariant` element",
            ),
            # Broken `#invariant-*` link
            (
                base_defs + '<p>The <dfn lean-invariant for="box">box invariants</dfn>:</p><ul><li><a href="#invariant-missing">Missing invariant</a>.</li></ul>',
                "Broken invariant reference",
            ),
            # Two `.invariant` elements in one `<li>`
            (
                base_defs
                + '<p>The <dfn lean-invariant for="box">box invariants</dfn>:</p><ul><li>'
                + '<p class="invariant" id="inv-a">Given <var>b</var> (a [=box=]), <var>b</var>\'s [=box/label=] is not the empty string.</p>'
                + '<p class="invariant" id="inv-b">Given <var>b</var> (a [=box=]), <var>b</var>\'s [=box/label=] is not "<code>x</code>".</p></li></ul>',
                "must contain a single `.invariant` element",
            ),
            # Duplicate anchor in one group
            (
                base_defs
                + '<p class="invariant" id="inv-dup-ref">Given <var>b</var> (a [=box=]), <var>b</var>\'s [=box/label=] is not the empty string.</p>'
                + '<p>The <dfn lean-invariant for="box">box invariants</dfn>:</p><ul><li><a href="#inv-dup-ref">First</a>.</li><li><a href="#inv-dup-ref">Second</a>.</li></ul>',
                "more than once",
            ),
            # Mixing two subject types in one group
            (
                base_defs
                + '<p>The <dfn lean-invariant for="box">mixed invariants</dfn>:</p><ul>'
                + '<li><p class="invariant" id="inv-m1">Given <var>b</var> (a [=box=]), <var>b</var>\'s [=box/label=] is not the empty string.</p></li>'
                + '<li><p class="invariant" id="inv-m2">Given <var>t</var> (a [=tag=]), <var>t</var>\'s [=tag/name=] is not the empty string.</p></li></ul>',
                "expected struct `BoxRec`",
            ),
            # Group including another group of a different subject type
            (
                base_defs
                + '<p>The <dfn lean-invariant for="tag">tag invariants</dfn>:</p><ul><li><p class="invariant" id="inv-t1">Given <var>t</var> (a [=tag=]), <var>t</var>\'s [=tag/name=] is not the empty string.</p></li></ul>'
                + '<p>The <dfn lean-invariant for="box">box invariants</dfn>:</p><ul><li>All [=tag/tag invariants=].</li><li><p class="invariant" id="inv-b2">Given <var>b</var> (a [=box=]), <var>b</var>\'s [=box/label=] is not the empty string.</p></li></ul>',
                "cannot include invariant group",
            ),
            # Unclaimed standalone `.invariant` conflicting with explicit `<Type>.Invariant` group
            (
                base_defs
                + '<p class="invariant" id="inv-unclaimed">Given <var>b</var> (a [=box=]), <var>b</var>\'s [=box/label=] is not "<code>x</code>".</p>'
                + '<p>The <dfn lean-invariant for="box" lean-name="BoxRec.Invariant">box invariants</dfn>:</p><ul>'
                + '<li><p class="invariant" id="inv-claimed">Given <var>b</var> (a [=box=]), <var>b</var>\'s [=box/label=] is not the empty string.</p></li></ul>',
                "conflicts with explicit invariant group",
            ),
            # Direct self-cycle (`A -> A`)
            (
                base_defs + '<p>The <dfn lean-invariant for="box">self invariants</dfn>:</p><ul><li>All [=box/self invariants=].</li></ul>',
                "Cyclic invariant group dependency",
            ),
            # Mutual `group_ref` cycle (`A -> B -> A`)
            (
                base_defs
                + '<p>The <dfn lean-invariant for="box">alpha invariants</dfn>:</p><ul><li>All [=box/beta invariants=].</li></ul>'
                + '<p>The <dfn lean-invariant for="box">beta invariants</dfn>:</p><ul><li>All [=box/alpha invariants=].</li></ul>',
                "Cyclic invariant group dependency",
            ),
            # Form V1 cycle (`A -> B -> A`)
            (
                base_defs
                + '<p>The <dfn lean-invariant for="box">alpha box invariants</dfn>:</p><ul><li><p class="invariant" id="inv-cyc-a">Given <var>b</var> (a [=box=]), <var>b</var> satisfies the [=box/beta box invariants=].</p></li></ul>'
                + '<p>The <dfn lean-invariant for="box">beta box invariants</dfn>:</p><ul><li><p class="invariant" id="inv-cyc-b">Given <var>b</var> (a [=box=]), <var>b</var> satisfies the [=box/alpha box invariants=].</p></li></ul>',
                "Cyclic invariant group dependency",
            ),
        ]
        for body, expected_msg in bad_cases:
            with self.assertRaises(CompileError, msg=f"Expected CompileError({expected_msg!r}) for:\n{body}") as error_context:
                compile_spec_text(make_spec(body, shortname="neg-inv", extra_meta="Lean-Namespace: NegInv\n"))
            self.assertIn(expected_msg, str(error_context.exception), f"Body:\n{body}")

        # Defense-in-depth: duplicate `.invariant` `id` on a directly mutated DOM fails closed in `_index_all_invariants`.
        dup_compiler = SpecCompiler(
            content=make_spec(
                base_defs
                + '<p class="invariant" id="inv-one">A [=box=]\'s [=box/label=] is not the empty string.</p>'
                + '<p class="invariant" id="inv-two">A [=box=]\'s [=box/label=] is not "<code>x</code>".</p>',
                shortname="dup-inv",
                extra_meta="Lean-Namespace: DupInv\n",
            ),
            source_name="dup-inv.bs",
        )
        try:
            from b2l.dom import collect_all_invariants

            invs = collect_all_invariants(dup_compiler.loaded.root, dup_compiler.ignored)
            self.assertEqual(len(invs), 2)
            invs[1].set("id", "inv-one")
            with self.assertRaises(CompileError) as dup_ctx:
                dup_compiler.compile()
            self.assertIn("Duplicate `.invariant` element `id` 'inv-one'", str(dup_ctx.exception))
        finally:
            dup_compiler.close()


class TestPass42UnifiedParseMDoCompiler(unittest.TestCase):
    """Pass 42: unified Pure/`ParseM` `do`-block compiler with `let mut`, `:=`, `return`, and native `for ... in ... do`."""

    def test_parsem_let_mut_native_for_record_error_fail_early_return_and_while_bound_proof(self) -> None:
        bs_source = make_spec(
            """
<h2 id="scan" lean>Scanner</h2>
<p>The current code point is <dfn id="cur-c" lean-kind="const" lean-manual="c">c</dfn>.</p>
<table lean-kind="enum" lean-name="ScanErr">
  <tr><td><dfn export id="err-zero-item">zero-item</dfn></td></tr>
  <tr><td><dfn export id="err-bad-item">bad-item</dfn></td></tr>
  <tr><td><dfn export id="err-overflow">overflow</dfn></td></tr>
</table>

<div algorithm lean-name="scanTotals" lean-effect="parse" lean-params="(input : String) (items : List Nat)" lean-ret="Nat">
<p>To <dfn export id="scan-totals">scan totals</dfn>, given a string <var>input</var> and a list of numbers <var>items</var>:</p>
<ol>
  <li>Let <var>total</var> be 0.</li>
  <li>
    For each <var>item</var> of <var>items</var>:
    <ol>
      <li>If <var>item</var> is 0, then [=zero-item=] error and continue.</li>
      <li>If <var>item</var> is 99, then [=bad-item=] error and return failure.</li>
      <li>If <var>item</var> is 42, then return <var>total</var>.</li>
      <li>Increase <var>total</var> by <var>item</var>.</li>
    </ol>
  </li>
  <li>Return <var>total</var>.</li>
</ol>
</div>

<div algorithm lean-name="scanBounded" lean-effect="parse" lean-params="(input : String)" lean-ret="List Nat">
<p>To <dfn export id="scan-bounded">scan bounded</dfn>, given a string <var>input</var>:</p>
<ol>
  <li>Let <var>slots</var> be « ».</li>
  <li>Let <var>slotIndex</var> be 0.</li>
  <li>Let <var>flag</var> be false.</li>
  <li>Let <var>pointer</var> be a pointer for <var>input</var>.</li>
  <li>
    If [=c=] is U+003A (:):
    <ol>
      <li>Increase <var>pointer</var> by 1.</li>
      <li>Increase <var>slotIndex</var> by 1.</li>
      <li>Set <var>flag</var> to true.</li>
    </ol>
  </li>
  <li>
    While [=c=] is not the EOF code point:
    <p class="note">Termination: each iteration strictly decreases 4 - <var>slotIndex</var>.</p>
    <ol>
      <li>If <var>slotIndex</var> is 4, then [=overflow=] error and return failure.</li>
      <li>Append 7 to <var>slots</var>.</li>
      <li>Increase <var>slotIndex</var> by 1.</li>
      <li>Increase <var>pointer</var> by 1.</li>
    </ol>
  </li>
  <li>
    If <var>flag</var> is true:
    <ol>
      <li>Set <var>slots</var>[0] to 9.</li>
    </ol>
  </li>
  <li>Return <var>slots</var>.</li>
</ol>
</div>
""",
            shortname="parse-do",
            extra_meta="Lean-Namespace: ParseDo\n",
        )
        lean_code, _, _ = compile_spec_text(bs_source)

        # Native `for ... in ... do`, `let mut`, `:=`, `return`, and ZERO `forEachLoopM`!
        self.assertIn("for item in items do", lean_code)
        self.assertIn("let mut total := 0", lean_code)
        self.assertIn("total := total + item", lean_code)
        self.assertIn("return (total)", lean_code)
        self.assertNotIn("forEachLoopM", lean_code)
        # `boundProof` subtype join for `slotIndex` alongside `let mut flag` / `let mut pointer` / `let mut slots`!
        self.assertIn("let ⟨slotIndex, boundProof⟩ : { nextState : Nat // nextState ≤ 4 } ← if", lean_code)
        self.assertIn("let mut slots : List Nat := []", lean_code)
        self.assertIn("let mut pointer : Int := 0", lean_code)
        self.assertIn("let mut flag := false", lean_code)

        checks = """
namespace ParseDo
#guard (scanTotals "" [1, 0, 2, 3]) == { value := some 6, errors := [.zeroItem] }
#guard (scanTotals "" [1, 0, 42, 99]) == { value := some 1, errors := [.zeroItem] }
#guard (scanTotals "" [1, 0, 99, 2]) == { value := none, errors := [.zeroItem, .badItem] }
#guard (scanBounded "abcd") == { value := some [7, 7, 7, 7], errors := [] }
#guard (scanBounded ":ab") == { value := some [9, 7], errors := [] }
#guard (scanBounded "abcde") == { value := none, errors := [.overflow] }
example : (scanTotals "" [2, 3]).value = some 5 := rfl
example : (scanTotals "" [0, 99]).errors = [.zeroItem, .badItem] := rfl
end ParseDo
"""
        typecheck_lean(lean_code, checks=checks)

    def test_parsem_edge_cases_bound_for_dead_none_and_while_switch(self) -> None:
        bs_source = make_spec(
            """
<h2 id="scan-edge" lean>Scanner Edge Cases</h2>
<p>The current code point is <dfn id="edge-c" lean-kind="const" lean-manual="c">c</dfn>.</p>
<table lean-kind="enum" lean-name="EdgeErr">
  <tr><td><dfn export id="edge-bad-item">bad-item</dfn></td></tr>
</table>

<div algorithm lean-name="forBeforeWhileBound" lean-effect="parse" lean-params="(input : String) (items : List Nat)" lean-ret="Nat">
<p>To <dfn export id="for-before-while-bound">for before while bound</dfn>, given a string <var>input</var> and a list of numbers <var>items</var>:</p>
<ol>
  <li>Let <var>slotIndex</var> be 0.</li>
  <li>Let <var>pointer</var> be a pointer for <var>input</var>.</li>
  <li>
    For each <var>item</var> of <var>items</var>:
    <ol>
      <li>If <var>item</var> is 99, then [=bad-item=] error and return failure.</li>
      <li>Increase <var>slotIndex</var> by 1.</li>
    </ol>
  </li>
  <li>
    While [=c=] is not the EOF code point and <var>slotIndex</var> is less than 4:
    <p class="note">Termination: each iteration strictly decreases 4 - <var>slotIndex</var>.</p>
    <ol>
      <li>Increase <var>slotIndex</var> by 1.</li>
      <li>Increase <var>pointer</var> by 1.</li>
    </ol>
  </li>
  <li>Return <var>slotIndex</var>.</li>
</ol>
</div>

<div algorithm lean-name="deadNoneThenFor" lean-effect="parse" lean-params="(input : String) (flag : Bool) (items : List Nat)" lean-ret="Nat">
<p>To <dfn export id="dead-none-then-for">dead none then for</dfn>, given a string <var>input</var>, a boolean <var>flag</var>, and a list of numbers <var>items</var>:</p>
<ol>
  <li>Let <var>acc</var> be null.</li>
  <li>If <var>flag</var> is true, then set <var>acc</var> to 1.</li>
  <li>Otherwise, set <var>acc</var> to 2.</li>
  <li>
    For each <var>item</var> of <var>items</var>:
    <ol>
      <li>If <var>item</var> is 99, then [=bad-item=] error and return failure.</li>
      <li>Increase <var>acc</var> by <var>item</var>.</li>
    </ol>
  </li>
  <li>Return <var>acc</var>.</li>
</ol>
</div>

<div algorithm lean-name="whileSwitchReturn" lean-effect="parse" lean-params="(input : String)" lean-ret="Nat">
<p>To <dfn export id="while-switch-return">while switch return</dfn>, given a string <var>input</var>:</p>
<ol>
  <li>Let <var>count</var> be 0.</li>
  <li>Let <var>pointer</var> be a pointer for <var>input</var>.</li>
  <li>
    While [=c=] is not the EOF code point:
    <p class="note">Termination: each iteration strictly decreases the number of remaining code points in <var>input</var>.</p>
    <ol>
      <li>
        Switch on [=c=]:
        <dl class="switch">
          <dt>U+0021 (!)</dt>
          <dd>Return <var>count</var>.</dd>
          <dt>U+003F (?)</dt>
          <dd>
            <ol>
              <li>[=bad-item=] error.</li>
              <li>Return failure.</li>
            </ol>
          </dd>
          <dt>Otherwise</dt>
          <dd>
            <ol>
              <li>Increase <var>count</var> by 1.</li>
              <li>Increase <var>pointer</var> by 1.</li>
            </ol>
          </dd>
        </dl>
      </li>
    </ol>
  </li>
  <li>Return <var>count</var>.</li>
</ol>
</div>

<div algorithm lean-name="whileSwitchContinue" lean-effect="parse" lean-params="(input : String)" lean-ret="Nat">
<p>To <dfn export id="while-switch-continue">while switch continue</dfn>, given a string <var>input</var>:</p>
<ol>
  <li>Let <var>count</var> be 0.</li>
  <li>Let <var>hits</var> be 0.</li>
  <li>Let <var>pointer</var> be a pointer for <var>input</var>.</li>
  <li>
    While [=c=] is not the EOF code point:
    <p class="note">Termination: each iteration strictly decreases the number of remaining code points in <var>input</var>.</p>
    <ol>
      <li>Increase <var>pointer</var> by 1.</li>
      <li>
        Switch on <var>count</var>:
        <dl class="switch">
          <dt>0</dt>
          <dd>
            <ol>
              <li>[=bad-item=] error.</li>
              <li>Increase <var>count</var> by 1.</li>
              <li>Continue.</li>
            </ol>
          </dd>
          <dt>Otherwise</dt>
          <dd>Increase <var>hits</var> by 1.</dd>
        </dl>
      </li>
      <li>Increase <var>count</var> by 1.</li>
    </ol>
  </li>
  <li>Return <var>hits</var>.</li>
</ol>
</div>
""",
            shortname="parse-edge",
            extra_meta="Lean-Namespace: ParseEdge\n",
        )
        lean_code, _, _ = compile_spec_text(bs_source)

        # Bug #1a: pre-while bound_var mutated in `for` falls back to `forEachLoopM` instead of silently dropping updates.
        self.assertIn("Bikeshed2Lean.forEachLoopM (items)", lean_code)
        # Bug #1b: dead-none `acc` promoted to `let mut acc := acc` after its initializing `if`/`else`, then updated in native `for`.
        self.assertIn("let mut acc := acc", lean_code)
        self.assertIn("for item in items do", lean_code)
        # Bug #2: `while` with `switch` arm `Return` uses `LoopOutcome`.
        self.assertIn("Bikeshed2Lean.LoopOutcome.earlyReturn", lean_code)

        checks = """
namespace ParseEdge
#guard (forBeforeWhileBound "a" [1, 2]) == { value := some 3, errors := [] }
#guard (forBeforeWhileBound "abcd" [1, 2]) == { value := some 4, errors := [] }
#guard (forBeforeWhileBound "a" [1, 99]) == { value := none, errors := [.badItem] }
#guard (deadNoneThenFor "" true [10, 5]) == { value := some 16, errors := [] }
#guard (deadNoneThenFor "" false [10, 5]) == { value := some 17, errors := [] }
#guard (deadNoneThenFor "" true [10, 99]) == { value := none, errors := [.badItem] }
#guard (whileSwitchReturn "ab!cd") == { value := some 2, errors := [] }
#guard (whileSwitchReturn "ab?cd") == { value := none, errors := [.badItem] }
#guard (whileSwitchReturn "abc") == { value := some 3, errors := [] }
#guard (whileSwitchContinue "abc") == { value := some 2, errors := [.badItem] }
#guard (whileSwitchContinue "a") == { value := some 0, errors := [.badItem] }
end ParseEdge
"""
        typecheck_lean(lean_code, checks=checks)


class TestBikeshedV9AndParamBeforeType(unittest.TestCase):
    """Tests for Bikeshed v9 `ref-hints` / `usingMessageState`, `Let ... be based on`, and parameter-before-type inference."""

    def test_v9_href_to_spec_populated_from_ref_hints(self) -> None:
        from b2l.dom import load_spec

        bs_source = make_spec(
            """
<pre class="anchors">
urlPrefix: https://example.test/up-synth/; spec: UP-SYNTH; type: dfn;
    text: alpha widget; url: #alpha-widget
</pre>
<section id="s-refhints" lean>
<h2>Cross Links</h2>
<p>See [=alpha widget=] for details.</p>
</section>
""",
            shortname="v9-refs",
            extra_meta="Lean-Namespace: V9Refs\n",
        )
        loaded = load_spec(content=bs_source, source_name="v9-refs.bs")
        self.assertEqual(loaded.href_to_spec.get("https://example.test/up-synth/#alpha-widget"), "up-synth")

    def test_let_based_on_switch_assign_and_param_before_type_variants(self) -> None:
        bs_source = make_spec(
            """
<section id="s-v9-params" lean>
<h2>Types</h2>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> is text.</p>
<p>A <dfn export id="t-cp" lean-kind="type" lean-manual="Char">code point</dfn> is a character.</p>
<p>A <dfn export id="t-list" lean-kind="type" lean-manual="List">list</dfn> is a sequence.</p>
<p>A <dfn export id="t-cursor" lean-kind="type" lean-manual="Nat">cursor</dfn> indexes a string.</p>
<p>A <dfn export id="t-byte-bag" lean-kind="type" lean-manual="SynthV9.ByteBag">byte bag</dfn> wraps bytes.</p>
<p>A <dfn export id="st-widget">widget</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="widget" id="f-widget-tag">tag</dfn></dt>
  <dd>A [=string=]. It is initially the empty string.</dd>
</dl>
<p>A <dfn export id="e-mode" lean-kind="type" lean-manual="SynthV9.ModeTag">mode tag</dfn> selects a mode.</p>
<p>The <dfn export id="c-default-mode" lean-kind="const" lean-manual="SynthV9.ModeTag.fast">default mode</dfn> is fast.</p>

<h2>Algorithms</h2>

<div algorithm lean-name="letBasedOnRange" lean-ret="Nat × Nat">
<p>To <dfn export id="op-let-based">classify range</dfn>, given <var>n</var> (a nonnegative integer):</p>
<ol>
  <li>Let <var>count</var> and <var>offset</var> be based on the range <var>n</var> is in:
    <dl class="switch">
      <dt>0 to 9</dt>
      <dd>1 and 10</dd>
      <dt>10 to 99</dt>
      <dd>2 and 100</dd>
      <dt>Otherwise</dt>
      <dd>3 and 1000</dd>
    </dl>
  </li>
  <li>Return (<var>count</var>, <var>offset</var>).</li>
</ol>
</div>

<div algorithm lean-name="paramVariants" lean-ret="Nat">
<p>To <dfn export id="op-param-variants">param variants</dfn>, given <var>input</var> (a [=string=]), <var>cursor</var> (a [=cursor=] for <var>input</var>), <var>base</var> (null or a [=widget=]) with default null, <var>alt</var> (a [=widget=] or null) with default null, <var>mode</var> (a [=mode tag=]) with default [=default mode=], <var>flag</var> (a boolean) with default false, <var>limit</var> (a nonnegative integer) with default 7, <var>prefix</var> (a [=string=]) with default the empty string, <var>items</var> (a [=list=] of [=string=]s) with default « », <var>extra</var> (null or a [=list=] of [=string=]s) with default null, and an optional <var>otherMode</var> (a [=mode tag=]):</p>
<ol>
  <li>If <var>flag</var> is true, then return <var>limit</var>.</li>
  <li>Return <var>cursor</var> + <var>limit</var>.</li>
</ol>
</div>

<div algorithm lean-name="splitInsideDfn" lean-ret="String">
<p>To <dfn export id="op-split-inside-dfn">split <var>input</var> (a [=string=]) on <var>delim</var> (a [=code point=])</dfn>:</p>
<ol>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<div algorithm lean-name="shiftByteBag" lean-ret="ByteBag">
<p>To <dfn export id="op-shift-bag">shift byte bag</dfn> <var>input</var> (a [=byte bag=]):</p>
<ol>
  <li>Return <var>input</var>.</li>
</ol>
</div>
</section>
""",
            shortname="synth-v9",
            extra_meta="Lean-Namespace: SynthV9\n",
        )
        lean_code, _, _ = compile_spec_text(bs_source, source_name="synth-v9.bs")

        # Verify `Let ... be based on` compiles via `switch_assign`.
        self.assertIn("def letBasedOnRange (n : Nat) : Nat × Nat := Id.run do", lean_code)
        self.assertIn("let (count, offset) := if", lean_code)

        # Verify every parameter-before-type signature + defaults + skipped nested `<var>input</var>`.
        self.assertIn("(_input : String)", lean_code)
        self.assertIn("(cursor : Nat)", lean_code)
        self.assertIn("(_base : Option Widget := none)", lean_code)
        self.assertIn("(_alt : Option Widget := none)", lean_code)
        self.assertIn("(_mode : ModeTag := SynthV9.ModeTag.fast)", lean_code)
        self.assertIn("(flag : Bool := false)", lean_code)
        self.assertIn("(limit : Nat := 7)", lean_code)
        self.assertIn('(_prefix_ : String := "")', lean_code)
        self.assertIn("(_items : List String := [])", lean_code)
        self.assertIn("(_extra : Option (List String) := none)", lean_code)
        self.assertIn("(_otherMode : Option ModeTag := none)", lean_code)
        # Ensure nested `<var>input</var>` inside `(a cursor for <var>input</var>)` was not emitted twice.
        param_sig = lean_code.split("def paramVariants")[1].split(":=")[0]
        self.assertEqual(param_sig.count("input"), 1)

        # Verify nested `<var>` inside `<dfn>` gets typed paren clauses.
        self.assertIn("def splitInsideDfn (input : String) (_delim : Char) : String := Id.run do", lean_code)

        # Verify declarative subject-type inference recognizes `<var>input</var> (a [=byte bag=])`.
        self.assertIn("def shiftByteBag (input : ByteBag) : ByteBag :=", lean_code)

        preamble = """
namespace SynthV9
inductive ModeTag where
  | fast
  | safe
  deriving DecidableEq, Repr, Inhabited

structure ByteBag where
  bytes : List UInt8
  deriving DecidableEq, Repr, Inhabited

def ByteBag.map (b : ByteBag) (f : UInt8 → UInt8) : ByteBag := ⟨b.bytes.map f⟩
end SynthV9
"""
        checks = """
namespace SynthV9
#guard letBasedOnRange 5 == (1, 10)
#guard letBasedOnRange 42 == (2, 100)
#guard letBasedOnRange 500 == (3, 1000)
#guard paramVariants "hi" 3 == 10
#guard paramVariants "hi" 3 (flag := true) (limit := 9) == 9
#guard splitInsideDfn "ok" ',' == "ok"
#guard shiftByteBag ⟨[0x41, 0x62]⟩ == ⟨[0x41, 0x62]⟩
end SynthV9
"""
        typecheck_lean(
            lean_code.replace("namespace SynthV9\n", preamble + "\nnamespace SynthV9\n", 1),
            checks=checks,
        )

    def test_param_before_type_fail_closed_cases(self) -> None:
        # 1. Unrecognized `with default` literal fails closed with line number.
        bad_lit = make_spec(
            """
<section id="s-bad-lit" lean>
<h2>Bad Default Lit</h2>
<div algorithm lean-name="badDefaultLit" lean-ret="Nat">
<p>To <dfn export id="op-bad-lit">bad default lit</dfn>, given <var>n</var> (a nonnegative integer) with default bogusValue:</p>
<ol><li>Return <var>n</var>.</li></ol>
</div>
</section>
""",
            shortname="bad-lit",
            extra_meta="Lean-Namespace: BadLit\n",
        )
        with self.assertRaises(CompileError) as ctx1:
            compile_spec_text(bad_lit, source_name="bad-lit.bs")
        self.assertIn("with default", str(ctx1.exception))
        self.assertGreater(ctx1.exception.line, 0)

        # 2. Unrecognized `with default` expression (`<var>items</var>'s bogusProp`) fails closed with line number.
        bad_expr = make_spec(
            """
<section id="s-bad-expr" lean>
<h2>Bad Default Expr</h2>
<div algorithm lean-name="badDefaultExpr" lean-ret="Nat">
<p>To <dfn export id="op-bad-expr">bad default expr</dfn>, given <var>items</var> (a list) and <var>to</var> (a nonnegative integer) with default <var>items</var>'s bogusProp:</p>
<ol><li>Return <var>to</var>.</li></ol>
</div>
</section>
""",
            shortname="bad-expr",
            extra_meta="Lean-Namespace: BadExpr\n",
        )
        with self.assertRaises(CompileError) as ctx2:
            compile_spec_text(bad_expr, source_name="bad-expr.bs")
        self.assertGreater(ctx2.exception.line, 0)

        # 3. Unbalanced `(` in parameter type clause fails closed with line number.
        unbalanced = make_spec(
            """
<section id="s-unbal" lean>
<h2>Unbalanced Paren</h2>
<div algorithm lean-name="unbalancedParam" lean-ret="String">
<p>To <dfn export id="op-unbal">unbalanced param</dfn>, given <var>input</var> (a string:</p>
<ol><li>Return <var>input</var>.</li></ol>
</div>
</section>
""",
            shortname="unbal",
            extra_meta="Lean-Namespace: Unbal\n",
        )
        with self.assertRaises(CompileError) as ctx3:
            compile_spec_text(unbalanced, source_name="unbal.bs")
        self.assertIn("Unbalanced '('", str(ctx3.exception))
        self.assertGreater(ctx3.exception.line, 0)


class TestWave3aHeadersAndPolymorphism(unittest.TestCase):
    """Wave 3a tests: P13, P11, P12a, P08 (`continue`), and P10 Part 2."""

    def test_continue_keyword_escaped(self) -> None:
        from b2l.dom import LEAN_KEYWORDS, sanitize_ident

        self.assertIn("continue", LEAN_KEYWORDS)
        self.assertEqual(sanitize_ident("continue"), "continue_")

    def test_p13_nonnegative_integer_and_fail_closed_default_paren(self) -> None:
        bs_source = make_spec(
            """
<section id="s-p13" lean>
<h2>P13 Headers</h2>
<div algorithm>
<p>To <dfn export id="op-add-one">add one</dfn>, given <var>n</var> (a nonnegative integer) with default 0, run these steps, which return a nonnegative integer:</p>
<ol><li>Return <var>n</var> + 1.</li></ol>
</div>
</section>
""",
            shortname="p13-ok",
            extra_meta="Lean-Namespace: SynthP13\n",
        )
        lean_code, _, _ = compile_spec_text(bs_source, source_name="p13-ok.bs")
        self.assertIn("def addOne (n : Nat := 0) : Nat", lean_code)

        bad_paren_default = make_spec(
            """
<section id="s-p13-bad" lean>
<h2>Bad Default Paren</h2>
<div algorithm>
<p>To <dfn export id="op-bad-def">bad def</dfn>, given <var>n</var> (a nonnegative integer) (default 0), run these steps, which return a nonnegative integer:</p>
<ol><li>Return <var>n</var>.</li></ol>
</div>
</section>
""",
            shortname="p13-bad",
            extra_meta="Lean-Namespace: SynthP13Bad\n",
        )
        with self.assertRaises(CompileError) as ctx:
            compile_spec_text(bad_paren_default, source_name="p13-bad.bs")
        self.assertIn("with default", str(ctx.exception))

    def test_p11_return_clauses_and_fail_closed_checks(self) -> None:
        # 1. `They return <T>:` with colon fails closed.
        bad_colon = make_spec(
            """
<section id="s-p11-colon" lean>
<h2>Bad Colon</h2>
<div algorithm>
<p>To <dfn export id="op-bad-colon">bad colon</dfn>, given <var>n</var> (a nonnegative integer), run these steps. They return a nonnegative integer:</p>
<ol><li>Return <var>n</var>.</li></ol>
</div>
</section>
""",
            shortname="p11-colon",
            extra_meta="Lean-Namespace: SynthP11Colon\n",
        )
        with self.assertRaises(CompileError) as ctx1:
            compile_spec_text(bad_colon, source_name="p11-colon.bs")
        self.assertIn("period", str(ctx1.exception))

        # 2. Untyped bare container return `They return a <a>bag</a>.` fails closed.
        bad_bare_ret = make_spec(
            """
<section id="s-p11-bare" lean>
<h2>Bad Bare Ret</h2>
<p>A <dfn export id="type-bag" lean-manual="List">bag</dfn> is a list.</p>
<div algorithm>
<p>To <dfn export id="op-bare-ret">bare ret</dfn>, given <var>xs</var> (a <a>bag</a> of <var>Elem</var>), run these steps. They return a <a>bag</a>.</p>
<ol><li>Return <var>xs</var>.</li></ol>
</div>
</section>
""",
            shortname="p11-bare",
            extra_meta="Lean-Namespace: SynthP11Bare\n",
        )
        with self.assertRaises(CompileError) as ctx2:
            compile_spec_text(bad_bare_ret, source_name="p11-bare.bs")
        self.assertIn("bare container", str(ctx2.exception))

        # 3. Option B: Undeclared mutation fails closed even under `Lean-Aliasing: no-aliasing`.
        bad_mut = make_spec(
            """
<section id="s-p11-mut" lean>
<h2>Undeclared Mutation</h2>
<p>To <dfn export id="op-bump" lean-manual="Nat.succ" lean-effect="mut-pos">bump</dfn> <var>pos</var> (a nonnegative integer).</p>
<div algorithm>
<p>To <dfn export id="op-undecl-mut">undecl mut</dfn>, given <var>pos</var> (a nonnegative integer), run these steps:</p>
<ol><li>Increase <var>pos</var> by 1.</li></ol>
</div>
</section>
""",
            shortname="p11-mut",
            extra_meta="Lean-Namespace: SynthP11Mut\n",
        )
        with self.assertRaises(CompileError) as ctx3:
            compile_spec_text(bad_mut, source_name="p11-mut.bs")
        self.assertIn("mutates a parameter in place", str(ctx3.exception))

    def test_p12a_prose_type_vars_typeclasses_and_p10_manual_inference(self) -> None:
        bs_source = make_spec(
            """
<section id="s-p12a" lean>
<h2>P12a Polymorphism</h2>
<p>A <dfn export id="type-bag" lean-manual="List">bag</dfn> is a list.</p>
<p>A <dfn export id="type-table" lean-manual="MapTable" lean-type="Type → Type → Type">table</dfn> is a map.</p>

<p>To <dfn export for=bag id="bag-size" lean-manual="List.length">size</dfn> <var>bag</var> (a <a>bag</a>), return a nonnegative integer.</p>
<p>To <dfn export for=bag id="bag-push" lean-manual="List.cons" lean-effect="mut-self">push</dfn> <var>item</var> (a value of type <var>Elem</var>) to <var>bag</var> (a <a>bag</a> of <var>Elem</var>).</p>
<p lean-needs-equality="Key">To <dfn export for=table id="table-lookup" lean-manual="Table.lookup">lookup</dfn> <var>key</var> (a value of type <var>Key</var>) in <var>tbl</var> (a <a>table</a> from <var>Key</var> to <var>Value</var>). They return nothing or a value of type <var>Value</var>.</p>
<div algorithm lean-needs-inhabited="Elem">
<p>To <dfn export id="op-id-bag">id bag</dfn>, given <var>xs</var> (a <a>bag</a> of <var>Elem</var>), run these steps, which return a <a>bag</a> of <var>Elem</var>:</p>
<ol><li>Return <var>xs</var>.</li></ol>
</div>
</section>
""",
            shortname="p12a-ok",
            extra_meta="Lean-Namespace: SynthP12a\n",
        )
        lean_code, manifest, _ = compile_spec_text(bs_source, source_name="p12a-ok.bs")
        syms = manifest["symbols"]
        # Omitted single-use `of <var>Elem</var>` + P10 Part 2 manual `<p>` inference
        self.assertEqual(syms["bag-size"]["return_type"], "Nat")
        self.assertEqual([p["name"] for p in syms["bag-size"]["params"]], ["Elem", "bag"])
        self.assertEqual(syms["bag-size"]["params"][1]["type"], "List Elem")
        # `mut-self` receiver-first reordering (`push item to bag` -> `(bag : List Elem) (item : Elem)`)
        self.assertEqual([p["name"] for p in syms["bag-push"]["params"]], ["Elem", "bag", "item"])
        self.assertEqual(syms["bag-push"]["return_type"], "List Elem")
        # `from Key to Value` + `lean-needs-equality="Key"` + `nothing or a value of type Value`
        self.assertEqual(syms["table-lookup"]["return_type"], "Option Value")
        self.assertIn("BEq Key", [p["type"] for p in syms["table-lookup"]["params"] if p.get("instance")])
        # `lean-needs-inhabited="Elem"` on compiled algorithm
        self.assertIn("def idBag {Elem : Type} [Inhabited Elem] (xs : List Elem) : List Elem", lean_code)


class TestWave3bBodiesContainersSerializers(unittest.TestCase):
    """Wave 3b tests: P01, P02, P03, P05, P06, P07, P14, P24, P25, P26, P23."""

    def test_p01_and_p02_fail_closed_checks(self) -> None:
        # 1. Bare unlinked `equals` fails closed (P01).
        bad_eq = make_spec(
            """
<section id="s-p01-eq" lean>
<h2>Bad Equals</h2>
<div algorithm>
<p>To <dfn export id="op-bad-eq">bad eq</dfn>, given <var>a</var> (a nonnegative integer) and <var>b</var> (a nonnegative integer), run these steps, which return a boolean:</p>
<ol><li>If <var>a</var> equals <var>b</var>, then return true.</li><li>Return false.</li></ol>
</div>
</section>
""",
            shortname="p01-eq",
            extra_meta="Lean-Namespace: SynthP01Eq\n",
        )
        with self.assertRaises(CompileError):
            compile_spec_text(bad_eq, source_name="p01-eq.bs")

        # 2. Inline `If` without `, then` fails closed (P02).
        bad_if = make_spec(
            """
<section id="s-p02-if" lean>
<h2>Bad If</h2>
<div algorithm>
<p>To <dfn export id="op-bad-if">bad if</dfn>, given <var>a</var> (a nonnegative integer), run these steps, which return a nonnegative integer:</p>
<ol><li>If <var>a</var> is 0, return 1.</li><li>Return <var>a</var>.</li></ol>
</div>
</section>
""",
            shortname="p02-if",
            extra_meta="Lean-Namespace: SynthP02If\n",
        )
        with self.assertRaises(CompileError) as ctx2:
            compile_spec_text(bad_if, source_name="p02-if.bs")
        self.assertIn(", then", str(ctx2.exception))

        # 3. 3+ `and`-joined inline actions fail closed (P02).
        bad_pack = make_spec(
            """
<section id="s-p02-pack" lean>
<h2>Bad Pack</h2>
<div algorithm>
<p>To <dfn export id="op-bad-pack">bad pack</dfn>, given <var>a</var> (a nonnegative integer), run these steps, which return a nonnegative integer:</p>
<ol><li>Let <var>x</var> be 0.</li><li>Set <var>x</var> to 1 and set <var>x</var> to 2 and return <var>x</var>.</li></ol>
</div>
</section>
""",
            shortname="p02-pack",
            extra_meta="Lean-Namespace: SynthP02Pack\n",
        )
        with self.assertRaises(CompileError) as ctx3:
            compile_spec_text(bad_pack, source_name="p02-pack.bs")
        self.assertIn("maximum 2", str(ctx3.exception))

    def test_p14_p24_p05_p23_p25_containers_and_switches(self) -> None:
        bs_source = make_spec(
            """
<section id="s-b3" lean>
<h2>Wave 3b Containers</h2>
<p>A <dfn export id="type-tag" lean-kind="predicate" lean-refined-type="Tag">tag</dfn> is a non-empty string.</p>
<p>An <dfn export id="const-empty-widget" lean-kind="const">empty widget</dfn> is the empty string.</p>
<p>A <dfn export id="type-widget" lean-kind="sum">widget</dfn> is one of the following:</p>
<ul>
  <li>a <a>tag</a></li>
  <li>an <a>empty widget</a></li>
</ul>
<p>A <dfn export id="type-mode" lean-kind="enum">tag mode</dfn> is "<dfn for="tag mode"><code>fast</code></dfn>" or "<dfn for="tag mode"><code>slow</code></dfn>".</p>
<div algorithm>
<p>To <dfn export id="op-check-widget">check widget</dfn>, given <var>w</var> (a <a>widget</a>) and <var>m</var> (a <a>tag mode</a>), run these steps, which return a string:</p>
<ol>
  <li>Let <var>out</var> be the empty string.</li>
  <li>
    <p>Switch on <var>w</var>:</p>
    <dl class=switch>
      <dt>a <a>tag</a></dt>
      <dd><p>Set <var>out</var> to <var>w</var>.</p></dd>
    </dl>
  </li>
  <li>
    <p>Switch on <var>m</var>:</p>
    <dl class=switch>
      <dt>"<a for="tag mode"><code>fast</code></a>"</dt>
      <dd><p>Return <var>out</var>.</p></dd>
      <dt>"<a for="tag mode"><code>slow</code></a>"</dt>
      <dd><p>Return the empty string.</p></dd>
    </dl>
  </li>
</ol>
</div>
</section>
""",
            shortname="wave3b-ok",
            extra_meta="Lean-Namespace: SynthW3b\n",
        )
        lean_code, _, _ = compile_spec_text(bs_source, source_name="wave3b-ok.bs")
        self.assertIn("structure Tag where", lean_code)
        self.assertIn("inductive Widget where", lean_code)
        self.assertIn("| tag (val : Tag)", lean_code)
        self.assertIn("| empty", lean_code)
        self.assertIn("instance : Coe Tag Widget := ⟨Widget.tag⟩", lean_code)
        self.assertIn("inductive TagMode where", lean_code)
        self.assertIn("| _ => pure ()", lean_code)
        self.assertIn("| .fast =>", lean_code)


class TestWave3cGrammarsP16(unittest.TestCase):
    """Wave 3c: P16 unified negative lookahead, folded lead-in optionals, and deleted measure/shortest_num rules."""

    def test_p16_unified_negative_lookahead_and_fail_closed_removed_grammar_forms(self) -> None:
        bs_source = make_spec(
            """
<section lean>
<h2>Grammars</h2>
<p>A <dfn export id="t-alpha" lean-kind="set" lean-type="Char">alpha cp</dfn> is a code point in the range U+0061 (a) to U+007A (z), inclusive.</p>
<p>A <dfn export id="g-seg" lean-kind="grammar" lean-name="ValidSeg">valid seg</dfn> is one or more [=alpha cp=]s.</p>
<p>A <dfn export id="g-body" lean-kind="grammar" lean-name="ValidBody">valid body</dfn> is zero or more [=alpha cp=]s, and must not start with U+0061 (a).</p>
<p>A <dfn export id="g-nodbl" lean-kind="grammar" lean-name="ValidNoDouble">valid no double</dfn> is zero or more [=alpha cp=]s, and not start with two U+0062 (b).</p>
<p>A <dfn export id="g-noseg" lean-kind="grammar" lean-name="ValidNoSeg">valid no seg</dfn> is zero or more [=alpha cp=]s, and must not start with: [=valid seg=].</p>
</section>
""",
            shortname="w3c-gram",
            extra_meta="Lean-Namespace: W3cGram\n",
        )
        lean_code, _, _ = compile_spec_text(bs_source, source_name="w3c-gram.bs")
        self.assertIn('startsWith "a" = false', lean_code)
        self.assertIn('startsWith "bb" = false', lean_code)
        self.assertIn("¬(∃ (leading : String) (rest : String), (ValidSeg leading) ∧ input = leading ++ rest)", lean_code)
        typecheck_lean(lean_code)

        # Fail closed on removed `shortest possible string` (Step 13/21/22).
        bad_shortest = make_spec(
            """
<section lean>
<h2>Bad Shortest</h2>
<p>A <dfn export id="dec-d" lean-kind="set" lean-type="Char">dec d</dfn> is a code point in the range U+0030 (0) to U+0039 (9), inclusive.</p>
<p>A <dfn export id="g-bad" lean-kind="grammar" lean-name="BadNum">bad num</dfn> is a shortest possible string of [=dec d=]s, representing a decimal number in the range 0 to 9, inclusive.</p>
</section>
""",
            shortname="bad-short",
            extra_meta="Lean-Namespace: BadShort\n",
        )
        with self.assertRaises(CompileError):
            compile_spec_text(bad_shortest, source_name="bad-short.bs")


class TestWave3dInvariantsAndUnifiedPropCompiler(unittest.TestCase):
    """Wave 3d: P21 `for=` invariant groups, P20 Design B' + Option.elim, P15 `∃!`, P18 `(updating ...)`, P19 preconditions & auto `Nonempty`."""

    def test_p20_p21_p15_p18_p19_compile_and_typecheck(self) -> None:
        bs_source = make_spec(
            """
<section lean>
<h2>Types & Grammars</h2>
<p>A <dfn export id="t-str" lean-kind="type" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="t-list" lean-kind="type" lean-manual="List">list</dfn> holds items.</p>
<p>A <dfn export id="t-alpha" lean-kind="set" lean-type="Char">alpha cp</dfn> is a code point in the range U+0061 (a) to U+007A (z), inclusive.</p>
<p>A <dfn export id="g-tok" lean-kind="grammar" lean-name="ValidTokString">valid tok string</dfn> is one or more [=alpha cp=]s.</p>

<p>A <dfn export id="st-item" lean-kind="struct" lean-name="ItemRec">item rec</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="item rec" id="f-item-name">name</dfn></dt>
  <dd>A [=string=], initially the empty string.</dd>
  <dt><dfn export for="item rec" id="f-item-note">note</dfn></dt>
  <dd>Null or a [=string=], initially null.</dd>
</dl>

<p>An [=item rec=]'s <dfn lean-invariant for="item rec" lean-name="ItemRec.Invariant">item invariants</dfn> are:</p>
<ul>
  <li><p class="invariant" id="inv-item-opt">Given <var>r</var> (an [=item rec=]), if <var>r</var>'s [=item rec/note=] is non-null, then <var>r</var>'s [=item rec/note=] is non-empty.</p></li>
</ul>

<div algorithm lean-name="bumpPos" lean-effect="mut-pos" lean-params="(input : String) (pos : Nat)" lean-ret="String">
<p>To <dfn export id="op-bump-pos">bump pos</dfn> given <var>input</var> and <var>pos</var>, updating <var>pos</var>:</p>
<ol>
  <li>Advance <var>pos</var> by 1.</li>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<p class="theorem" id="thm-p15-uniq" lean-name="tok_unique_parse">For any <var>x</var> (a [=valid tok string=]), there exists a unique <var>t</var> (a parse tree of a [=valid tok string=]) such that <var>t</var> renders to <var>x</var>.</p>
<p class="theorem" id="thm-p18-upd" lean-name="bumpPos_updates_pos">For any <var>input</var> (a [=string=]) and <var>pos</var> (a nonnegative integer), let <var>res</var> be the result of running [=bump pos=] with <var>input</var> and <var>pos</var> (updating <var>pos</var> to <var>pos'</var>); <var>res</var> = <var>input</var>.</p>
<p class="theorem" id="thm-p18-list" lean-name="guillemet_cons">For any <var>x</var> (a [=string=]), <var>x</var> prepended to « » = « <var>x</var> ».</p>
</section>
""",
            shortname="w3d-demo",
            extra_meta="Lean-Namespace: W3dDemo\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="w3d-demo.bs")
        try:
            lean_code, _ = compiler.compile()
            challenge_lean = compiler.render_challenge()
        finally:
            compiler.close()

        self.assertIn('Option.elim record.note True (fun note => note ≠ "")', lean_code)
        self.assertIn("∃! (t : ValidTokParseTree), t.render = x", challenge_lean)
        self.assertIn("let (res, pos') := (bumpPos input pos); res = input", challenge_lean)
        self.assertIn("x :: [] = [x]", challenge_lean)
        typecheck_lean(lean_code)

        # P20 Design B' fail-closed: `.invariant` without `Given <var> (a <type>), ...` raises CompileError.
        bad_inv = make_spec(
            """
<section lean>
<h2>Bad Inv</h2>
<p>A <dfn export id="st-w" lean-kind="struct" lean-name="Widget">widget</dfn> is a struct. It has the following items:</p>
<dl>
  <dt><dfn export for="widget" id="f-w-k">key</dfn></dt>
  <dd>A string, initially the empty string.</dd>
</dl>
<p class="invariant" id="inv-legacy">A [=widget=]'s [=widget/key=] is not the empty string.</p>
</section>
""",
            shortname="bad-p20",
            extra_meta="Lean-Namespace: BadP20\n",
        )
        with self.assertRaises(CompileError) as ctx:
            compile_spec_text(bad_inv, source_name="bad-p20.bs")
        self.assertIn("Given", str(ctx.exception))


class TestWave4aFixups(unittest.TestCase):
    """Spec-agnostic regression tests covering all Wave 4a compiler fixups (#1-#10)."""

    def test_wave4a_section_inheritance_ret_clauses_slice_p12a_p26_theorems_and_manual_assert(self) -> None:
        bs_source = make_spec(
            """
<section lean>
<h2>Text and Carriers</h2>
<p>A <dfn export id="t-glyph" lean-kind="type" lean-manual="W4a.GlyphStr">string</dfn> is a sequence of glyphs.</p>
<p>A <dfn export id="t-cp" lean-kind="type" lean-manual="Char">code point</dfn> is a character.</p>
<p>A <dfn export id="t-byte" lean-kind="type" lean-manual="UInt8">byte</dfn> is an 8-bit integer.</p>
<p>A <dfn export id="t-bseq" lean-kind="type" lean-manual="List UInt8">byte sequence</dfn> is a sequence of bytes.</p>
<p>A <dfn export id="set-small-byte">small byte</dfn> is a [=byte=] in the range 0x00 to 0x7F, inclusive.</p>
<p>A <dfn export id="set-small-cp">small code point</dfn> is a [=code point=] in the range U+0000 to U+007F, inclusive.</p>
<p>A <dfn export id="set-plain-cp" lean-value-type="Char">plain code point</dfn> is a [=code point=] in the range U+0001 to U+007F, inclusive.</p>
<p>A <dfn export id="pred-small-str" lean-refined-type="SmallStr" lean-params="{StrType CharType : Type} [StringLike StrType CharType] [CharLike CharType] (input : StrType)">small string</dfn> is a [=string=] whose [=code points=] are all [=small code points=].</p>

<!-- #5: StringLike return substitution for registered string carrier and List <carrier> -->
<div algorithm>
<p>To <dfn export id="op-echo-str" lean-params="{StrType CharType : Type} [StringLike StrType CharType] (input : StrType)">echo string</dfn> <var>input</var> (a [=string=]), run these steps. They return a [=string=].</p>
<ol>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-split-str" lean-params="{StrType CharType : Type} [StringLike StrType CharType] [CharLike CharType] (input : StrType) (delim : CharType)">split text</dfn> <var>input</var> (a [=string=]) on <var>delim</var> (a [=code point=]), run these steps. They return a [=list=] of [=strings=].</p>
<ol>
  <li>Let <var>out</var> be « <var>input</var> ».</li>
  <li>Return <var>out</var>.</li>
</ol>
</div>

<!-- #4: Off-by-one slice before `is` with closing `)` -->
<div algorithm>
<p>The <dfn export id="op-sub-len">segment</dfn> from <var>start</var> (a nonnegative integer) with length <var>len</var> (a nonnegative integer) within <var>text</var> (a [=string=]) is determined as follows. They return a [=string=].</p>
<ol>
  <li>Return <var>text</var>.</li>
</ol>
</div>

<p>The <dfn export id="op-sub-pos" lt="segment by positions">segment</dfn> from <var>start</var> (a nonnegative integer) to <var>end</var> (a nonnegative integer) within <var>text</var> (a [=string=]) is the [=segment=] from <var>start</var> with length <var>end</var> &minus; <var>start</var> within <var>text</var>. They return a [=string=].</p>

<!-- #10: Pass 1b5 infers leading Assert: precondition on lean-manual <ol> algorithms -->
<div algorithm>
<p>To <dfn export id="op-manual-decode" lean-manual="W4a.decodeSmall">decode small</dfn> <var>input</var> (a [=byte sequence=]), run these steps. They return a [=small string=].</p>
<ol>
  <li><p>Assert: all bytes in <var>input</var> are [=small bytes=].</p></li>
  <li><p>Return <var>input</var>.</p></li>
</ol>
</div>

<p>To <dfn export id="op-manual-encode" lean-manual="W4a.encodeSmall">encode small</dfn> <var>input</var> (a [=small string=]): return a [=byte sequence=].</p>

<!-- #9: Theorems: type_binders + proof_binders, bounded ∀, hyp_env precondition, unqualified same-spec manual, lean-value-type binder -->
<p class="theorem" id="thm-split-small" lean-name="splitText_preserves_small">For any <var>input</var> (a [=small string=]) and <var>delim</var> (a [=plain code point=]), for every <var>tok</var> in the result of running [=split text=] on <var>input</var> and <var>delim</var>, <var>tok</var> is a [=small string=].</p>
<p class="theorem" id="thm-decode-roundtrip" lean-name="encodeSmall_inverts_decodeSmall">For any <var>input</var> (a [=byte sequence=]) such that all bytes in <var>input</var> are [=small bytes=], the result of running [=encode small=] on the result of running [=decode small=] on <var>input</var> = <var>input</var>.</p>
</section>

<section lean>
<h2>Containers</h2>
<p>A <dfn export id="t-list" lean-kind="type" lean-manual="List">list</dfn> is a finite sequence of <dfn export for="list,bag,belt" id="t-item" lt="item" lean-ignore>items</dfn>.</p>
<p>A <dfn export id="t-bag" lt="bag" lean-kind="type" lean-manual="List" lean-type="Type → Type">bag</dfn> is a deduplicated list.</p>
<p>A <dfn export id="t-belt" lt="belt" lean-kind="type" lean-manual="W4a.Belt" lean-type="Type → Type">belt</dfn> is a FIFO list.</p>
<p>A <dfn export id="t-ledger" lt="ledger" lean-kind="type" lean-manual="W4a.Ledger" lean-type="Type → Type → Type">ledger</dfn> is an ordered mapping.</p>
<p lean-ignore>To <dfn export for="list" id="op-iter" lt="iterate|for each">iterate</dfn> over a list, use "For each".</p>
<p>To <dfn export for="list" id="op-list-append" lean-effect="mut-self" lean-manual="W4a.listAppend" lean-params="{Elem : Type} (list : List Elem) (item : Elem)" lean-ret="List Elem">append</dfn> <var>item</var> to <var>list</var>.</p>
<p>To <dfn export for="list" id="op-list-prepend" lean-effect="mut-self" lean-manual="W4a.listPrepend" lean-params="{Elem : Type} (list : List Elem) (item : Elem)" lean-ret="List Elem">prepend</dfn> <var>item</var> to <var>list</var>.</p>
<p>A [=list=] <dfn export for="list,bag" id="op-list-contains" lean-manual="W4a.listContains" lean-params="{Elem : Type} [BEq Elem] (list : List Elem) (item : Elem)" lean-ret="Bool" lt="contain|contains">contains</dfn> an item.</p>
<p>A [=list=]'s <dfn export for="list,bag,belt" id="op-list-size" lean-manual="W4a.listSize" lean-params="{Elem : Type} (list : List Elem)" lean-ret="Nat">size</dfn> is its length.</p>

<!-- #7: Bare container receiver on subject-first predicate -->
<p>A [=list=] <dfn export for="list,belt" id="op-list-empty" lt="is empty|is not empty">is empty</dfn> if its [=list/size=] is 0.</p>

<!-- #2 + #7: `They return` after earlier `return`, preserve `[Inhabited Elem]`, never pass `Elem` as value arg -->
<div algorithm>
<p>To <dfn export for="list" id="op-list-slice" lean-needs-inhabited="Elem">slice</dfn> <var>list</var> (a [=list=] of <var>Elem</var>), run these steps. They return a [=list=] of <var>Elem</var>.</p>
<ol>
  <li>Return <var>list</var>.</li>
</ol>
</div>
<p>To <dfn export for="list" id="op-list-clone" lean-needs-inhabited="Elem">clone</dfn> <var>list</var> (a [=list=] of <var>Elem</var>) is to return a [=list/slice=] of <var>list</var>. They return a [=list=] of <var>Elem</var>.</p>

<!-- #3 + #6: `<p>` `for each` with `They return ...` reaches #12b and stops header scan on `for each` ref -->
<p>To <dfn export for="list" id="op-list-reverse">reverse</dfn> <var>list</var> (a [=list=] of <var>Elem</var>) is to create a new [=list=] <var>reversed</var> and, [=list/for each=] <var>item</var> of <var>list</var>, [=list/prepend=] <var>item</var> to <var>reversed</var>. They return a [=list=] of <var>Elem</var>.</p>

<!-- #8: `queueDequeue` returns `(some item, belt)` matching `Option Elem × Belt Elem` -->
<div algorithm>
<p>To <dfn export for="belt" id="op-belt-dequeue" lean-effect="mut-self" lean-needs-inhabited="Elem">dequeue</dfn> from <var>belt</var> (a [=belt=] of <var>Elem</var>), run these steps. They return nothing or an <var>Elem</var> item.</p>
<ol>
  <li>If <var>belt</var> [=belt/is empty=], then return nothing.</li>
  <li>Let <var>item</var> be <var>belt</var>'s first [=belt/item=].</li>
  <li>Remove <var>belt</var>'s first [=belt/item=].</li>
  <li>Return <var>item</var>.</li>
</ol>
</div>

<!-- #7: Subject-first possessive (`ledger`'s size) + bare 2-arg container predicate -->
<p>To <dfn export for="ledger" id="op-ledger-keys" lean-manual="W4a.ledgerKeys" lean-params="{Key Value : Type} (ledger : Ledger Key Value)" lean-ret="List Key">get the keys</dfn> of <var>ledger</var>.</p>
<p>A [=ledger=]'s <dfn export for="ledger" id="op-ledger-size" lean-ret="Nat">size</dfn> is the [=list/size=] of the result of running [=ledger/get the keys=] on the ledger.</p>
<p>A [=ledger=] <dfn export for="ledger" id="op-ledger-empty" lt="is empty">is empty</dfn> if its [=ledger/size=] is 0.</p>
</section>

<!-- #1 + #8: Section-inherited `lean-needs-equality` reflected onto non-generic dfn + `bagAppend` receiver-first mut-self inline if -->
<section lean lean-needs-equality="Elem">
<h2>Bags</h2>
<p>To <dfn export for="bag" id="op-bag-append" lean-effect="mut-self">append</dfn> <var>item</var> (of type <var>Elem</var>) to <var>bag</var> (a [=bag=] of <var>Elem</var>): if <var>bag</var> does not [=bag/contain=] <var>item</var>, then [=list/append=] <var>item</var> to <var>bag</var>.</p>
<p>The <dfn export id="op-span" lean-manual="W4a.spanRange">span</dfn> <var>n</var> (a nonnegative integer) to <var>m</var> (a nonnegative integer) returns a [=list=] of nonnegative integers.</p>
</section>
""",
            shortname="w4a-demo",
            extra_meta="Lean-Namespace: W4a\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="w4a-demo.bs")
        try:
            lean_code, manifest = compiler.compile()
            challenge_lean = compiler.render_challenge()
        finally:
            compiler.close()

        # #1: Section-inherited `lean-needs-equality="Elem"` did not error on `op-span` (no `Elem`).
        self.assertIn("op-span", manifest["symbols"])
        # #2 + #7: `listClone` preserves `[Inhabited Elem]`, returns `List Elem`, and does NOT pass `Elem` as value arg.
        self.assertIn("def listClone {Elem : Type} [Inhabited Elem] (list : List Elem) : List Elem :=", lean_code)
        self.assertIn("listSlice list", lean_code)
        self.assertNotIn("listSlice list Elem", lean_code)
        # #3 + #6: `listReverse` reaches #12b (not #11b) and does not pull `item`/`reversed` into params.
        self.assertIn("def listReverse {Elem : Type} (list : List Elem) : List Elem :=", lean_code)
        # #4: `segmentByPositions` does not fail with `Unbalanced '('`.
        self.assertIn("def segmentByPositions (start : Nat) (end_ : Nat) (text : GlyphStr) : GlyphStr :=", lean_code)
        # #5: `echoString` returns `StrType`, `splitText` returns `List StrType`.
        self.assertIn("def echoString {StrType : Type} {CharType : Type} [StringLike StrType CharType] (input : StrType) : StrType :=", lean_code)
        self.assertIn("def splitText {StrType : Type} {CharType : Type} [StringLike StrType CharType] [CharLike CharType] (input : StrType) (_delim : CharType) : List StrType :=", lean_code)
        # #7: Subject-first container predicate & possessive size infer implicit type vars.
        self.assertIn("def listIsEmpty {Elem : Type} (value : List Elem) : Bool :=", lean_code)
        self.assertIn("def ledgerSize {Key : Type} {Value : Type} (ledger : Ledger Key Value) : Nat :=", lean_code)
        self.assertIn("def ledgerIsEmpty {Key : Type} {Value : Type} (value : Ledger Key Value) : Bool :=", lean_code)
        # #8: `bagAppend` has receiver-first order `(bag : List Elem) (item : Elem)`, `[BEq Elem]`, and returns `bag` (not `item`).
        self.assertIn("def bagAppend {Elem : Type} [BEq Elem] (bag : List Elem) (item : Elem) : List Elem :=", lean_code)
        self.assertIn("return bag", lean_code)
        self.assertNotIn("return item", lean_code.split("def bagAppend", 1)[1].split("def ", 1)[0])
        # #8: `beltDequeue` returns `(some item, belt)` matching `(Option Elem) × (Belt Elem)`.
        belt_block = lean_code.split("def beltDequeue", 1)[1].split("def ", 1)[0]
        self.assertIn("some (item)", belt_block)
        self.assertIn("(none, belt)", belt_block)
        # #9: `type_binders + proof_binders` order, bounded `∀`, `precondition` hyp reuse, unqualified same-spec manual.
        self.assertIn(
            "public theorem splitText_preserves_small (input : String) (delim : Char) (inputValid : isSmallString input = true) : ∀ tok ∈ splitText input delim, isSmallString tok = true := by",
            challenge_lean,
        )
        self.assertIn(
            "public theorem encodeSmall_inverts_decodeSmall (input : List UInt8) (precondition : (input).all isSmallByte = true) : encodeSmall (decodeSmall input) = input := by",
            challenge_lean,
        )
        self.assertNotIn("W4a.encodeSmall", challenge_lean)
        self.assertNotIn("W4a.decodeSmall", challenge_lean)
        # #10: Pass 1b5 inferred leading `Assert:` proof param on `lean-manual` `<ol>` algorithm `decodeSmall`.
        decode_params = manifest["symbols"]["op-manual-decode"]["params"]
        self.assertEqual(len(decode_params), 2)
        self.assertEqual(decode_params[1]["name"], "precondition")
        self.assertIn("isSmallByte", decode_params[1]["type"])

    def test_wave4b_switch_measure_and_fol_fixes(self) -> None:
        """Regression test for Wave 4b spec-agnostic fixes: nested `<dl class=switch>` in `<dd>`,
        enum arg in `and` list not split as error-record, multi-hop possessive in call arg,
        parameterized ctor match guard, `linked_measure` runtime guard, parameterized container
        binder in `For any`, 3-item `(updating ...)`, and relational `Prop` without `= true`."""
        bs_source = make_spec(
            """
<p>A <dfn export id="t-list" lean-manual="List">list</dfn> is a sequence.</p>
<p>A <dfn export id="t-tray" lean-manual="W4b.Tray" lean-type="List">tray</dfn> is a type of [=list=].</p>
<p>A <dfn export id="t-tok" lean-manual="UInt8">token</dfn> is an 8-bit value.</p>
<p>A <dfn export id="t-tag" lean-manual="Char">tag</dfn> is a character.</p>
<p>A <dfn export id="op-tag-val" for="tag" lean-manual="W4b.tagVal" lean-params="(t : Char)" lean-ret="Nat">numeric value</dfn> is a number.</p>
<p>A <dfn export id="op-fmt" lean-manual="W4b.fmtNum" lean-params="(n : Nat)" lean-ret="List UInt8">format num</dfn> formats a number.</p>
<p>A <dfn export id="c-done" lean-manual="W4b.StepOut.done">done</dfn>, <dfn export id="c-fault" lean-manual="W4b.StepOut.fault">fault</dfn>, or <dfn export id="c-keep" lean-manual="W4b.StepOut.keep">keep</dfn> outcome.</p>
<p>A <dfn export id="op-rank" lean-kind="algorithm" lean-manual="W4b.Runner.rank">remaining steps</dfn> measure on an input [=tray=].</p>
<p>A <dfn lean-kind="enum" id="e-policy">fault policy</dfn> is "<dfn value for="fault policy"><code>skip</code></dfn>" or "<dfn value for="fault policy"><code>abort</code></dfn>".</p>
<p>To <dfn export id="op-take" lean-manual="W4b.takeOne" lean-params="{A : Type} (q : Tray A)" lean-ret="Option A × Tray A">take one</dfn> from <var>q</var> (a [=tray=]): return it.</p>
<p>To <dfn export id="op-put" lean-effect="mut-self" lean-manual="W4b.putVal" lean-params="{A B : Type} (q : Tray A) (v : B)" lean-ret="Tray A">put</dfn> <var>v</var> to <var>q</var> (a [=tray=]): append it.</p>

<div algorithm lean-params="{R A B : Type} (item : Option A) (runner : R) (src : Tray A) (dst : Tray B) (policy : FaultPolicy)" lean-ret="StepOut B × Tray A × Tray B × R">
<p>To <dfn export id="op-step-one">step one</dfn> given <var>item</var>, <var>runner</var>, <var>src</var>, <var>dst</var>, and <var>policy</var>, updating <var>src</var>, <var>dst</var>, and <var>runner</var>:</p>
<ol>
  <li><p>Let <var>out</var> be [=fault=].</p></li>
  <li>
    <p>Switch on <var>out</var> and run the associated steps:</p>
    <dl class=switch>
      <dt>[=done=]</dt>
      <dd><p>Return <var>out</var>.</p></dd>
      <dt>a [=fault=]</dt>
      <dd>
        <p>Switch on <var>policy</var> and run the associated steps:</p>
        <dl class=switch>
          <dt>"<a value for="fault policy"><code>skip</code></a>"</dt>
          <dd><p>[=put=] the result of [=format num=] given <var>out</var>'s [=tag=]'s <a for="tag">numeric value</a> to <var>dst</var>.</p></dd>
          <dt>"<a value for="fault policy"><code>abort</code></a>"</dt>
          <dd><p>Return <var>out</var>.</p></dd>
        </dl>
      </dd>
    </dl>
  </li>
  <li><p>Return [=keep=].</p></li>
</ol>
</div>

<div algorithm lean-params="{R A B : Type} (runner : R) (src : Tray A) (dst : Tray B) (policy : FaultPolicy)" lean-ret="StepOut B × Tray A × Tray B × R">
<p>To <dfn export id="op-drive">drive tray</dfn> given <var>runner</var>, <var>src</var>, <var>dst</var>, and <var>policy</var>, updating <var>src</var>, <var>dst</var>, and <var>runner</var>:</p>
<ol>
  <li>
    <p>While true:</p>
    <p class=note>Termination: each continuing iteration strictly decreases <var>runner</var>'s [=remaining steps=] on <var>src</var>.</p>
    <ol>
      <li><p>Let <var>item</var> be the result of [=take one=] from <var>src</var>.</p></li>
      <li><p>Let <var>res</var> be the result of [=step one=] with <var>item</var>, <var>runner</var>, <var>src</var>, <var>dst</var>, and <var>policy</var>.</p></li>
      <li><p>If <var>res</var> is not [=keep=], then return <var>res</var>.</p></li>
    </ol>
  </li>
</ol>
</div>

<div algorithm lean-params="(runner : DummyRunner) (src : Tray UInt8) (dst : Tray UInt8)" lean-ret="Tray UInt8">
<p>To <dfn export id="op-run-skip">run skip</dfn> given <var>runner</var>, <var>src</var>, and <var>dst</var>:</p>
<ol>
  <li><p>[=drive tray=] with <var>runner</var>, <var>src</var>, <var>dst</var>, and "<a value for="fault policy"><code>skip</code></a>".</p></li>
  <li><p>Return <var>dst</var>.</p></li>
</ol>
</div>

<p class=theorem id="thm-drive-done" lean-name="drive_finishes">For any <var>runner</var> (a [=tray=] of [=tokens=]) and <var>src</var> (a [=tray=] of [=tokens=]) and <var>dst</var> (a [=tray=] of [=tokens=]), let <var>res</var> be the result of [=drive tray=] with <var>runner</var>, <var>src</var>, <var>dst</var>, and "<a value for="fault policy"><code>skip</code></a>" (updating <var>src</var> to <var>rem</var>, <var>dst</var> to <var>finalDst</var>, and <var>runner</var> to <var>finalRunner</var>); <var>res</var> is [=done=] and <var>rem</var> is non-empty and for every <var>tok</var> in <var>finalDst</var>, <var>tok</var> is greater than or equal to 0x80.</p>
""",
            shortname="w4b-demo",
            extra_meta="Lean-Namespace: W4b\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="w4b-demo.bs")
        try:
            lean_code, _ = compiler.compile()
            challenge_lean = compiler.render_challenge()
        finally:
            compiler.close()

        # 1. Nested `<dl class=switch>` in `<dd>` + multi-hop possessive in call arg (`tagVal ...`).
        self.assertIn("match policy with", lean_code)
        self.assertIn("W4b.fmtNum (W4b.tagVal", lean_code)
        # 2. Parameterized ctor match guard + `linked_measure` runtime decrease guard.
        self.assertIn("match res with | .keep => false | _ => true", lean_code)
        self.assertIn("if _measureDecreased : (W4b.Runner.rank runner src) < _prevMeasure then", lean_code)
        # 3. Enum arg at end of `, and "<policy>"` not split as `recordError`.
        self.assertNotIn("recordError", lean_code)
        self.assertIn("driveTray runner src dst FaultPolicy.skip", lean_code)
        # 4. Parameterized container binder, 3-item `(updating ...)`, `rem ≠ []`, and relational `Prop` without `= true`.
        self.assertIn("(src : Tray UInt8)", challenge_lean)
        self.assertIn("let (res, rem, finalDst, finalRunner) := (driveTray runner src dst FaultPolicy.skip);", challenge_lean)
        self.assertIn("(rem ≠ [])", challenge_lean)
        self.assertIn("∀ tok ∈ finalDst, (tok.toNat) ≥ 0x80", challenge_lean)
        self.assertNotIn("≥ 0x80)) = true", challenge_lean)

    def test_wave3e_compiler_grammar_stmt_expr_fixes(self) -> None:
        """Wave 3e: manual-alias invariant subject resolution, `the result of` fresh-alloc &
        value-return mutation gating, linked error tail in `record_error`, manual grammar ref,
        refined-type `as a(n)`, `that is neither ... nor`, `the value of <var>`, `floor(...)`,
        transparent `Function.id` possessive, and `satisfy <predicate>`."""
        bs_source = make_spec(
            """
<section lean>
<h2>Types and Predicates</h2>
<p>A <dfn export id="t-cp" lean-kind="type" lean-manual="Char">code point</dfn> is a character.</p>
<p>A <dfn export id="t-u32" lean-kind="type" lean-manual="UInt32">uint32</dfn> is a 32-bit unsigned integer.</p>
<p>A <dfn export id="t-id-prop" lean-kind="type" lean-manual="Function.id">identity view</dfn> is a transparent view.</p>
<p>A <dfn export id="set-hex">hex digit</dfn> is a [=code point=] in the range U+0030 (0) to U+0039 (9), inclusive.</p>
<p>A <dfn export id="pred-tidy" lean-refined-type="TidyLabel">tidy label</dfn> is a string whose [=code points=] are all [=hex digits=].</p>
<p>A <dfn export id="pred-nonzero" lean-manual="W3e.isNonZero" lean-params="(n : Nat)" lean-ret="Bool">nonzero check</dfn> holds when <var>n</var> is nonzero.</p>
<p>A <dfn export id="e-err" lean-kind="enum">validation error</dfn> is "<dfn value for="validation error" id="err-bad-tok"><code>bad-token</code></dfn>".</p>
<p>A <dfn export id="t-widget" lean-kind="struct">widget</dfn> has:</p>
<dl>
  <dt><dfn export for="widget" id="f-widget-tag">tag</dfn></dt>
  <dd><p>A string, initially the empty string.</p></dd>
  <dt><dfn export for="widget" id="f-widget-code">code</dfn></dt>
  <dd><p>A [=uint32=], initially 0.</p></dd>
</dl>
<p>An <dfn export id="t-anchor-widget" lean-kind="type" lean-manual="W3e.Widget">anchor widget</dfn> is a [=widget=] used as an anchor.</p>

<p class=invariant id="inv-widget-tag">Given <var>widget</var> (a [=widget=]), <var>widget</var>'s [=widget/tag=] is non-empty.</p>
<p>A [=widget=]'s <dfn lean-invariant for="widget" id="inv-widget-group">invariants</dfn> are:</p>
<ul>
  <li><a href="#inv-widget-tag">non-empty tag</a></li>
</ul>
<p>An [=anchor widget=]'s <dfn lean-invariant for="anchor widget" lean-name="AnchorWidgetInvariant" id="inv-anchor-group">invariants</dfn> are:</p>
<ul>
  <li><a for="widget">invariants</a></li>
</ul>
</section>

<section lean lean-kind="grammar">
<h2>Grammar</h2>
<p>A <dfn export id="g-leaf" lean-kind="grammar" lean-manual="W3e.ValidLeafString">valid leaf string</dfn> is a leaf.</p>
<p>A <dfn export id="g-box">valid box string</dfn> is a [=valid leaf string=] followed by U+003A (:).</p>
</section>

<section lean>
<h2>Algorithms</h2>
<p>To <dfn export id="op-make-copy" lean-manual="W3e.makeCopy" lean-params="(w : Widget)" lean-ret="Widget">make copy</dfn> of <var>w</var> (a [=widget=]): return a copy.</p>

<div algorithm>
<p>To <dfn export id="op-process-widget">process widget</dfn> <var>w</var> (a [=widget=]), run these steps. They return a [=widget=].</p>
<ol>
  <li><p>Let <var>copy</var> be the result of [=make copy=] on <var>w</var>.</p></li>
  <li><p>Set <var>copy</var>'s [=widget/tag=] to "<code>ok</code>".</p></li>
  <li><p>Return <var>copy</var>.</p></li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-check-label">check label</dfn> <var>input</var> (a string), run these steps. They return failure or a [=tidy label=].</p>
<ol>
  <li><p>If <var>input</var>'s [=identity view=] contains a [=code point=] that is neither a [=hex digit=] nor U+003A (:), then <a value for="validation error">bad-token</a> [=validation error=] and return failure.</p></li>
  <li><p>Return <var>input</var> as a [=tidy label=].</p></li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-shift-code">shift code</dfn> <var>code</var> (a [=uint32=]), run these steps. They return a nonnegative integer.</p>
<ol>
  <li><p>Let <var>n</var> be the value of <var>code</var>.</p></li>
  <li><p>Set <var>n</var> to floor(<var>n</var> / 256).</p></li>
  <li><p>Return <var>n</var>.</p></li>
</ol>
</div>

<p class=theorem id="thm-pred-satisfy" lean-name="shiftCode_satisfies_check">For any <var>code</var> (a [=uint32=]), the result of [=shift code=] on <var>code</var> satisfies [=nonzero check=] or the result of [=shift code=] on <var>code</var> does not satisfy [=nonzero check=].</p>
</section>
""",
            shortname="w3e-core",
            extra_meta="Lean-Namespace: W3e\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="w3e-core.bs")
        try:
            lean_code, _ = compiler.compile()
            challenge_lean = compiler.render_challenge()
        finally:
            compiler.close()

        # 1. `_resolve_for_subject` chased `anchor widget` (`lean-manual="W3e.Widget"`) to local `Widget`.
        self.assertIn("def AnchorWidgetInvariant (record : Widget) : Prop :=", lean_code)
        # 2. `Let copy be the result of makeCopy w` did not trip undeclared-mutation check.
        self.assertIn("def processWidget (w : Widget) : Widget :=", lean_code)
        # 3. Linked `<a>bad-token</a> <a>validation error</a>` compiled to `recordError .badToken`.
        self.assertIn("recordError .badToken", lean_code)
        # 4. `manual_ref` in grammar rule emitted `W3e.ValidLeafString`.
        self.assertIn("def ValidBoxString (input : String) : Prop :=", lean_code)
        self.assertIn("W3e.ValidLeafString", lean_code)
        # 5. `that is neither <A> nor <B>`, transparent `Function.id` possessive, and `as a <refined-type>`.
        self.assertIn("!(isHexDigit char) && char != ':'", lean_code)
        self.assertNotIn("Function.id", lean_code)
        self.assertIn("(TidyLabel.mk input", lean_code)
        # 6. `the value of <code>` -> `(code.toNat)` and `floor(n / 256)` -> `(n / 256)`.
        self.assertIn("let n := (code.toNat)", lean_code)
        self.assertIn("(n / 256)", lean_code)
        # 7. `<lhs> [does not] satisfy <predicate>`.
        self.assertIn("isNonZero (shiftCode code) = true", challenge_lean)
        self.assertIn("isNonZero (shiftCode code) = false", challenge_lean)

    def test_wave3e_prop_compiler_outcomes_bullets_sm_and_types(self) -> None:
        """Wave 3e: parser outcome clauses, bulleted `<div class=theorem>`, state-machine
        `For any` calls with `has_inv_witness`, `relative to <base>`
        grammar binders & `ParseTree` threading, and `a <T1> or a <T2>` -> `Sum T1 T2`."""
        bs_source = make_spec(
            """
<section lean>
<h2>Types, Invariants, and Grammars</h2>
<p>A <dfn export id="t-widget" lean-kind="struct">widget</dfn> has:</p>
<dl>
  <dt><dfn export for="widget" id="f-widget-tag">tag</dfn></dt>
  <dd><p>A string, initially the empty string.</p></dd>
</dl>
<p>A <dfn export id="t-badge" lean-kind="struct">badge</dfn> has:</p>
<dl>
  <dt><dfn export for="badge" id="f-badge-id">id</dfn></dt>
  <dd><p>A nonnegative integer, initially 0.</p></dd>
</dl>
<p>An <dfn export id="t-anchor" lean-kind="type" lean-manual="W3eProp.Widget">anchor</dfn> is a [=widget=].</p>
<p>A <dfn export id="e-err" lean-kind="enum">parse error</dfn> is "<dfn value for="parse error" id="err-bad"><code>bad-input</code></dfn>".</p>
<p class=invariant id="inv-w-tag">Given <var>widget</var> (a [=widget=]), <var>widget</var>'s [=widget/tag=] is non-empty.</p>
<p>A [=widget=]'s <dfn lean-invariant for="widget" lean-name="Widget.Invariant" id="inv-w-group">invariants</dfn> are:</p>
<ul>
  <li><a href="#inv-w-tag">non-empty tag</a></li>
</ul>
<p class=invariant id="inv-a-extra">Given <var>anchor</var> (an [=anchor=]), <var>anchor</var>'s [=widget/tag=] is not "<code>x</code>".</p>
<p>An [=anchor=]'s <dfn lean-invariant for="anchor" lean-name="AnchorInvariant" id="inv-a-group">invariants</dfn> are:</p>
<ul>
  <li><a for="widget">invariants</a></li>
  <li><a href="#inv-a-extra">not x</a></li>
</ul>
</section>

<section lean lean-kind="grammar">
<h2>Grammar</h2>
<p>A <dfn export id="g-rel" lean-context-params="(base : Option Widget)">valid relative string</dfn> is U+0061 (a).</p>
</section>

<section lean>
<h2>Parsers and Theorems</h2>
<p>To <dfn export id="op-parse-widget" lean-effect="parse" lean-manual="W3eProp.parseWidget" lean-params="(input : String) (flag : Bool)" lean-ret="ParseOutcome ParseError Widget">parse widget</dfn> <var>input</var> (a string) and <var>flag</var> (a boolean): parse it.</p>
<p>To <dfn export id="op-format-either" lean-manual="W3eProp.formatEither" lean-params="(item : Sum Widget Badge)" lean-ret="String">format either</dfn> <var>item</var> (a [=widget=] or a [=badge=]): format it.</p>
<p>To <dfn export id="op-sm-parse" lean-kind="state-machine" lean-manual="W3eProp.smParse" lean-params="(input : String) (base : Option Widget)" lean-ret="Bikeshed2Lean.StateMachineResult ParseError Widget">sm parse</dfn> <var>input</var> (a string) and <var>base</var> (null or a [=widget=]): run state machine.</p>

<p class=theorem id="thm-parse-outcome-ok" lean-name="parseWidget_zero_errors">For any <var>input</var> (a string) and <var>flag</var> (a boolean), running [=parse widget=] on <var>input</var> and <var>flag</var> succeeds with no [=parse errors=] if and only if <var>input</var> is non-empty.</p>

<div class=theorem id="thm-bulleted-valid" lean lean-name="parseWidget_valid">
 <p>For any <var>input</var> (a string), <var>flag</var> (a boolean), and <var>widget</var> (a [=widget=]), if running [=parse widget=] on <var>input</var> and <var>flag</var> returns <var>widget</var> (with or without [=parse errors=]), then:</p>
 <ul class=brief>
  <li><p><var>widget</var> satisfies the <a for="widget">invariants</a>; and</p></li>
  <li><p>if <var>flag</var> is true, then <var>widget</var>'s [=widget/tag=] is non-empty.</p></li>
 </ul>
</div>

<p class=theorem id="thm-rel-unique" lean-name="validRelativeString_has_unique_parse_tree">For any <var>base</var> (null or a [=widget=]) and <var>input</var> (a [=valid relative string=] relative to <var>base</var>), there exists a unique <var>tree</var> (a parse tree of a [=valid relative string=]) such that <var>tree</var> renders to <var>input</var>.</p>

<p class=theorem id="thm-sum-type" lean-name="formatEither_nonempty">For any <var>item</var> (a [=widget=] or a [=badge=]), the result of [=format either=] on <var>item</var> is non-empty.</p>

<p class=theorem id="thm-sm-preserves" lean-name="smParse_preserves_anchor">For any <var>input</var> (a string), <var>base</var> (null or a [=widget=]), and <var>out</var> (a [=widget=]) such that if <var>base</var> is non-null, then <var>base</var> satisfies the <a for="anchor">invariants</a>, if running [=sm parse=] on <var>input</var> and <var>base</var> returns <var>out</var> (with or without [=parse errors=]), then <var>out</var> satisfies the <a for="anchor">invariants</a>.</p>
</section>
""",
            shortname="w3e-prop",
            extra_meta="Lean-Namespace: W3eProp\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="w3e-prop.bs")
        try:
            # Compile declarations first, then attach `has_inv_witness` metadata on `op-sm-parse`
            # (simulating a compiled invariant-carrying state machine) before rendering challenges.
            compiler.compile()
            sm_sym = compiler.registry.local_symbols["op-sm-parse"]
            sm_sym.unit_meta = {
                "has_inv_witness": True,
                "inv_driver_name": "smParseWith",
                "inv_bundle_name": "smParseWith_Invariants",
                "primary_env_field": "widget",
                "inv_pre_params": [
                    ParamSpec(name="baseValid", type="Option.elim base True Widget.Invariant"),
                ],
            }
            compiler.compiled_theorems = compile_theorems(
                compiler.loaded.root,
                compiler.registry,
                compiler.ignored,
                source_name="w3e-prop.bs",
                namespace="W3eProp",
            )
            challenge_lean = compiler.render_challenge()
        finally:
            compiler.close()

        # 1. Parser outcome `succeeds with no <error-ref>`.
        self.assertIn(
            "((∃ parsed, parseWidget input flag = ⟨some parsed, []⟩)) ↔ (input ≠ \"\")",
            challenge_lean,
        )
        # 2. Bulleted `<div class=theorem>` + `returns <var> (with or without <error-ref>)`.
        self.assertIn(
            "((∃ errors, parseWidget input flag = ⟨some widget, errors⟩) → (Widget.Invariant widget) ∧ ((flag = true → widget.tag ≠ \"\")))",
            challenge_lean,
        )
        # 3. `a <G> relative to <base>` + `ParseTree` context threading.
        self.assertIn(
            "public theorem validRelativeString_has_unique_parse_tree (base : Option Widget) (input : String) (inputValid : ValidRelativeString base input) : ∃! (tree : ValidRelativeParseTree base), tree.render = input := by",
            challenge_lean,
        )
        # 4. `a <T1> or a <T2>` -> `Sum T1 T2`.
        self.assertIn(
            "public theorem formatEither_nonempty (item : Sum Widget Badge) : (formatEither item) ≠ \"\" := by",
            challenge_lean,
        )
        # 5. State-machine `For any` call: `(invariants : smParseWith_Invariants)`,
        #    `StateMachineResult.toParseOutcome (·.widget)`, and `AnchorInvariant -> Widget.Invariant` `.1` projection.
        self.assertIn("(invariants : smParseWith_Invariants)", challenge_lean)
        self.assertIn(
            "Bikeshed2Lean.StateMachineResult.toParseOutcome (·.widget) (smParseWith invariants input base)",
            challenge_lean,
        )

    def test_wave3e_bulleted_theorem_fail_closed(self) -> None:
        """Negative tests: `<div class=theorem>` must fail closed on 2 independent `<p>` blocks
        and on any descendant `lean` opt-in attribute inside `<ul><li>`."""
        bs_two_p = make_spec(
            """
<section lean>
<div class=theorem id="thm-two-p" lean lean-name="bad_two_p">
 <p>For any <var>x</var> (a string), <var>x</var> = <var>x</var>.</p>
 <p>For any <var>y</var> (a string), <var>y</var> = <var>y</var>.</p>
</div>
</section>
""",
            shortname="w3e-neg1",
            extra_meta="Lean-Namespace: W3eNeg1\n",
        )
        compiler1 = SpecCompiler(content=bs_two_p, source_name="w3e-neg1.bs")
        try:
            with self.assertRaises(CompileError) as ctx1:
                compiler1.compile()
            self.assertIn("must contain a single `<p>` or `<li>` item", str(ctx1.exception))
        finally:
            compiler1.close()

        bs_nested_lean = make_spec(
            """
<section lean>
<div class=theorem id="thm-nested-lean" lean lean-name="bad_nested_lean">
 <p>For any <var>x</var> (a string):</p>
 <ul class=brief>
  <li lean><p><var>x</var> = <var>x</var>.</p></li>
 </ul>
</div>
</section>
""",
            shortname="w3e-neg2",
            extra_meta="Lean-Namespace: W3eNeg2\n",
        )
        with self.assertRaises(CompileError) as ctx2:
            compiler2 = SpecCompiler(content=bs_nested_lean, source_name="w3e-neg2.bs")
            try:
                compiler2.compile()
            finally:
                compiler2.close()
        self.assertIn("Lean opt-in attributes are not allowed on descendants", str(ctx2.exception))


class TestWave3fCompilerFixes(unittest.TestCase):
    """End-to-end Lean-typechecked (`-DwarningAsError=true`) tests for Wave 3f compiler/codegen fixes."""

    def test_wave3f_all_fixes_lean_typecheck(self) -> None:
        prelude_lean = """module
public import Bikeshed2Lean

public section

namespace W3fDemo

structure ByteBuf where
  bytes : List UInt8
  deriving DecidableEq, Repr, Inhabited

instance : Bikeshed2Lean.SeqLike ByteBuf UInt8 where
  toList b := b.bytes
  ofList l := ⟨l⟩
  empty := ⟨[]⟩
  append b x := ⟨b.bytes ++ x.bytes⟩

def isTagChar (c : Char) : Bool := c.toNat ≤ 0x7F

def isTagString (s : String) : Bool := s.toList.all isTagChar

structure TagString where
  val : String
  valid : isTagString val = true
  deriving DecidableEq, Repr

def TagString.toList (s : TagString) : List Char := s.val.toList

instance : Inhabited TagString := ⟨⟨"", rfl⟩⟩

def formatNat (_n : Nat) : TagString := ⟨"0", rfl⟩

def strictBadge (_s : String) (strict : Bool) :
    Option (if strict then { x : TagString // (x.val != "") = true } else TagString) := none

def isSpecialTag (_s : TagString) : Bool := true

end W3fDemo
"""
        bs_source = make_spec(
            """
<section lean>
<p>A <dfn export id="type-byte" lean-kind="type" lean-manual="UInt8">byte</dfn> is an 8-bit unsigned integer.</p>
<p>A <dfn export id="type-byte-buf" lean-kind="type" lean-manual="W3fDemo.ByteBuf">byte buffer</dfn> is a sequence of [=bytes=].</p>
<p>A <dfn export id="type-u16" lean-kind="type" lean-manual="UInt16">16-bit unsigned integer</dfn> is an unsigned 16-bit integer.</p>
<p>A <dfn export id="type-code32" lean-kind="type" lean-manual="UInt32">numeric code</dfn> is a 32-bit unsigned integer.</p>
<p>A <dfn export id="type-slots16" lean-kind="type" lean-manual="List UInt16">slot list</dfn> is a list of 16-bit unsigned integers.</p>
<p>A <dfn export id="type-list" lean-kind="type" lean-manual="List">list</dfn> has a <dfn export for="list" id="list-size" lean-kind="algorithm" lean-manual="List.length" lean-params="{Elem : Type} (l : List Elem)" lean-ret="Nat">size</dfn>.</p>
<p>A <dfn export id="set-tag-char" lean-kind="set" lean-manual="W3fDemo.isTagChar" lean-params="(c : Char)">tag char</dfn> is a code point in the range U+0000 to U+007F, inclusive.</p>
<p>A <dfn export id="pred-tag-str" lean-kind="predicate" lean-manual="W3fDemo.isTagString" lean-params="(s : String)" lean-refined-type="TagString">tag string</dfn> is a string whose code points are all [=tag chars=].</p>
<p>A <dfn export id="pred-badge" lean-kind="predicate" lean-refined-type="Badge">badge</dfn> is a non-empty [=tag string=].</p>

<p>An <dfn export id="sum-endpoint" lean-kind="sum">endpoint</dfn> is one of the following:</p>
<ul>
 <li><p>a [=numeric code=]</p></li>
 <li><p>a [=badge=]</p></li>
 <li><p>a [=slot list=]</p></li>
</ul>

<p>A <dfn export id="sum-route" lean-kind="sum">route path</dfn> is either:</p>
<ul>
 <li><p>a [=tag string=]</p></li>
 <li><p>a list of [=tag strings=]</p></li>
</ul>

<p>A <dfn export id="struct-widget" lean-kind="struct">widget</dfn> is a struct with the following items:</p>
<dl>
 <dt><dfn export for="widget" id="widget-label">label</dfn></dt>
 <dd>A [=tag string=].</dd>
 <dt><dfn export for="widget" id="widget-target">target</dfn></dt>
 <dd>Null or an [=endpoint=].</dd>
 <dt><dfn export for="widget" id="widget-port">port</dfn></dt>
 <dd>Null or a [=16-bit unsigned integer=].</dd>
 <dt><dfn export for="widget" id="widget-route">route</dfn></dt>
 <dd>A [=route path=].</dd>
 <dt><dfn export for="widget" id="widget-note">note</dfn></dt>
 <dd>Null or a [=tag string=].</dd>
 <dt><dfn export for="widget" id="widget-extra">extra</dfn></dt>
 <dd>Null or a [=tag string=].</dd>
</dl>

<p>A [=widget=] <dfn export id="pred-raw-route" for="widget">has a raw route</dfn> if its [=widget/route=] is a [=tag string=].</p>
<p>A [=widget=] <dfn export id="pred-is-active">is active</dfn> if its [=widget/label=] is not the empty string.</p>

<p>To <dfn export id="op-format-nat" lt="format nat|formatted" lean-manual="W3fDemo.formatNat" lean-params="(n : Nat)" lean-ret="TagString">format nat</dfn> <var>n</var> (a nonnegative integer): format it.</p>
<p>To <dfn export id="op-strict-badge" lean-manual="W3fDemo.strictBadge" lean-effect="option" lean-params="(s : String) (strict : Bool)" lean-ret="if strict then { x : TagString // (x.val != &quot;&quot;) = true } else TagString">strict badge</dfn> <var>s</var> (a string) and <var>strict</var> (a boolean): parse a badge.</p>
<p>A <dfn export id="pred-manual-special" lean-manual="W3fDemo.isSpecialTag">special tag</dfn> is a [=tag string=] that is special.</p>

<div algorithm>
<p>To <dfn export id="op-require-nonempty">require nonempty</dfn> <var>input</var> (a [=tag string=]): They return a [=tag string=].</p>
<ol>
 <li><p>Assert: <var>input</var> is not the empty string.</p></li>
 <li><p>Return <var>input</var>.</p></li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-make-badge" lean-effect="option">make badge</dfn> <var>input</var> (a string) and <var>strict</var> (a boolean): They return failure or a [=badge=].</p>
<ol>
 <li><p>Let <var>strictRes</var> be the result of running [=strict badge=] with <var>input</var> and true.</p></li>
 <li><p>If <var>strict</var> is true:</p>
  <ol>
   <li><p>If <var>strictRes</var> is failure, then return failure.</p></li>
   <li><p>Return <var>strictRes</var>.</p></li>
  </ol>
 </li>
 <li><p>Let <var>res</var> be the result of running [=strict badge=] with <var>input</var> and false.</p></li>
 <li><p>If <var>res</var> is failure, then return failure.</p></li>
 <li><p>If <var>res</var> is the empty string, then return failure.</p></li>
 <li><p>Return <var>res</var> as a [=badge=].</p></li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-use-badge">use badge</dfn> <var>b</var> (a [=badge=]): They return a [=tag string=].</p>
<ol>
 <li><p>Return the result of running [=require nonempty=] with <var>b</var>.</p></li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-trim-str">trim last char</dfn> <var>input</var> (a string): They return a string.</p>
<ol>
 <li><p>Remove the last code point from <var>input</var>.</p></li>
 <li><p>Return <var>input</var>.</p></li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-combine-two" lean-effect="option">combine two bytes</dfn> <var>a</var> (a [=byte=]) and <var>b</var> (a [=byte=]): They return a [=byte=].</p>
<ol>
 <li><p>Return <var>a</var>.</p></li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-scan-buf">scan buffer</dfn> <var>input</var> (a [=byte buffer=]) and <var>i</var> (a nonnegative integer): They return null or a [=byte=].</p>
<ol>
 <li><p>Let <var>pair</var> be the result of running [=combine two bytes=] with <var>input</var>[<var>i</var> + 1] and <var>input</var>[<var>i</var> + 2].</p></li>
 <li><p>If <var>pair</var> is non-null, then return <var>pair</var>.</p></li>
 <li><p>Return null.</p></li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-ser-route" lt="serialize a route">serialize a route</dfn> <var>target</var> (a [=widget=] or a [=route path=]) and <var>flag</var> (a boolean): They return a [=tag string=].</p>
<ol>
 <li><p>Let <var>path</var> be <var>target</var>'s [=widget/route=] if <var>target</var> is a [=widget=]; otherwise <var>target</var>.</p></li>
 <li><p>Let <var>output</var> be the empty string.</p></li>
 <li><p>Let <var>sep</var> be "<code>/</code>" if <var>flag</var> is true; otherwise "<code></code>".</p></li>
 <li><p>Append <var>sep</var> to <var>output</var>.</p></li>
 <li><p>Return <var>output</var>.</p></li>
</ol>
</div>

<div algorithm>
<p>To <dfn export id="op-ser-widget">serialize a widget</dfn> <var>widget</var> (a [=widget=]), <var>excludeExtra</var> (a boolean), and <var>n</var> (a nonnegative integer): They return a [=tag string=].</p>
<ol>
 <li><p>Let <var>output</var> be the empty string.</p></li>
 <li><p>Prepend <var>n</var> % 256, <a lt="format nat">formatted</a>, to <var>output</var>.</p></li>
 <li><p>Append <var>widget</var>'s [=widget/label=], followed by U+003A (:), to <var>output</var>.</p></li>
 <li><p>If <var>widget</var>'s [=widget/port=] is non-null, then append U+003A (:), followed by <var>widget</var>'s [=widget/port=], <a lt="format nat">formatted</a>, to <var>output</var>.</p></li>
 <li><p>If <var>widget</var>'s [=widget/target=] is null, <var>widget</var> does not [=widget/has a raw route=], <var>widget</var>'s [=widget/route=]'s [=list/size=] is greater than 1, and <var>widget</var>'s [=widget/route=][0] is the empty string, then append U+002F (/), followed by U+002E (.), to <var>output</var>.</p></li>
 <li><p>Append the result of running [=serialize a route=] with <var>widget</var> and true to <var>output</var>.</p></li>
 <li><p>If <var>widget</var>'s [=widget/note=] is non-null, then append U+003F (?), followed by <var>widget</var>'s [=widget/note=], to <var>output</var>.</p></li>
 <li><p>If <var>excludeExtra</var> is false and <var>widget</var>'s [=widget/extra=] is non-null, then append U+0023 (#), followed by <var>widget</var>'s [=widget/extra=], to <var>output</var>.</p></li>
 <li><p>Return U+005B ([), followed by <var>output</var>, followed by U+005D (]).</p></li>
</ol>
</div>

<p>A <dfn export id="gram-special" lean-kind="grammar">valid special tag string</dfn> must be a [=special tag=].</p>

<p class=theorem id="thm-ep-not-badge" lean-name="endpoint_not_badge">For any <var>ep</var> (an [=endpoint=]), <var>ep</var> is not a [=badge=].</p>
</section>
""",
            shortname="w3f-demo",
            extra_meta="Lean-Namespace: W3fDemo\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="w3f-demo.bs")
        try:
            generated_lean, _ = compiler.compile()
            challenge_lean = compiler.render_challenge()
        finally:
            compiler.close()

        # Verify key Wave 3f codegen outputs
        self.assertIn("Endpoint.isBadge ep = false", challenge_lean)
        self.assertIn("instance : Coe UInt32 Endpoint := ⟨Endpoint.numericCode⟩", generated_lean)
        self.assertIn("instance : Coe (List UInt16) Endpoint := ⟨Endpoint.slotList⟩", generated_lean)
        self.assertIn("match target with | .inl target => target.route | .inr target => target", generated_lean)
        self.assertIn("(Sum.inl widget)", generated_lean)
        self.assertIn("formatNat (n % 256)", generated_lean)
        self.assertIn("formatNat (widgetPort.toNat)", generated_lean)
        self.assertIn("match widget.route with | .list items => ((List.length items) > 1) | _ => false", generated_lean)
        self.assertNotIn("False.elim", generated_lean)
        self.assertIn("String.ofList (input.toList.dropLast)", generated_lean)
        self.assertIn("((Bikeshed2Lean.SeqLike.toList input)[(i + 1)]!)", generated_lean)
        self.assertIn("((Bikeshed2Lean.SeqLike.toList input)[(i + 2)]!)", generated_lean)
        self.assertIn("(if isValid : W3fDemo.isTagString (input) = true then W3fDemo.isSpecialTag ⟨input, isValid⟩ else false) = true", generated_lean)
        self.assertIn("Badge.mk res (by b2l_refine)", generated_lean)
        self.assertIn("return (requireNonempty b)", generated_lean)
        self.assertIn("⟨strictRes.val, strictRes.property⟩", generated_lean)

        # Actually typecheck Generated.lean AND Challenge.lean in Lean 4.36 with `-DwarningAsError=true`!
        prelude_body = prelude_lean.split("namespace W3fDemo\n", 1)[1].rsplit("end W3fDemo", 1)[0]
        generated_with_prelude = generated_lean.replace(
            "open Bikeshed2Lean\n",
            "open Bikeshed2Lean\n\n" + prelude_body + "\n",
            1,
        )
        checks_code = challenge_lean.split("public section\n", 1)[1].rsplit("end\n\nend W3fDemo", 1)[0]
        typecheck_lean(
            generated_with_prelude,
            checks="open W3fDemo\nset_option warn.sorry false\n" + checks_code.replace("public theorem ", "theorem "),
        )

    def test_wave3f_sm_primary_env_field_unary_predicate(self) -> None:
        """State-machine `primary_env_field` projection on unary predicate in `theorems.py`."""
        bs_source = make_spec(
            """
<section lean>
<p>A <dfn export id="struct-w" lean-kind="struct">widget</dfn> is a struct with the following items:</p>
<dl>
 <dt><dfn export for="widget" id="w-tag">tag</dfn></dt>
 <dd>A string.</dd>
</dl>
<p>A [=widget=] <dfn export id="pred-w-active">is active</dfn> if its [=widget/tag=] is not the empty string.</p>
<p>To <dfn export id="op-w-sm" lean-kind="state-machine" lean-manual="W3fSm.runSm" lean-params="(input : String)" lean-ret="Bikeshed2Lean.StateMachineResult Unit Widget">run sm</dfn> <var>input</var> (a string): run.</p>
<p class=theorem id="thm-sm-unary" lean-name="runSm_active">For any <var>input</var> (a string), let <var>res</var> be the result of running [=run sm=] with <var>input</var>; <var>res</var> [=is active=].</p>
</section>
""",
            shortname="w3f-sm",
            extra_meta="Lean-Namespace: W3fSm\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="w3f-sm.bs")
        try:
            compiler.compile()
            compiler.registry.local_symbols["op-w-sm"].unit_meta = {"primary_env_field": "widget"}
            compiler.compiled_theorems = compile_theorems(
                compiler.loaded.root,
                compiler.registry,
                compiler.ignored,
                source_name="w3f-sm.bs",
                namespace="W3fSm",
            )
            challenge_lean = compiler.render_challenge()
        finally:
            compiler.close()
        self.assertIn("isActive res.env.widget = true", challenge_lean)

    def test_wave4c_regression_fixes(self) -> None:
        """Regression tests for Wave 4c compiler fixes:
        1. Refined-type string literal (`<refined-ref> "<lit>"`).
        2. Conditional `<div class=invariant>` with `<ul class=brief>` bullets.
        3. `if <cond>, then <prop>` when `<cond>` itself contains commas.
        4. Grammar `must be one of the following, optionally followed by ...:` lead-in suffix.
        """
        bs_source = make_spec(
            """
<section lean>
<p>A <dfn export id="type-badge" lean-refined-type="Badge">badge</dfn> is a non-empty string.</p>

<p>To <dfn export id="op-is-default">check default badge</dfn>, given a [=badge=] <var>b</var>:
return true if <var>b</var> is [=badge=] "<code>core</code>"; otherwise false.</p>

<p>A <dfn export id="struct-gadget" lean-kind="struct">gadget</dfn> is a struct with the following items:</p>
<dl>
 <dt><dfn export for="gadget" id="g-tag">tag</dfn></dt>
 <dd>A string. Initially the empty string.</dd>
 <dt><dfn export for="gadget" id="g-note">note</dfn></dt>
 <dd>Null or a string. Initially null.</dd>
</dl>

<p>A [=gadget=] <dfn export id="pred-g-active">is active</dfn> if its [=gadget/tag=] is not the empty string.</p>

<div class=invariant id="inv-gadget-cond">
<p>Given <var>g</var> (a [=gadget=]), if <var>g</var> [=is active=], then:</p>
<ul class=brief>
 <li><var>g</var>'s [=gadget/tag=] is not the empty string.</li>
 <li><var>g</var>'s [=gadget/note=] is non-null.</li>
</ul>
</div>

<p>To <dfn export id="op-build-gadget">build gadget</dfn>, given a string <var>tag</var> and an optional null or string <var>note</var> (with default null), run these steps. They return a [=gadget=].</p>
<ol>
 <li>Let <var>g</var> be a new [=gadget=].</li>
 <li>Set <var>g</var>'s [=gadget/tag=] to <var>tag</var>.</li>
 <li>Set <var>g</var>'s [=gadget/note=] to <var>note</var>.</li>
 <li>Return <var>g</var>.</li>
</ol>

<p class=theorem id="thm-if-then-commas" lean-name="buildGadget_if_then">For any <var>tag</var> (a string) and <var>note</var> (null or a string), if running [=build gadget=] with <var>tag</var>, <var>note</var> [=is active=], then <var>tag</var> is not the empty string.</p>

<p>A <dfn export id="g-token" lean-kind="grammar">valid token string</dfn> must be one of the following, optionally followed by U+0021 (!):</p>
<ul>
 <li>"<code>alpha</code>"</li>
 <li>"<code>beta</code>"</li>
</ul>
</section>
""",
            shortname="w4c-reg",
            extra_meta="Lean-Namespace: W4cReg\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="w4c-reg.bs")
        try:
            generated_lean, _ = compiler.compile()
            challenge_lean = compiler.render_challenge()
        finally:
            compiler.close()

        # 1. Refined-type string literal
        self.assertIn('(Badge.mk "core" (by decide))', generated_lean)
        # 2. Conditional `<div class=invariant>` wraps `<ul class=brief>` conjunction in `(cond → ...)`
        self.assertIn("(isActive record = true → (record.tag ≠ \"\") ∧ (record.note ≠ none))", generated_lean)
        # 3. `if ..., then` with commas inside cond
        self.assertIn("theorem buildGadget_if_then", challenge_lean)
        # 4. Grammar lead-in `optionally followed by` suffix applied to `<ul>` alternatives
        self.assertIn("def ValidTokenString", generated_lean)

        checks_code = challenge_lean.split("public section\n", 1)[1].rsplit("end\n\nend W4cReg", 1)[0]
        typecheck_lean(
            generated_lean,
            checks="open W4cReg\nset_option warn.sorry false\n" + checks_code.replace("public theorem ", "theorem "),
        )

    def test_wave5_size_length_direct_call_and_sum_projection(self) -> None:
        """Possessive `*length`/`*size` calls the helper directly (not `.length`), projecting sum lists."""
        bs_source = make_spec(
            """
<section lean>
<p>A <dfn export id="t-str" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="t-list" lean-manual="List">list</dfn> holds items.</p>
<p>A [=list=]'s <dfn export for="list" id="op-list-size" lean-manual="List.length" lean-params="{Elem : Type} (list : List Elem)" lean-ret="Nat">size</dfn> is its item count.</p>
<p>A [=string=]'s <dfn export for="string" id="op-str-len" lean-manual="W5Len.customLength" lean-params="{StrType CharType : Type} [StringLike StrType CharType] (input : StrType)" lean-ret="Nat">custom length</dfn> is its custom length.</p>

<p>A <dfn export id="sum-route" lean-name="Route">route</dfn> is one of the following:</p>
<ul>
 <li>a <dfn export for="route" id="sum-route-raw">raw route</dfn> (a [=string=])</li>
 <li>a list of zero or more [=string=]s</li>
</ul>

<p>To <dfn export id="op-measure-str" lean-params="{StrType CharType : Type} [StringLike StrType CharType] (input : StrType)" lean-ret="Nat">measure text</dfn> given <var>input</var> (a [=string=]):</p>
<ol>
 <li>Return <var>input</var>'s [=string/custom length=].</li>
</ol>

<p>To <dfn export id="op-measure-route" lean-ret="Bool">has multiple segments</dfn> given <var>route</var> (a [=route=]):</p>
<ol>
 <li>If <var>route</var> is a [=route/raw route=], then return false.</li>
 <li>If <var>route</var>'s [=list/size=] is greater than 1, then return true.</li>
 <li>Return false.</li>
</ol>
</section>
""",
            shortname="w5-len",
            extra_meta="Lean-Namespace: W5Len\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="w5-len.bs")
        try:
            generated_lean, _ = compiler.compile()
        finally:
            compiler.close()

        self.assertIn("(W5Len.customLength input)", generated_lean)
        self.assertNotIn("input.length", generated_lean)
        self.assertIn("(List.length (match caseProof : route with | .list items => items", generated_lean)
        self.assertNotIn("items.length", generated_lean)

    def test_wave5_followed_by_seq_like_type_inference(self) -> None:
        """`followed by` preserves SeqLike container types instead of collapsing to `String`."""
        bs_source = make_spec(
            """
<section lean>
<p>A <dfn export id="t-char" lean-manual="Char">rune</dfn> is a character.</p>
<p>A <dfn export id="t-queue" lean-manual="W5Seq.RuneQueue" lean-type="List">rune queue</dfn> is a sequence of [=rune=]s.</p>
<p>To <dfn export id="op-consume" lean-manual="W5Seq.consume" lean-params="(q : W5Seq.RuneQueue)" lean-ret="Nat">consume</dfn> <var>q</var> (a [=rune queue=]): return its count.</p>

<p class="theorem" id="thm-followed-by-seq" lean-name="consume_followed_by">For any <var>first</var> (a [=rune queue=]) and <var>second</var> (a [=rune queue=]), let <var>combined</var> be <var>first</var> followed by <var>second</var>; running [=consume=] on <var>combined</var> is running [=consume=] on <var>combined</var>.</p>
</section>
""",
            shortname="w5-seq",
            extra_meta="Lean-Namespace: W5Seq\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="w5-seq.bs")
        try:
            _, _ = compiler.compile()
            challenge_lean = compiler.render_challenge()
        finally:
            compiler.close()

        self.assertIn("consume combined = consume combined", challenge_lean)
        self.assertNotIn("combined.toList", challenge_lean)

    def test_wave5_auto_state_assertions_real_line_and_ul_docstring_and_parse_tree(self) -> None:
        """Auto-emitted `*_state_assertions_hold` cites real `:L<N>`, `<ul>` theorem docstrings use `; `, and local manual grammar parse trees are unqualified."""
        bs_source = make_spec(
            """
<section lean>
<p>A <dfn export id="t-str" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="c-cur" lean-kind="const" lean-manual="c">c</dfn> is the current code point.</p>
<p>The <dfn export id="c-eof" lean-kind="const" lean-manual="none">EOF code point</dfn> is the end of input.</p>
<p><var>s</var> (a [=string=]) <dfn export id="p-nonempty">is non-empty text</dfn> if <var>s</var> is not the empty string.</p>

<table lean-name="ScanErr">
 <tr><td><dfn export id="e-bad-rune">bad-rune</dfn></td></tr>
</table>

<div algorithm="scan-widget" lean-name="scanWidget" lean-state-type="ScanState">
<p>The <dfn export id="sm-scan">widget scanner</dfn> takes <var>input</var> (a [=string=]):</p>
<ol>
 <li>Let <var>buf</var> be "<code>x</code>".</li>
 <li>Let <var>state</var> be [=start state=].</li>
 <li>Let <var>pointer</var> be a pointer for <var>input</var>.</li>
 <li>
  <p>Keep running the following state machine by switching on <var>state</var>:</p>
  <p class="note">Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: start state = 1.</p>
  <dl class="switch">
   <dt><dfn id="st-start">start state</dfn></dt>
   <dd>
    <ol>
     <li>Assert: <var>buf</var> [=is non-empty text=].</li>
     <li>If [=c=] is the [=EOF code point=], then return.</li>
     <li>Otherwise, [=bad-rune=] error.</li>
    </ol>
   </dd>
  </dl>
 </li>
 <li>Return <var>buf</var>.</li>
</ol>
</div>

<p>A <dfn export id="g-manual" lean-kind="grammar" lean-manual="W5Doc.ValidTagString">valid tag string</dfn> is a manual grammar.</p>

<p class="theorem" id="thm-unique-manual" lean-name="validTagString_has_unique_parse_tree">For any <var>input</var> (a [=valid tag string=]), there exists a unique <var>tree</var> (a parse tree of a [=valid tag string=]) such that <var>tree</var> renders to <var>input</var>.</p>

<div class="theorem" id="thm-ul-doc" lean-name="ul_docstring_check">
<p>For any <var>s</var> (a [=string=]), if <var>s</var> is not the empty string, then:</p>
<ul class="brief">
 <li><var>s</var> is not the empty string.</li>
 <li><var>s</var> is <var>s</var>.</li>
</ul>
</div>
</section>
""",
            shortname="w5-doc",
            extra_meta="Lean-Namespace: W5Doc\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="w5-doc.bs")
        try:
            _, _ = compiler.compile()
            challenge_lean = compiler.render_challenge()
        finally:
            compiler.close()

        # Task 4: auto-emitted theorem cites real line number (not :L0)
        self.assertIn("theorem scanWidgetWith_state_assertions_hold", challenge_lean)
        self.assertNotIn("w5-doc.bs`:L0", challenge_lean)
        self.assertRegex(challenge_lean, r"All state-machine invariant assertions for `scanWidgetWith` are satisfiable\.\s+Compiled from `w5-doc\.bs`:L[1-9]\d*")

        # Task 5: <ul> items in theorem docstring are separated by `; `
        self.assertIn("then: s is not the empty string; s is s.", challenge_lean)

        # Task 8: local manual grammar parse tree is unqualified (`ValidTagParseTree`, not `W5Doc.ValidTagParseTree`)
        self.assertIn("∃! (tree : ValidTagParseTree), tree.render = input", challenge_lean)
        self.assertNotIn("W5Doc.ValidTagParseTree", challenge_lean)

    def test_wave5_strict_if_then_in_theorems_fails_closed(self) -> None:
        """`if <cond>, <prop>` without `then` in a theorem fails closed with `CompileError`."""
        bs_source = make_spec(
            """
<section lean>
<p>A <dfn export id="t-str" lean-manual="String">string</dfn> holds text.</p>
<p class="theorem" id="thm-missing-then" lean-name="missing_then_err">For any <var>s</var> (a [=string=]), if <var>s</var> is not the empty string, <var>s</var> is not the empty string.</p>
</section>
""",
            shortname="w5-then",
            extra_meta="Lean-Namespace: W5Then\n",
        )
        compiler = SpecCompiler(content=bs_source, source_name="w5-then.bs")
        try:
            with self.assertRaises(CompileError):
                compiler.compile()
        finally:
            compiler.close()

    def test_unprovable_assert_fails_lean_elaboration(self) -> None:
        """Fail closed: an unprovable `Assert:` / `autoParam` precondition fails Lean elaboration cleanly."""
        bs_source = make_spec(
            """
<p>To <dfn export id="op-need-eq" lean-name="needEqual" lean-ret="Nat">need equal</dfn>, given a [=nonnegative integer=] <var>a</var> and a [=nonnegative integer=] <var>b</var>:</p>
<ol>
  <li><p>Assert: <var>a</var> is <var>b</var>.</p></li>
  <li><p>Return <var>a</var>.</p></li>
</ol>
<p>To <dfn export id="op-bad-caller" lean-name="badCaller" lean-ret="Nat">bad caller</dfn>, given a [=nonnegative integer=] <var>x</var> and a [=nonnegative integer=] <var>y</var>:</p>
<ol>
  <li><p>Return the result of running [=need equal=] with <var>x</var> and <var>y</var>.</p></li>
</ol>
""",
            shortname="unprovable-assert",
            extra_meta="Lean-Namespace: UnprovableAssert\n",
        )
        lean_code, _, _ = compile_spec_text(bs_source, source_name="unprovable-assert.bs")
        self.assertIn("(_precondition : Bikeshed2Lean.isIdentical (a) (b) = true := by b2l_assert)", lean_code)
        with self.assertRaises(AssertionError) as ctx:
            typecheck_lean(lean_code)
        self.assertIn("could not discharge goal automatically", str(ctx.exception))

    def test_wave5_followed_by_segment_type_inference(self) -> None:
        """`followed by` infers each operand segment's type rather than scanning tokens flatly."""
        from b2l.dom import Tok
        from b2l.expr import ExprCompiler
        from b2l.symbols import SymbolRegistry

        reg = SymbolRegistry(current_spec="w5-fb", source_name="w5-fb.bs", namespace="W5Fb")
        expr_compiler = ExprCompiler(reg, "w5-fb.bs")

        # `"/" followed by <var>segments</var>[0]` with `segments : List String` -> `"String"` (NOT `"List String"`)
        str_tokens = [
            Tok("code", "/"),
            Tok("text", " followed by "),
            Tok("var", "segments"),
            Tok("text", "[0]"),
        ]
        self.assertEqual(
            expr_compiler._infer_tokens_type(str_tokens, {"segments": "segments", "_ty_segments": "List String"}, 1),
            "String",
        )

        # `<var>b1</var> followed by <var>b2</var>` with `b1, b2 : UInt8` -> `"List UInt8"`
        byte_tokens = [
            Tok("var", "b1"),
            Tok("text", " followed by "),
            Tok("var", "b2"),
        ]
        self.assertEqual(
            expr_compiler._infer_tokens_type(
                byte_tokens,
                {"b1": "b1", "_ty_b1": "UInt8", "b2": "b2", "_ty_b2": "UInt8"},
                1,
            ),
            "List UInt8",
        )


class TestB2lTactics(unittest.TestCase):
    """Focused Lean 4 unit tests for `Bikeshed2Lean.Tactics` helpers, backtracking, and diagnostics."""

    def test_tactics_discharge_and_backtracking(self) -> None:
        """Exercise scoped attributes, enum/`Option` backtracking, `b2l_refine`, `b2l_bound`, `b2l_decreases`, and `b2l_sm_init`."""
        module_code = """module

public import Bikeshed2Lean

@[expose] public section

open Bikeshed2Lean

namespace B2lTacticTest

@[b2l_pred] def isLoChar (c : Char) : Bool :=
  0x61 ≤ c.toNat && c.toNat ≤ 0x7A

@[b2l_refine] def isLoStr (s : String) : Bool :=
  s.toList.all isLoChar

@[b2l_pred] def isLowerAlpha (c : Char) : Bool :=
  isLoChar c

@[b2l_refine] def isAlphaStr (s : String) : Bool :=
  s.toList.all isLowerAlpha

structure LoStr where
  val : String
  valid : isLoStr val = true := by decide
  deriving Repr

structure AlphaStr where
  val : String
  valid : isAlphaStr val = true := by decide
  deriving Repr

inductive SmallFlag where
  | a | b
  deriving DecidableEq, Repr

inductive BiggerFlag where
  | x | y | z
  deriving DecidableEq, Repr

inductive SumPayload where
  | plain (s : String)
  | list (xs : List String)
  deriving Repr

@[b2l_pred] def SumPayload.isPlain : SumPayload → Bool
  | .plain _ => true
  | .list _ => false

structure Gadget where
  flag : SmallFlag := .a
  tag : LoStr := ⟨"", rfl⟩
  payload : SumPayload := .plain ""
  deriving Repr

@[b2l_inv] def Gadget.Invariant (g : Gadget) : Prop :=
  g.payload.isPlain = true

@[b2l_pred] def isPlainGadget (g : Gadget) : Bool :=
  g.payload.isPlain

-- Enum backtracking: 2-ctor `SmallFlag` is tried before 3-ctor `BiggerFlag`, fails on `f2`,
-- and backtracks to `BiggerFlag`.
theorem test_enum_backtrack (f1 : SmallFlag) (f2 : BiggerFlag)
    (_h1 : f1 = .b) :
    (f1 == .b && (f2 == .x || f2 == .y || f2 == .z)) = true := by
  b2l_assert

-- Option backtracking: `optA` appears first in `Option.getD`, so `b2l_try_cases_opt` must try
-- `optA`, backtrack when `optB` still remains unsolved, and split `optB` using `hB`.
theorem test_opt_backtrack (optA : Option Nat) (optB : Option Gadget)
    (hB : Option.elim optB True Gadget.Invariant) :
    optA.getD 0 = optA.getD 0 ∧ Option.elim optB True (fun g => isPlainGadget g = true) := by
  b2l_assert

-- Multi-goal preservation: `b2l_try_cases_enum` and `b2l_try_cases_opt` leave sibling goals intact
-- (no focusing bullets, so sibling goals stay live in `getGoals`).
theorem test_backtrack_preserves_sibling_goals (f1 : SmallFlag) (f2 : BiggerFlag)
    (optA : Option Nat) (optB : Option Gadget)
    (hB : Option.elim optB True Gadget.Invariant)
    (_h1 : f1 = .b) :
    ((f1 == .b && (f2 == .x || f2 == .y || f2 == .z)) = true) ∧
      (optA.getD 0 = optA.getD 0 ∧ Option.elim optB True (fun g => isPlainGadget g = true)) ∧
      True := by
  constructor
  b2l_assert
  constructor
  b2l_assert
  exact trivial

-- Scoped `@[b2l_refine]` + `@[b2l_pred]` unfolding on append, push, drop, widening, and `replaceAt`.
def test_refine_ops (a b : LoStr) (w : AlphaStr) : LoStr :=
  let s1 : LoStr := ⟨a.val ++ "xy" ++ b.val, by b2l_refine⟩
  let s2 : LoStr := ⟨s1.val.push 'z', by b2l_refine⟩
  let s3 : LoStr := ⟨String.ofList (s2.val.toList.drop 1), by b2l_refine⟩
  let s4 : LoStr := ⟨w.val, by b2l_refine⟩
  let s5 : LoStr := ⟨String.ofList (Bikeshed2Lean.replaceAt s4.val.toList 0 'a'), by b2l_refine⟩
  s5

-- `b2l_impossible` closes unreachable sum-type arms using `@[b2l_inv]`.
def test_impossible (g : Gadget) (hg : Gadget.Invariant g) : String :=
  match _caseProof : g.payload with
  | .plain s => s
  | .list _ => False.elim (by b2l_impossible)

-- `b2l_bound` + `b2l_decreases` on recursive loop.
def test_loop (i : Nat) (hi : i ≤ 10 := by b2l_bound) : Nat :=
  if h : i < 10 then
    test_loop (i + 1)
  else
    i
termination_by 10 - i
decreasing_by b2l_decreases

-- `b2l_sm_init` splits `Option <Enum>` and `Option.getD` without splitting unrelated `Option`s.
@[b2l_pred] def smInitPre (opt : Option SmallFlag) (base : Option Gadget) (gOpt : Option Gadget) : Prop :=
  Option.elim opt True (fun o => o = .a ∨ o = .b) ∧
  Option.elim base True Gadget.Invariant ∧
  Gadget.Invariant (gOpt.getD {})

theorem test_sm_init (base : Option Gadget) (hb : Option.elim base True Gadget.Invariant)
    (gOpt : Option Gadget) (hg : Option.elim gOpt True Gadget.Invariant) :
    ∀ (opt : Option SmallFlag), smInitPre opt base gOpt := by
  intro opt
  b2l_sm_init

end B2lTacticTest

end
"""
        typecheck_lean(module_code, checks="")

    def test_tactics_clean_error_diagnostics(self) -> None:
        """Failed `b2l_assert`, `b2l_impossible`, `b2l_refine`, and `b2l_sm_init` report clean original-goal errors."""
        for tactic_name, decl in (
            ("b2l_assert", "theorem badAssert (n : Nat) : n = n + 1 := by b2l_assert"),
            ("b2l_impossible", "theorem badImpossible (n : Nat) : False := by b2l_impossible"),
            ("b2l_refine", 'def badRefine : { s : String // s = "ok" } := ⟨"no", by b2l_refine⟩'),
            ("b2l_sm_init", "theorem badSmInit (p : Prop) : p := by b2l_sm_init"),
        ):
            with self.subTest(tactic=tactic_name):
                with self.assertRaises(AssertionError) as ctx:
                    typecheck_lean(
                        f"module\n\npublic import Bikeshed2Lean\n\n@[expose] public section\n\n{decl}\n\nend\n",
                        checks="",
                    )
                err = str(ctx.exception)
                self.assertIn(f"Tactic `{tactic_name}` failed: could not discharge goal automatically", err)


if __name__ == "__main__":
    unittest.main()
