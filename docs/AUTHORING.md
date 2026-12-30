# Spec Author's Guide to `bikeshed2lean`

This guide explains how to annotate a Bikeshed (`.bs`) specification so that `bikeshed2lean` compiles its normative prose into [Lean 4](https://lean-lang.org/) definitions and a cross-spec JSON symbol manifest (`*.lean-manifest.json`; see [ADR 0003](decisions/0003-cross-spec-symbol-manifest-and-resolution.md)),
while patched Bikeshed emits clean, validated HTML5 `data-lean-*` attributes into `<spec>.html` aligned with [`spec-dfn-contract`](https://github.com/speced/spec-dfn-contract).

For architecture decisions, manifest design, and Bikeshed patch rationale, see [docs/decisions/README.md](decisions/README.md).
For installation, see [README.md](../README.md).

---

## 1. Quick Start, Minimal Recipes, and Failure Modes

### 1.1 Prerequisites and Who Does What

> [!IMPORTANT]
> **Patched Bikeshed is required.**
> Stock upstream Bikeshed, the W3C spec-generator web service, and stock CI actions reject `Lean-*` metadata keys and `lean-*` attributes,
> so until the Lean patch is upstreamed, build your specification's HTML with the patched `bikeshed` binary and publish that generated output.
> Before running the commands below:
>
> - Install Lean 4 via [`elan`](https://lean-lang.org/install/) (which bundles [Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/), Lean 4's build tool and package manager).
> - Install both the [patched Bikeshed fork](https://github.com/jyasskin/bikeshed/tree/bikeshed2lean) and `bikeshed2lean` into a shared virtual environment (see [README Setup](../README.md#setup)), typically laid out as sibling directories:
>
>   ```text
>   workspace/
>   ├── .venv/          # shared virtual environment created by README Setup
>   ├── bikeshed/       # patched Bikeshed checkout
>   ├── bikeshed2lean/  # b2l compiler and Bikeshed2Lean Lean library
>   └── widget/         # your specification repository (contains widget.bs)
>   ```
>
>   From inside `widget/`, activate that shared environment (`source ../.venv/bin/activate`) before running `bikeshed`, `bikeshed2lean`, or `lake ... env`.
>   Don't commit a `.venv/` in your spec repo; if you keep one locally, gitignore it.
> - In CI, install patched Bikeshed, `bikeshed2lean`, `elan`, and `bubblewrap` (for [`lake comparator`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator)'s sandbox) and run the check sequence in [Section 1.5](#15-compilation-built-in-checks-ci-and-failure-mode-triage).

**Division of labor (and working solo):**
- **Spec editors** own the `.bs` prose, add `lean-*` annotations, and run **Stage 1** (HTML build via `bikeshed`) and **Stage 2** (`bikeshed2lean` compilation and `--check`; see [Section 1.5](#15-compilation-built-in-checks-ci-and-failure-mode-triage)).
- **Proof engineers** own the hand-written Lean modules ([`Prelude.lean`, `Spec.lean`, `Proofs/*.lean`, `Solution.lean`](#34-writing-lean-manual-bindings-preludelean-vs-speclean-and-the-5-layer-module-layout)), add internal [`lean-signature`](#41-valid-author-input-attributes) overrides on complex theorems when prose alone is not enough, and run **Stage 3** (`lake build`) and **Stage 4** ([`lake comparator`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator), Lake's theorem-checking tool).
- **Working as a solo spec editor without a proof engineer:**
  You can defer Stages 3–4 while drafting prose and annotations.
  Before merging into a repo without formal proofs yet, Stages 1–2 (`bikeshed` + `bikeshed2lean --check`) must pass;
  once a spec repo has a Lean package and proofs in CI, Stages 1–4 all run on every change.

### 1.2 Metadata, Lake Package Layout, and File Lifecycle

#### Document Metadata

Add `Lean-Namespace` and `Lean-Aliasing` to `<pre class="metadata">`:

```html
<pre class="metadata">
Title: Widget Protocol Specification
Shortname: widget
Level: none
Status: LS
ED: https://example.test/widget/
Editor: Spec Author
Lean-Namespace: Widget
Lean-Aliasing: no-aliasing
</pre>
```

- `Lean-Namespace` sets the Lean namespace wrapping generated declarations (`Widget` above).
- `Lean-Aliasing` (required by `bikeshed2lean`) declares the specification's aliasing contract (`no-aliasing`, `explicit-in-place-algorithms`, or reserved `alias-via-store`);
  use `no-aliasing` unless the spec is a foundational data-structure library (see [Section 3.6](#36-aliasing-contract) and [Section 4.3](#43-document-metadata-keys)).
  With `no-aliasing`, include a non-empty normative paragraph marked `lean-aliasing-note`, for example:

  ```html
  <p lean-aliasing-note>In this specification, mutable lists, maps, and structs are never shared between variables or struct fields: modifying one cannot implicitly modify another, and they are never compared by object identity.</p>
  ```
- Optional `Lean-Root` names the Lean package directory relative to the directory containing the `.bs` file (defaults to `lean`).
- **Only if your spec normatively cites another compiled specification**, also add a `Lean-Import` line (repeatable):

  ```text
  Lean-Import: UpstreamCore https://example.test/upstream-core main lean
  ```

  Each `Lean-Import` takes 2 to 4 whitespace-separated tokens:
  `<Namespace>` (matching the upstream spec's `Lean-Namespace`),
  `<git-url>` (an HTTPS/SSH Git URL; see [Lake Git dependencies](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#Requiring-Packages-from-Git)),
  optional `<rev>` (branch, tag, or commit; when omitted, Lake defaults to `master`),
  and optional `<subDir>` (Lean package directory in that repo; defaults to `lean`, or `.` for the repo root).
  Every `Lean-Import` spec must appear in Bikeshed's normative bibliography (either via a `[[!SPEC]]` citation or a normative link whose target matches the upstream `*.lean-manifest.json`'s shortname or base URL),
  or `bikeshed2lean` exits `1` with `CompileError: <file>:<line>: ...`.
- See [Section 4.3](#43-document-metadata-keys) for the complete metadata reference.

#### Starter Lean Lake Package (`lean/`)

When starting from a brand-new spec repository containing only `widget.bs`, create three starter files under `lean/` (or whatever path `Lean-Root` names) plus `.gitignore`.
Substitute your specification's metadata values for the placeholders below:

| Metadata Value | Where It Goes in Starter Files |
| --- | --- |
| `Lean-Namespace` (e.g. `Widget`) | `[[lean_lib]] name = "Widget"`, `defaultTargets = ["Widget"]`, filename `lean/Widget.lean`, and `public import Widget.Generated` |
| `Shortname` (e.g. `widget`) | `name = "widget"` in `lean/lakefile.toml` (and generated `lean/widget.lean-manifest.json`) |

1. **`lean/lean-toolchain`** (copy from `bikeshed2lean` so the Lean version matches `Bikeshed2Lean`):

   ```bash
   mkdir -p lean
   cp ../bikeshed2lean/lean/lean-toolchain lean/lean-toolchain
   ```

2. **`lean/lakefile.toml`** (human-created; see [Lake's TOML configuration reference](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-config-toml) for `defaultTargets`, `leanOptions`, `[[require]]`, `subDir`, and `[[lean_lib]]`):

   ```toml
   name = "widget"
   defaultTargets = ["Widget"]
   leanOptions = { warningAsError = true }

   [[require]]
   name = "Bikeshed2Lean"
   git = "https://github.com/jyasskin/bikeshed2lean"
   rev = "bikeshed2lean"
   subDir = "lean"

   # BEGIN bikeshed2lean-deps
   # END bikeshed2lean-deps

   [[lean_lib]]
   name = "Widget"
   ```

   When `lakefile.toml` lives at `<Lean-Root>/lakefile.toml`,
   `bikeshed2lean` keeps the `[[require]]` entries between `# BEGIN bikeshed2lean-deps` and `# END bikeshed2lean-deps` synchronized with `Lean-Import:` metadata.
   If you omit those marker comments and declare at least one `Lean-Import`, `bikeshed2lean` inserts the block right before `[[lean_lib]]`.

3. **`lean/Widget.lean`** (human-created top-level library entry point for `[[lean_lib]] name = "Widget"`, using Lean's [module system](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/#module-scopes)):

   ```lean
   module

   public import Widget.Generated
   ```

   Once proof engineers add `Prelude.lean`, `Spec.lean`, and `Solution.lean`, `lean/Widget.lean` re-exports those too (see [Section 3.4](#34-writing-lean-manual-bindings-preludelean-vs-speclean-and-the-5-layer-module-layout)).

4. **`.gitignore`**:
   Add `/lean/.lake/` (compiled Lake build artifacts, fetched Git dependencies, and local override files) and `widget.html` (if you do not publish HTML directly from the repository):

   ```gitignore
   /lean/.lake/
   widget.html
   ```

#### Default Output Paths and CLI Flags

When you run `bikeshed2lean --input widget.bs` without explicit output flags, `bikeshed2lean` derives all output paths relative to the `.bs` file's directory from `Lean-Root` (default `lean`), `Lean-Namespace`, and `Shortname`:

- `lean/Widget/Generated.lean` (override with `--output <path>`)
- `lean/widget.lean-manifest.json` (override with `--manifest-out <path>`)
- `lean/Widget/Challenge.lean` and `lean/comparator.json` whenever the spec has opted-in [`.theorem` blocks](#33-normative-theorem-blocks-challengelean-and-lake-comparator) or those files already exist (override with `--challenge-out` / `--comparator-out`)

Pass `--check` in CI to verify that every generated file and the managed `lakefile.toml` dependency block on disk match a fresh compilation without modifying disk (if any file differs — called *drift* — `bikeshed2lean` prints a unified diff and exits `1`).
Pass `--lakefile <path>` only if your `lakefile.toml` does not sit at `<Lean-Root>/lakefile.toml`.

#### `lean/lake-manifest.json`, Adding a Dependency, and Local Overrides

Run `lake --dir lean update` to fetch `[[require]]` dependencies and generate [`lean/lake-manifest.json`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#--tech-term-manifest) (see [`lake update`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#update)).
**Commit the pinned `lean/lake-manifest.json`** — [`lake comparator`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator) (the theorem checker in [Section 3.3](#33-normative-theorem-blocks-challengelean-and-lake-comparator)) exits `2` without it, and Lake reports `error: missing manifest; use \`lake update\` to generate one` whenever `lakefile.toml` requires packages missing from the manifest.

**Adding a new `Lean-Import` dependency later:**
1. Add the `Lean-Import:` line and a normative citation (`[[!SPEC]]` or normative link) to `widget.bs`.
2. Run `bikeshed2lean --input widget.bs` to rewrite the `# BEGIN/END bikeshed2lean-deps` block in `lean/lakefile.toml`.
3. Run `lake --dir lean update` to fetch the new package and update `lean/lake-manifest.json`, then commit both `lean/lakefile.toml` and `lean/lake-manifest.json`.

For local-only multi-repo or offline development using sibling checkouts without editing `lakefile.toml`,
see [Appendix A: Offline and Local Multi-Repo Lake Setup](#appendix-a-offline-and-local-multi-repo-lake-setup).

#### File Lifecycle Summary

| File | Created / Updated By | Git Status |
| --- | --- | --- |
| `<spec>.bs` | Spec editor | Commit |
| `<spec>.html` | `bikeshed spec <spec>.bs <spec>.html` | Usually `.gitignore` (unless published from repo) |
| `lean/lean-toolchain` | Copied from `bikeshed2lean/lean/lean-toolchain` | Commit |
| `lean/lakefile.toml` | Human-created; `# BEGIN/END bikeshed2lean-deps` synced by `bikeshed2lean` | Commit |
| `lean/lake-manifest.json` | `lake --dir lean update` | Commit |
| `lean/package-overrides.example.json` | Optional human-created template (see [Appendix A](#appendix-a-offline-and-local-multi-repo-lake-setup)) | Commit |
| `lean/.lake/` (incl. `package-overrides.json`) | Lake builds + local developer overrides | `.gitignore` (`/lean/.lake/`) |
| `lean/<NS>/Generated.lean` | `bikeshed2lean --input <spec>.bs` | Commit (verify with `--check`) |
| `lean/<shortname>.lean-manifest.json` | `bikeshed2lean --input <spec>.bs` | Commit (verify with `--check`) |
| `lean/<NS>/Challenge.lean` | `bikeshed2lean --input <spec>.bs` *(when opted-in [`.theorem` blocks](#33-normative-theorem-blocks-challengelean-and-lake-comparator) exist)* | Commit (verify with `--check`) |
| `lean/comparator.json` | `bikeshed2lean --input <spec>.bs` *(when opted-in [`.theorem` blocks](#33-normative-theorem-blocks-challengelean-and-lake-comparator) exist)* | Commit (verify with `--check`) |
| `lean/<NS>/Prelude.lean` | Proof engineer *(optional; pre-`Generated` manual defs)* | Commit |
| `lean/<NS>/Spec.lean` | Proof engineer *(post-`Generated` spec helpers; required if `Challenge.lean` exists)* | Commit |
| `lean/<NS>/Proofs/*.lean`, `lean/<NS>/Solution.lean` | Proof engineer *(proofs and public verified theorems)* | Commit |
| `lean/<NS>.lean` | Human-created top-level library entry point | Commit |

### 1.3 Opting In, Naming Defaults, and Writing for Human Readers

Specification content is **opted out by default**,
so you can formalize one section or definition at a time without touching surrounding prose.

> [!IMPORTANT]
> **Strict checking inside opted-in scopes and on `Invariant:` blocks:**
> - Inside an opted-in section or heading scope, **every** `<dfn>` paragraph is compiled (unrecognized descriptive definitions default to `predicate` and fail Stage 2 with `CompileError`).
>   Expect to add `lean-ignore` to prose-only `<dfn>` paragraphs inside opted-in sections.
> - Plain Markdown `Invariant:` blocks about an opted-in local `struct` or `sum` type are compiled automatically **even outside opted-in sections**; add `lean-ignore` to any prose-only invariant you do not want compiled.

- **Write clear prose for human readers first.**
  Never distort specification prose to satisfy a compiler pattern.
  When a definition, invariant, step, or theorem cannot be expressed naturally without awkward wording,
  keep the human-readable prose and use an escape hatch ([`lean-ignore`](#41-valid-author-input-attributes), [`lean-manual`](#41-valid-author-input-attributes), or [`lean-signature`](#41-valid-author-input-attributes) on [`.theorem` blocks](#33-normative-theorem-blocks-challengelean-and-lake-comparator)).
- **Opt in** with bare [`lean`](#41-valid-author-input-attributes) on `<section>`, HTML headings (`<h2>`–`<h6>`), `<div>`, `<table>`, `<dl>`, `<ul>`, `<ol>`, `<p>`, `<dfn>`, or `<div algorithm>`.
  Bare `lean` is optional whenever the same element already carries any other `lean-*` attribute except `lean-ignore` and `lean-aliasing-note`.
- **Opting in Markdown-headed sections:**
  Switch the heading to HTML (`<h2 id="tokens" lean>Tokens</h2>`) or wrap the section in `<section lean>...</section>`.
- Give `<dfn>`s an explicit `id` (or `oldids`) to keep manifest keys stable across wording edits.
- **Heading and container scopes:**
  A Lean attribute on a heading without `dfn` (`<h2>`–`<h6>`) applies until the next heading of equal or higher level;
  a sub-heading with `lean-ignore` suspends opt-in for that subsection only (including `.invariant` and `.theorem` blocks inside it).
  Container-level [`lean-params`](#41-valid-author-input-attributes) and [`lean-type`](#41-valid-author-input-attributes) on a heading, `<section>`, or non-algorithm `<div>` **require an active [`lean-kind`](#41-valid-author-input-attributes)** on that element or an enclosing scope (otherwise Bikeshed reports a fatal error rather than silently ignoring them).
- **Rely on inference and default naming first:**
  Author input attributes are optional unless noted, and explicit values always override inference.
  When `lean-name` is omitted, Bikeshed derives deterministic local names from the `<dfn>` text (by construct kind from [Section 2](#2-authoring-guide-for-all-lean-kinds)):
  - `set` and `predicate` → `is` + PascalCase (e.g., `digit rune` → `isDigitRune`; preserves an existing leading predicate verb such as `is`, `are`, `has`, `have`, `starts`, `ends`, `includes`, `contains`, `can`, `cannot`, `does`, or `do`).
  - `type`, `struct`, `enum`, `sum`, `set-family`, `grammar`, `invariant` → PascalCase (e.g., `widget record` → `WidgetRecord`).
  - `const`, `algorithm`, `state-machine`, `unit`, `lookup-table`, `alias`, struct fields, and enum/sum/state constructors → lowerCamelCase (e.g., `max retries` → `maxRetries`), with acronym-aware lowercasing (e.g., `XML token` → `xmlToken`), set-family suffix stripping, and Lean keyword escaping (`continue` → `continue_`).
  - For non-type definitions carrying `for="scope"` (such as `algorithm`, `predicate`, `const`, `set`, or `alias`), Bikeshed automatically prefixes the derived local name with the `for=` scope (e.g., `<dfn for="string">encode</dfn>` → `stringEncode`; struct-scoped `predicate`/`alias` definitions qualify as `<Struct>.<name>`).
- **Skipped automatically (no `lean-ignore` needed):**
  explanatory `<p>` paragraphs without `<dfn>` (unless consumed by a grammar rule or lookup table),
  `<dfn><var>...</var></dfn>` parameter-definition wrappers,
  unannotated `Theorem:` / `.theorem` blocks,
  `<pre>`, `<script>`, `<style>`,
  and non-normative elements (`.note`, `.example`, `.warning`, `.xxx`, `.non-normative`, `.informative`, `.domintro`),
  **except** [`Termination:` notes](#31-termination-notes) for loops and state machines.

### 1.4 Copy-Pasteable Minimal Recipes

#### Recipe A: Opt In a New Standalone Spec

Starting from a repo with `widget.bs` and the starter files under `lean/` from [Section 1.2](#12-metadata-lake-package-layout-and-file-lifecycle) (with `../.venv` activated):

```html
<!-- widget.bs -->
<pre class="metadata">
Title: Widget Spec
Shortname: widget
Level: none
Status: LS
ED: https://example.test/widget/
Editor: Spec Author
Lean-Namespace: Widget
Lean-Aliasing: no-aliasing
</pre>

<p lean-aliasing-note>In this specification, mutable lists, maps, and structs are never shared between variables or struct fields: modifying one cannot implicitly modify another, and they are never compared by object identity.</p>

<section lean>
<h2>Tokens</h2>
<p>The <dfn export id="c-delim">default delimiter</dfn> is "<code>:</code>".</p>
</section>
```

```bash
# 0. One-time Lake dependency resolution (creates lean/lake-manifest.json;
#    if offline, follow Appendix A instead)
lake --dir lean update

# 1. Stage 1 — Build published HTML with patched Bikeshed (writes widget.html)
bikeshed spec widget.bs widget.html

# 2. Stage 2 — Compile to Lean + JSON manifest (writes lean/Widget/Generated.lean
#    and lean/widget.lean-manifest.json, and checks in memory that HTML matches the manifest)
lake --dir lean env bikeshed2lean --input widget.bs

# 3. Stage 3 — Typecheck the generated Lean package (enforcing warningAsError = true)
lake --dir lean build
```

If a hand-written `lean/Widget/Prelude.lean` file sits next to the generated `lean/Widget/Generated.lean` (the `--output` path),
`bikeshed2lean` automatically adds `public import Widget.Prelude` to `lean/Widget/Generated.lean` (see [Section 3.4](#34-writing-lean-manual-bindings-preludelean-vs-speclean-and-the-5-layer-module-layout)).

#### Recipe B: Opt In a Single Algorithm in an Unopted Section

```html
<p>A <dfn export id="t-str" lean-manual="String">string</dfn> holds text.</p>

<div algorithm lean>
<p>To <dfn export id="op-echo">echo tag</dfn> given <var>input</var> (a [=string=]):</p>
<ol>
  <li>Return <var>input</var>.</li>
</ol>
</div>
```

*(If your spec imports a `string` type from an upstream spec via `Lean-Import`, you do not need the local `<dfn>` for `string`.)*

#### Recipe C: Add a Type Invariant in Plain Markdown

```markdown
<h2 lean>Records</h2>
<p>A <dfn export id="t-str" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="st-box">box</dfn> is a struct.</p>
<p>A [=box=]'s <dfn export for="box" id="f-box-label">label</dfn> is a [=string=]. It is initially the empty string.</p>

<h2>Additional Requirements</h2>

Invariant: Given <var>box</var> (a [=box=]), <var>box</var>'s [=box/label=] is not the empty string.
```

*(For opting in normative `Theorem:` blocks and running `lake comparator`, see the proof-engineer workflow in [Section 3.3](#33-normative-theorem-blocks-challengelean-and-lake-comparator).)*

### 1.5 Compilation, Built-In Checks, CI, and Failure-Mode Triage

Run `bikeshed2lean` through `lake --dir lean env` whenever the spec has a `lean/` Lake project so it automatically discovers upstream `*.lean-manifest.json` files from Lake packages.
If a standalone spec has no `Lean-Import` entries and no Lake project, you can also run `bikeshed2lean --input <spec>.bs` directly (skipping Lake manifest discovery).
Reserve repeatable `--import-manifest <path>` flags for hand-authored or non-Lean external manifests (see [ADR 0003](decisions/0003-cross-spec-symbol-manifest-and-resolution.md) for the JSON manifest format).

**Minimal CI install and check sequence (Linux runner):**

```bash
# Install Lean 4 (elan) and bubblewrap (for lake comparator's sandbox)
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
sudo apt-get update && sudo apt-get install -y bubblewrap

# Install patched Bikeshed and bikeshed2lean in an isolated venv
python3 -m venv /tmp/b2l-venv
source /tmp/b2l-venv/bin/activate
pip install "git+https://github.com/jyasskin/bikeshed.git@bikeshed2lean" "git+https://github.com/jyasskin/bikeshed2lean.git@bikeshed2lean"
bikeshed update

# Stage 1: HTML build with patched Bikeshed
bikeshed spec widget.bs widget.html
# Stage 2: Verify zero drift on Generated.lean, manifest, optional Challenge.lean / comparator.json, and lakefile.toml
lake --dir lean env bikeshed2lean --input widget.bs --check
# Stage 3: Typecheck all Lean modules
lake --dir lean build
# Stage 4 (once theorems exist): Verify Solution.lean against Challenge.lean
(cd lean && lake comparator)
```

When a build fails, the failing stage tells you who acts and which escape hatch applies:

| Stage & Owner | Command | Typical Failures | Fix / Escape Hatch |
| --- | --- | --- | --- |
| **1. HTML build** *(Spec editor)* | `bikeshed spec <spec>.bs <spec>.html` | Unknown `lean-*` typo, invalid [`lean-kind`](#41-valid-author-input-attributes)/[`lean-effect`](#41-valid-author-input-attributes), `Lean-Root`/`Lean-Import` syntax error, scoped `lean-params`/`lean-type` without `lean-kind`, `lean-type` on `<var>`, invalid `lean-signature`, Lean opt-in attributes on descendants of `.theorem`/`.invariant`, empty or whitespace-containing `id` on an opted-in `.theorem` or non-ignored `.invariant`. | Fix attribute spelling/placement or metadata; Bikeshed never runs Lean. |
| **2. Compiler & HTML check** *(Spec editor)* | `lake --dir lean env bikeshed2lean --input <spec>.bs [--check]` | Exit `1` (`CompileError: <file>:<line>: ...`): unrecognized prose/step/invariant/theorem, multiple theorems or invariants in one block, cyclic `<dfn lean-invariant>` group, unresolved link, missing [`Termination:` note](#31-termination-notes), missing normative citation for `Lean-Import`, HTML/manifest mismatch, or `--check` drift. | Split into one theorem/invariant per block, fix links, or add a `Termination:` note; use `lean-ignore`, `lean-manual` ([`Prelude.lean`](#34-writing-lean-manual-bindings-preludelean-vs-speclean-and-the-5-layer-module-layout)), or `lean-name` + `lean-signature`; re-run without `--check` on drift. |
| **3. Lean typecheck** *(Proof engineer)* | `lake --dir lean build` | Type mismatch, unprovable `Assert:` / termination step, or any Lean warning (`warningAsError = true`). | Add a `lean-type` / `lean-ret` / `lean-params` hint, adjust [`Prelude.lean` / `Spec.lean`](#34-writing-lean-manual-bindings-preludelean-vs-speclean-and-the-5-layer-module-layout), or fix the warning. |
| **4. Proof audit** *(Proof engineer)* | `(cd lean && lake comparator)` | Exit `1`: theorem statement mismatch between `Challenge.lean` and [`Solution.lean`](#34-writing-lean-manual-bindings-preludelean-vs-speclean-and-the-5-layer-module-layout), forbidden axiom, or `sorry` in `Solution.lean`. Exit `2`: missing `lean/lake-manifest.json` or `bubblewrap` unavailable. | Align `Solution.lean` theorem statements verbatim with `Challenge.lean` and finish proofs cleanly. On exit `2`, see the [Section 3.3 note](#33-normative-theorem-blocks-challengelean-and-lake-comparator). |

- If Stage 2 reports an **HTML/manifest mismatch**, the error lists the offending element ID and attributes — this indicates a Bikeshed/`bikeshed2lean` inconsistency rather than an authoring mistake; report it as a bug.
- Stage 4 uses `cd lean` because `lake comparator` reads `comparator.json` from the current directory by default.

---

## 2. Authoring Guide for All `lean-kind`s

All generated declarations go to `Generated.lean`.
Every opted-in definition belongs to one of the `lean-kind` values below.
Except where noted (`grammar` and pure-union `set`s without literals),
you can omit `lean-kind` and let Bikeshed and `bikeshed2lean` infer it from standard Bikeshed markup, prose, and `lean-manual` target casing.
The tables below list only kind-specific attributes (see [Section 1.3](#13-opting-in-naming-defaults-and-writing-for-human-readers) for default `lean-name` derivation and [Section 4](#4-attribute-and-metadata-reference-summary) for the full reference);
rows marked *(Proof engineer)* are optional Lean-level tuning that spec editors can skip.

> [!NOTE]
> **About the Section 2 examples:**
> Snippets in Sections 2.1–2.15 are excerpts from one shared illustrative spec (`widget.bs`),
> sharing definitions across §2 (`string`, `rune`, `list`, `RangeError` in §2.1; `c`, `EOF code point` in §2.2; `digit rune`, `upper rune`, `lower rune` in §2.3; `token text` in §2.5; `gadget` in §2.9)
> plus hand-written helpers shown in [Section 3.4](#34-writing-lean-manual-bindings-preludelean-vs-speclean-and-the-5-layer-module-layout) (`TagOracle`, `accept tag`).
> For complete, self-contained, end-to-end compiled `.bs` + `.lean` files you can inspect and run directly, see [`tests/manual/`](../tests/manual/).

---

### 2.1 `type`

Declares a primitive, external, or hand-written Lean type (almost always paired with `lean-manual`).

**How to structure prose/DOM:**
Write a normal `<dfn>` sentence and supply `lean-manual="<LeanType>"`.
When the last segment of `lean-manual` starts with an uppercase letter (such as `String`, `Char`, `List`, or `Widget.StepOut`) and no callable attributes or `<ol>` steps are present, Bikeshed infers `lean-kind="type"` automatically.

- For list-backed container type aliases (such as a stream buffer backed by `List`),
  add `lean-type="List"` so `bikeshed2lean` enables `String ↔ List Char` conversions and list operations on values of that type.
- For a manual wrapper over a generated refinement type,
  write `is a [non-empty] [=refined-type=]` in the `<dfn>` sentence;
  `bikeshed2lean` automatically records `"refined_base"` in the JSON symbol manifest (see [ADR 0003](decisions/0003-cross-spec-symbol-manifest-and-resolution.md) for the manifest schema).
- For manual sum/inductive constructors,
  write `lean-manual="<Ns>.<Type>.<ctor>"`;
  Bikeshed infers `lean-kind="const"`, `data-lean-member-of="<Type>"`, and `data-lean-ctor="<ctor>"` automatically from the 3-segment qualified target (use `lean-ctor` only to override the derived constructor name),
  and if the prose says `optionally with a(n) [=payload-type=]`,
  `bikeshed2lean` infers `value_type` as `Option <PayloadType>`.

**Example `.bs`:**

```html
<p>A <dfn export id="t-str" lean-manual="String">string</dfn> holds text.</p>
<p>A <dfn export id="t-cp" lean-manual="Char">rune</dfn> is a scalar character.</p>
<p>A <dfn export id="t-list" lean-manual="List">list</dfn> holds ordered elements.
<var>list</var> (a [=list=] of <var>Elem</var>) <dfn export for="list" id="op-list-contains" lean-manual="List.contains" lean-needs-equality="Elem">contains</dfn> <var>item</var> (a value of type <var>Elem</var>) if <var>item</var> is an element of <var>list</var>. They return a boolean.</p>
<p>A <dfn export id="t-range-err" lean-manual="String">RangeError</dfn> is an error type.</p>
<p>A <dfn export id="t-nonempty-tok" lean-manual="Widget.NonEmptyToken">non-empty token</dfn> is a non-empty [=token text=].</p>

<p>A <dfn export id="t-step-res" lean-manual="Widget.StepOut">step result</dfn> is one of:</p>
<p>An <dfn export id="t-step-err" lean-manual="Widget.StepOut.err">error</dfn> optionally with a [=rune=].</p>
```

**Effect on Lean / manifest:**
No Lean declaration is emitted in `Generated.lean` (the types live in Lean core or `Widget/Prelude.lean`).
In `widget.lean-manifest.json` ([ADR 0003](decisions/0003-cross-spec-symbol-manifest-and-resolution.md)), `#t-cp` binds to `Char`, `#t-nonempty-tok` records `"refined_base": "Widget.TokenText"`,
and `#t-step-err` records `"member_of": "StepOut"`, `"ctor": "err"`, and `"value_type": "Option Char"`.

**Relevant attributes:**

| Attribute | Effect on `type` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-manual` | Binds verbatim to a Lean stdlib or `<Namespace>.Prelude` type. | **Explicit** for manual types. |
| `lean-type="List"` | Marks a manual type alias as list-backed for sequence operations. | **Explicit** when wrapping `List`. |
| `lean-value-type` | Overrides the type expression used when referenced in type position (e.g. `Option Char` on a constructor). | Inferred from `optionally with a(n) [=T=]` on `lean-ctor` constructors; optional override otherwise. |
| `lean-ctor` | Overrides derived constructor name on a manual sum variant (3-segment `Ns.Parent.ctor` targets infer `data-lean-member-of` and `data-lean-ctor` automatically). | Optional override on manual constructors. |

---

### 2.2 `const`

Compiles a named literal constant (`String`, `Char`, `UInt8`, `Nat`, `Int`, or `Bool`),
or binds a manual constant / object slot (such as `this`, current character `c`, or an internal slot `g0`).

**How to structure prose/DOM:**
Write `The <dfn>name</dfn> is "<code>literal</code>".` (or a single `U+XXXX`, `0xHH`, integer, or boolean literal with no `<var>` or `<a>` references).
Bikeshed automatically infers `lean-kind="const"` and derives `lowerCamelCase` for `data-lean-name`.

**Example `.bs`:**

```html
<p>The <dfn export id="c-delim">default delimiter</dfn> is "<code>:</code>".</p>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs` (`#c-delim`). -/
def defaultDelimiter : String :=
  ":"
```

**Manual slot / constant form:**

```html
<p>The <dfn export id="c-cur" lean-kind="const" lean-manual="c">c</dfn> is the current code point.</p>
<p>The <dfn export id="c-eof" lean-kind="const" lean-manual="none">EOF code point</dfn> marks the end of input.</p>
<p>Each widget object (referred to as <dfn id="slot-this" lean-kind="const" lean-manual="this">this</dfn> inside setter steps) has an associated:</p>
<ul>
  <li><dfn export id="slot-gadget" lean-kind="const" lean-manual="g0">gadget</dfn>: a [=gadget=].</li>
</ul>
```

For manual slots formatted as `<dfn lean-kind="const" lean-manual="g0">gadget</dfn>: a [=gadget=].`,
`bikeshed2lean` infers the slot's type (`Gadget`) automatically for Web IDL setter parameter inference.

**Relevant attributes:**

| Attribute | Effect on `const` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-type` | Overrides constant type (e.g. `Nat` vs `Int`, or explicit type on a `lean-manual` const). | Inferred from literal / slot prose; optional override. |
| `lean-manual` | Binds to an existing Lean constant, enum value, or ambient variable (`c`, `this`, `g0`). | **Explicit** when manual. |

---

### 2.3 `set`

Compiles a character (`Char`), byte (`UInt8`), or polymorphic `[CharLike C]` membership predicate from prose.

**How to structure prose/DOM:**
Write a sentence defining membership with `U+XXXX` / `0xHH` literals, inclusive ranges (`in the range U+0030 (0) to U+0039 (9), inclusive`), `greater than`, `not`, `excluding`, and disjunctions/conjunctions of other sets.

- **Inferred `lean-kind="set"`:**
  inferred automatically whenever the sentence mentions `U+XXXX` or `0xHH` literals (without `whose`, `if`, `consisting`, `followed by`, or imperative verbs),
  or whenever the `<dfn>` is a member of a local `set-family`.
- **When explicit `lean-kind="set"` is needed:**
  if a set is defined purely by combining other sets with **no** `U+XXXX` / `0xHH` literals (such as `An <dfn>alnum rune</dfn> is a [=digit rune=] or a [=lower rune=].`),
  put `lean-kind="set"` on the `<dfn>` or on the enclosing heading (e.g. `<h2 lean-kind="set" lean-params="{C : Type} [CharLike C] (c : C)">`).

**Example `.bs`:**

```html
<p>A <dfn export id="s-digit">digit rune</dfn> is a [=rune=] in the range U+0030 (0) to U+0039 (9), inclusive.</p>
<p>An <dfn export id="s-upper">upper rune</dfn> is a [=rune=] in the range U+0041 (A) to U+005A (Z), inclusive.</p>
<p>A <dfn export id="s-lower">lower rune</dfn> is a [=rune=] in the range U+0061 (a) to U+007A (z), inclusive.</p>
<p>An <dfn export id="s-alnum" lean-kind="set">alnum rune</dfn> is a [=digit rune=] or a [=lower rune=].</p>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs` (`#s-digit`). -/
def isDigitRune (char : Char) : Bool :=
  (0x0030 ≤ char.toNat && char.toNat ≤ 0x0039)

/-- Compiled from `widget.bs` (`#s-upper`). -/
def isUpperRune (char : Char) : Bool :=
  (0x0041 ≤ char.toNat && char.toNat ≤ 0x005A)

/-- Compiled from `widget.bs` (`#s-lower`). -/
def isLowerRune (char : Char) : Bool :=
  (0x0061 ≤ char.toNat && char.toNat ≤ 0x007A)

/-- Compiled from `widget.bs` (`#s-alnum`). -/
def isAlnumRune (char : Char) : Bool :=
  isDigitRune char || isLowerRune char
```

**Relevant attributes:**

| Attribute | Effect on `set` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-type` | Sets concrete element type (`Char`, `UInt8`, or shorthand `CharLike`). | Defaults to `Char` (or `UInt8` for `0xHH` byte sets); optional override (inheritable from a container with `lean-kind="set"`). |
| `lean-params` *(Proof engineer)* | Explicit binder list for optional polymorphic `[CharLike C]` sets. | Inferred for concrete `Char`/`UInt8` sets; **explicit** for polymorphic binders (inheritable from a container with `lean-kind="set"`). |
| `lean-value-type` | Lean value type when this set is referenced in type position (e.g. a refined subset represented as `Char`). | Optional (inferred from `lean-refined-type` if present). |
| `lean-refined-type` *(Proof engineer)* | Also generates a proof-carrying refinement `structure` for values satisfying the set. | **Explicit** when a refinement struct is desired. |
| `lean-ctor` | Constructor name when this `set` is a member of a `set-family`. | Optional (defaults to lowerCamelCase of `<dfn>` text). |
| `lean-deriving` *(Proof engineer)* | Overrides `deriving` clauses on the enclosing `set-family` enum if set on a member. | Optional override. |

---

### 2.4 `set-family`

Groups a family of related `set` definitions into a closed Lean `inductive` enum plus a `.contains : <Family> → <ElemType> → Bool` dispatch function (enabling automated closed-family `Assert:` proofs).

**How to structure prose/DOM:**
Introduce the family with `A <dfn>family name</dfn> is a set of code points:` (or `is a set of bytes`, or `is one of:`).
Then define each member `set` with `The <dfn>member</dfn> is a(n) [=family name=] consisting of ...`.
Bikeshed infers `lean-kind="set-family"` on the family, infers `lean-kind="set"` and `data-lean-member-of="<Family>"` on every member,
and keeps member `lean-kind="set"` even when you supply `lean-ctor`.

**Example `.bs`:**

```html
<p>An <dfn export id="sf-mask">escape mask</dfn> is a set of code points:</p>
<p>The <dfn export id="s-mask-base" lean-ctor="base" lean-name="inBaseMask">base escape mask</dfn> is an [=escape mask=] consisting of U+0020 ( ) and U+0025 (%).</p>
<p>The <dfn export id="s-mask-ext" lean-ctor="extended" lean-name="inExtendedMask">extended escape mask</dfn> is an [=escape mask=] consisting of [=base escape mask=] and U+003A (:).</p>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs` (`#s-mask-base`). -/
def inBaseMask (char : Char) : Bool :=
  char == ' ' || char == '%'

/-- Compiled from `widget.bs` (`#s-mask-ext`). -/
def inExtendedMask (char : Char) : Bool :=
  inBaseMask char || char == ':'

/-- Set family enum generated from `widget.bs` `EscapeMask` set-family definitions. -/
inductive EscapeMask where
  | base
  | extended
  deriving DecidableEq, Repr

def EscapeMask.contains : EscapeMask → Char → Bool
  | .base => inBaseMask
  | .extended => inExtendedMask
```

**Relevant attributes:**

| Attribute | Effect on `set-family` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-type` | Element type passed to `.contains` (`Char` or `UInt8`). | Defaults to `Char`; optional override. |
| `lean-deriving` *(Proof engineer)* | `deriving` clauses on the generated `inductive` (default `DecidableEq, Repr`). | Optional override. |
| `lean-ctor` *(on member `set`s)* | Names each enum constructor cleanly (e.g. `base`, `extended`). | Optional override (defaults to lowerCamelCase of member `<dfn>` text). |

---

### 2.5 `predicate`

Compiles a `Bool`-returning predicate over strings, lists, structs, or other values from a declarative sentence, a `<ul>` conjunction/disjunction (`if all/any of the following are true:`), or an `<ol>`.

**How to structure prose/DOM:**
- Parameter types are inferred from canonical post-variable `<var>x</var> (a [=type=])` clauses (including sentence-leading predicates like `<var>s</var> (a [=string=]) <dfn>is a valid code</dfn> if ...`), post-`<dfn>` subjects (`A <dfn>token text</dfn> is a [=string=] whose ...`), or typed constants in disjunctive predicates (`is [=A=] or [=B=]`).
- Adding `lean-refined-type="<StructName>"` emits a proof-carrying refinement `structure` alongside the predicate and automatically defaults `data-lean-value-type` to `<Namespace>.<StructName>` so downstream parameters and struct fields referencing this `<dfn>` use the refined type.

**Example `.bs`:**

```html
<p>A <dfn export id="p-token" lean-refined-type="TokenText">token text</dfn> is a [=string=] whose code points are all [=digit rune=]s.</p>

<p><var>s</var> (a [=string=]) <dfn export id="p-valid-code">is a valid code</dfn> if all of the following are true:</p>
<ul>
  <li>Its length is 2.</li>
  <li><var>s</var> starts with "<code>w</code>".</li>
</ul>
```

**Generated Lean 4 (key declarations):**

```lean
/-- Compiled from `widget.bs` (`#p-token`). -/
def isTokenText (input : String) : Bool :=
  input.toList.all (fun char => isDigitRune char)

/-- Refinement type compiled from `widget.bs` (`#p-token`). -/
structure TokenText where
  val : String
  valid : isTokenText val = true := by decide
-- Plus generated `TokenText.ext`, `DecidableEq`, `Repr`, `Coe TokenText String`, `of?`, and `toList`.

/-- Compiled from `widget.bs` (`#p-valid-code`). -/
def isValidCode (s : String) : Bool :=
  (((s.toList.length) == 2)) && ((s.startsWith "w"))
```

**Relevant attributes:**

| Attribute | Effect on `predicate` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-params` *(Proof engineer)* | Explicit parameter binders (only needed for optional polymorphic `{S C : Type} [StringLike S C] [CharLike C]` binders or type overrides). | Inferred for concrete subjects, prose type variables, and `<var> (a <type>)`. |
| `lean-needs-equality` | Adds `[BEq <Var>]` constraints for prose type variables declared in the predicate header (inheritable from enclosing headings/sections). | **Explicit** when comparing generic elements with `==`. |
| `lean-needs-inhabited` | Adds `[Inhabited <Var>]` constraints for prose type variables declared in the predicate header (inheritable from enclosing headings/sections). | **Explicit** when a generic element needs `default`. |
| `lean-refined-type` *(Proof engineer)* | Emits proof-carrying `structure <Ident>` + standard coercion/extensionality helpers. | **Explicit** when generating a refinement type. |
| `lean-value-type` | Lean type used when the predicate `<dfn>` is referenced as a type noun. | Defaults to `<Namespace>.<RefinedType>` when `lean-refined-type` is set; optional override (e.g. `String`). |
| `lean-context-params` | Ambient context parameters threaded to callers. | Propagated transitively from callees; optional override. |

---

### 2.6 `enum`

Compiles a finite enumeration (`inductive`) from a `<table>`, `<dl>`, or `<ul>` containing constructor `<dfn>`s,
an inline `<dfn lean-kind="enum">` paragraph with sibling `<dfn for="...">` members,
or state-machine `<dt><dfn>` states (covered in [Section 2.13](#213-state-machine)).

**How to structure prose/DOM:**
- **Container form:**
  Place `lean-name="<EnumName>"` on a `<table>`, `<dl>`, or `<ul>` whose entries contain `<dfn>` constructors.
  Bikeshed infers `lean-kind="enum"` automatically (as long as a `<table>` does not have `<th><a>` lookup-table header links and a `<dl>` does not have `initially` struct-field prose),
  propagates `data-lean-member-of="<EnumName>"` to every inner `<dfn>`,
  and derives `lowerCamelCase` `data-lean-ctor` names (e.g. `empty-widget` → `emptyWidget`).
- **Inline prose form:**
  Write `<dfn lean-kind="enum">widget mode</dfn>` in a `<p>` alongside sibling `<dfn for="widget mode"><code>strict</code></dfn>` and `<dfn for="widget mode"><code>lenient</code></dfn>` members (linking any repeated mention in the same paragraph with `<a>` rather than a duplicate `<dfn>`).
  Bikeshed propagates `data-lean-member-of="WidgetMode"` and `data-lean-ctor` automatically to the sibling members, and call/switch sites reference them via `<a for="widget mode"><code>strict</code></a>`.

**Example `.bs`:**

```html
<table lean-name="ParseErr" lean-spec-name-fn="specName">
  <tr><td><dfn export id="e-empty">empty-widget</dfn></td></tr>
  <tr><td><dfn export id="e-bad-rune">bad-rune</dfn></td></tr>
</table>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs`. -/
inductive ParseErr where
  | emptyWidget
  | badRune
  deriving DecidableEq, Repr

def ParseErr.specName : ParseErr → String
  | .emptyWidget => "empty-widget"
  | .badRune => "bad-rune"
```

**Relevant attributes:**

| Attribute | Effect on `enum` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-name` *(on container)* | Names the `inductive` type and triggers container enum inference. | **Explicit** on the `<table>` / `<dl>` / `<ul>` container. |
| `lean-ctor` *(on member `<dfn>`)* | Overrides derived `lowerCamelCase` constructor name. | Optional override. |
| `lean-spec-name-fn` *(on container)* | Emits `<Enum>.<fn> : <Enum> → String` returning each constructor's original `<dfn>` text. | **Explicit** when needed. |
| `lean-deriving` *(on container; Proof engineer)* | Overrides `deriving` clauses (default `DecidableEq, Repr`). | Optional override. |

---

### 2.7 `sum`

Compiles a prose tagged-union definition into a Lean `inductive`, `Inhabited` instance, per-variant `is<Ctor>` discriminators, and automatic `Coe` instances for unambiguous single-payload variants
(proof engineers: see [ADR 0009](decisions/0009-prose-sum-types-invariants-and-assert-proofs.md) for the automatically generated helper lemmas).

**How to structure prose/DOM (two supported styles):**
1. **Bullet-list (`<ul>`) sum container (canonical):**
   Write `A <dfn>parent name</dfn> is one of the following:` (or `is either:`) followed by a `<ul>` whose `<li>` items each define a variant — either by linking to an existing type (`<li>a [=token text=]</li>`, which derives the constructor name from the linked type) or by defining a sibling `<dfn for="parent name">` variant (with an optional parenthetical payload type or an unnamed `a list of [zero or more] <elem type>s` alternative, which defaults to `.list`).
   Zero-payload unit variants (such as an empty-sentinel variant) compile to nullary constructors.
2. **Single-paragraph (`is either ... or ...`) form:**
   Write `A <dfn>parent name</dfn> is either ... or ...` in a single `<p>` using sibling `<dfn for="parent name">` variant definitions (two or more named variants, or a named variant paired with `a list of [zero or more] <elem type>s`).

In both styles, Bikeshed automatically infers `lean-kind="sum"` on the parent and variants,
deriving `data-lean-member-of` and `data-lean-ctor` (stripping trailing words shared with the parent name, so `raw payload` for `widget payload` becomes `.raw`).

**Example `.bs`:**

```html
<p>A <dfn export id="sum-payload" lean-name="Payload">widget payload</dfn> is one of the following:</p>
<ul>
  <li>a <dfn export for="widget payload" id="sum-payload-raw">raw payload</dfn> (a [=string=])</li>
  <li>a list of zero or more [=string=]s</li>
</ul>
```

**Generated Lean 4 (key declarations):**

```lean
/-- Compiled from `widget.bs` (`#sum-payload`). -/
inductive Payload where
  | raw (val : String)
  | list (val : List String)
  deriving DecidableEq, Repr

instance : Inhabited Payload := ⟨.list []⟩

def Payload.isRaw : Payload → Bool
  | .raw _ => true
  | _ => false

def Payload.isList : Payload → Bool
  | .list _ => true
  | _ => false
```

**Relevant attributes:**

| Attribute | Effect on `sum` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-ctor` *(on variant `<dfn>`)* | Overrides derived constructor name. | Optional override. |
| `lean-deriving` *(Proof engineer)* | Overrides `deriving` clauses (default `DecidableEq, Repr`). | Optional override. |

---

### 2.8 `lookup-table`

Compiles a multi-column `<table>` into a key-membership predicate (`key → Bool`) and/or a key-to-value lookup function (`key → Option Val` or `key → Val` when fallback prose is present).

**How to structure prose/DOM:**
Define the key and/or value concepts in the preceding `<p>` and link to them from `<th><a>...</a></th>` cells in the table's header row.
Bikeshed automatically infers `lean-kind="lookup-table"` on both the `<table>` and the `<dfn>`s linked by its `<th>` headers.
`bikeshed2lean` infers:

- key and value column indices and `<dfn>` anchors from `<th><a>` cells,
- key and value Lean types (including refined key types) from the `<dfn>` prose and cell literals,
- `Option` nullability when any value cell is `null`,
- non-`Option` fallback values from prose such as `for any other ... is <val>` or `otherwise ... is <val>`.

**Example `.bs`:**

```html
<p>A <dfn export id="lt-tag">reserved tag</dfn> is a [=string=] listed in the first column of the following table,
with its <dfn export id="lt-weight">default weight</dfn> (null or a nonnegative integer) in the second column:</p>
<table>
  <tr><th>[=reserved tag=]</th><th>[=default weight=]</th></tr>
  <tr><td>"alpha"</td><td>10</td></tr>
  <tr><td>"beta"</td><td>null</td></tr>
</table>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs` (`#lt-weight`). -/
def defaultWeight (key : String) : Option Nat :=
  match key with
  | "alpha" => some 10
  | "beta" => none
  | _ => none

/-- Compiled from `widget.bs` (`#lt-tag`). -/
def reservedTag (key : String) : Bool :=
  key == "alpha" || key == "beta"
```

**Relevant attributes:**

| Attribute | Effect on `lookup-table` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-params` / `lean-ret` *(on `<dfn>`)* | Overrides inferred key parameter or return type. | Optional override. |

---

### 2.9 `struct`

Compiles a specification record into a Lean `structure` with typed fields, inferred initial defaults, and optional `<Struct>.Invariant`.

**How to structure prose/DOM (two supported styles):**

1. **`<dl>`-style structs (canonical):**
   Either place a lead-in `<p>` (`A <dfn>gadget</dfn> is a struct:` or `Each counter maintains an associated:`) immediately before a `<dl>` containing `<dt><dfn for="gadget">field</dfn></dt>` and `<dd><p>... initially ...</p></dd>` (reading the field type and initial value from the first `<p>` child of `<dd>`, or inline `<dd>` text),
   or write a standalone `<dl lean-name="CounterState">` (multiple `<dt>`s may share one `<dd>`).
   Bikeshed infers `lean-kind="struct"` on the `<dl>` from `initially` in `<dd>` and derives `data-lean-field` and `data-lean-member-of` on each `<dt><dfn>`.
2. **Paragraph-style fields:**
   Write `A <dfn>gadget</dfn> is a struct.` (Bikeshed infers `lean-kind="struct"`),
   then declare each field in possessive or `has a(n) [associated]` prose using `<dfn for="gadget">field</dfn>` with `It is initially ...` or `, initially ...` for its default.
   Bikeshed automatically opts in each field `<dfn>` with derived `data-lean-field` and `data-lean-member-of` (while ensuring predicates like `has a <dfn for="gadget">raw payload</dfn> if ...` are not misclassified as fields).

**Example `.bs` (paragraph style, plus helper predicates used in later examples):**

```html
<p>A <dfn export id="st-gadget" lean-name="Gadget">gadget</dfn> is a struct.</p>
<p>A [=gadget=]'s <dfn export for="gadget" id="f-gadget-tag">tag</dfn> is a [=string=]. It is initially the empty string.</p>
<p>A [=gadget=]'s <dfn export for="gadget" id="f-gadget-payload">payload</dfn> is a [=widget payload=]. It is initially « ».</p>
<p>A [=gadget=] <dfn export for="gadget" id="p-gadget-raw" lean-name="Gadget.hasRaw">has a raw payload</dfn> if its [=gadget/payload=] is a [=widget payload/raw payload=].</p>
<p>A [=gadget=] <dfn export for="gadget" id="p-gadget-reserved" lean-name="Gadget.isReserved">is reserved</dfn> if its [=gadget/tag=] is a [=reserved tag=].</p>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs`. -/
structure Gadget where
  tag : String := ""
  payload : Payload := .list []
  deriving Repr, Inhabited
```

**Example `.bs` (`<dl>` style):**

```html
<dl lean-name="CounterState">
  <dt><dfn id="cs-total">total</dfn></dt>
  <dd>A nonnegative integer, initially 0.</dd>
</dl>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs`. -/
structure CounterState where
  total : Nat := 0
  deriving Repr, Inhabited
```

**Relevant attributes:**

| Attribute | Effect on `struct` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-name` | Names the `structure` (defaults to `PascalCase` on `<dfn>`; **explicit** on `<dl>`). | Optional on `<dfn>`; **explicit** on `<dl>`. |
| `lean-deriving` *(Proof engineer)* | Overrides `deriving` clauses (default `Repr`, plus `Inhabited` when all fields have defaults; `DecidableEq` is omitted by default—see [Section 3.5](#35-identity-is-equality-equals-and-type-equality)). | Optional override. |
| `lean-type` *(on field `<dfn>`)* | Overrides the inferred Lean type of a specific field. | Optional override. |
| `lean-ignore` *(on field `<dfn>`)* | Omits a prose-only field from the generated `structure`. | Optional opt-out. |

---

### 2.10 `unit`

Compiles an escaped or composite token unit used inside writing grammars (`lean-kind="grammar"`).

**How to structure prose/DOM:**
- **Form 1 (escaped unit):**
  `An <dfn>escaped rune</dfn> is [consisting of] U+0025 (%) followed by two [=digit rune=]s.`
  Bikeshed infers `lean-kind="unit"` from a single `U+XXXX` literal + `followed by` + a linked `set` predicate.
- **Form 2 (composite unit):**
  `A <dfn>token unit</dfn> is a [=lower rune=] or an [=escaped rune=].` (or `are [=lower rune=]s and [=escaped rune=]s`).
  Bikeshed infers `lean-kind="unit"` whenever a `<dfn>` combines a `set` with a local Form-1 `unit`.

**Example `.bs`:**

```html
<p>An <dfn export id="u-esc" lean-name="escapedRune">escaped rune</dfn> is U+0025 (%) followed by two [=digit rune=]s.</p>
<p>A <dfn export id="u-tok" lean-name="tokenUnit">token unit</dfn> is a [=lower rune=] or an [=escaped rune=].</p>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs` (`#u-esc`). -/
def escapedRuneList (chars : List Char) : Bool :=
  Bikeshed2Lean.hasPairMatching '%' isDigitRune chars

def escapedRune (str : String) : Bool :=
  escapedRuneList str.toList

/-- Compiled from `widget.bs` (`#u-tok`). -/
def tokenUnit (excluded : Char → Bool) (chars : List Char) : Bool :=
  Bikeshed2Lean.matchesEscapedUnits isLowerRune '%' isDigitRune excluded chars
```

---

### 2.11 `grammar`

Compiles declarative writing-grammar rules into Lean 4 `Prop` definitions (`... (input : String) : Prop`),
automatically ordered so rules can appear in any reading order in prose,
with automatic `lean-context-params` propagation and optional `Option <Struct>` context discovery.

**How to structure prose/DOM:**
Place `lean-kind="grammar"` on the grammar section heading (e.g. `<h3 lean-kind="grammar">`) or on individual grammar `<dfn>`s.
(If an ordinary algorithm or predicate lives inside a `lean-kind="grammar"` heading scope, override it with `lean-kind="algorithm"` or `lean-kind="predicate"`.)

Supported grammar prose includes:
- sequences (`followed by`, `optionally followed by`; fold any shared suffix into the lead-in sentence before a `<ul>` rather than putting a dangling post-list suffix paragraph after `</ul>`),
- repetitions (`zero or more`, `one or more`, `between M and N`, `separated from each other by U+XXXX`),
- `<ul>` alternatives (`must be one of the following:`),
- `<dl class="switch">` conditional branches,
- negative lookaheads (`that does not start with ...` or `, and [must] not start with ...`),
- decimal ranges (`a decimal integer between 0 and 255, inclusive`),
- predicate filters (`must be an [=oracle-accepted tag=]`, defined below using `accept tag` from [Section 3.4](#34-writing-lean-manual-bindings-preludelean-vs-speclean-and-the-5-layer-module-layout)),
- optional context preconditions (`requires a non-null [=base gadget=]`, `when a non-null [=base gadget=] is given`, `switching on [=base gadget=]`, `if [=base gadget=] has ...`, where `base gadget` is an optional [=gadget=] from [Section 2.9](#29-struct)) — which automatically synthesize `(base : Option Gadget)` and propagate it to dependent rules without writing `lean-context-params`.

**Example `.bs`:**

```html
<!-- Helper predicate and optional context noun used by the grammar below -->
<p><var>s</var> (a [=string=]) is an <dfn export id="p-oracle-tag">oracle-accepted tag</dfn> if running [=accept tag=] on <var>s</var> returns true.</p>
<p>A <dfn export id="t-base-gadget">base gadget</dfn> is null or a [=gadget=].</p>

<h3 id="sec-grammar" lean-kind="grammar">Writing Grammar</h3>

<p>A <dfn export id="g-word">valid word</dfn> is one or more [=token unit=]s.</p>
<p>A <dfn export id="g-tag">valid tag</dfn> must be an [=oracle-accepted tag=].</p>
<p>A <dfn export id="g-rel">relative widget string</dfn> requires a non-null [=base gadget=] and must be a [=valid tag=], followed by U+002F (/), followed by a [=valid word=].</p>
<p>A <dfn export id="g-widget">valid widget string</dfn> must be one of the following:</p>
<ul>
  <li>A [=valid tag=].</li>
  <li>A [=relative widget string=].</li>
</ul>
```

Notice that **zero** `lean-context-params` attributes are written here:
`(oracle : TagOracle)` propagates automatically from `oracleAcceptedTag` (which calls `accept tag`, defined in [Section 3.4](#34-writing-lean-manual-bindings-preludelean-vs-speclean-and-the-5-layer-module-layout)),
and `(base : Option Gadget)` is discovered automatically from `requires a non-null [=base gadget=]` and propagated to `ValidWidgetString`.

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs` (`#g-word`). -/
def ValidWord (input : String) : Prop :=
  tokenUnit (fun _ => false) input.toList = true ∧ input ≠ ""

/-- Compiled from `widget.bs` (`#g-tag`). -/
def ValidTag (oracle : TagOracle) (input : String) : Prop :=
  oracleAcceptedTag oracle input = true

/-- Compiled from `widget.bs` (`#g-rel`). -/
def RelativeWidgetString (oracle : TagOracle) (base : Option Gadget) (input : String) : Prop :=
  base.isSome = true ∧ (∃ (part1 : String) (part2 : String), (ValidTag oracle part1) ∧ (ValidWord part2) ∧ input = part1 ++ "/" ++ part2)

/-- Compiled from `widget.bs` (`#g-widget`). -/
def ValidWidgetString (oracle : TagOracle) (base : Option Gadget) (input : String) : Prop :=
  (ValidTag oracle input) ∨ (RelativeWidgetString oracle base input)
```

**Relevant attributes:**

| Attribute | Effect on `grammar` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-context-params` | Explicit ambient parameters (such as `(mode : String)` for a `<dl class="switch">` on a plain `<var>`). | Propagated transitively from callees and auto-discovered for `Option <Struct>` refs; optional override. |

---

### 2.12 `algorithm`

Compiles imperative `<div algorithm>` blocks, heading-hosted `<hN dfn algorithm>` definitions, single-sentence imperative or declarative `<p>` algorithms, and anonymous `<div algorithm="... setter">` blocks into Lean 4 `def`s.

**How to structure prose/DOM:**
- **`lean-kind="algorithm"`** is inferred automatically on `<div algorithm>` (without a state-machine `<dl>`), `<hN dfn algorithm>`, `<ol>`-backed `<p>`s, `To <dfn>...</dfn>` paragraphs, and value-returning declarative `<p>`s (`is the result of ...`, `<obj>'s <dfn>...</dfn> is the ...`).
- **`lean-params`** is inferred from canonical post-variable parameter headers:
  `given <var>x</var> (a [=string=])`,
  `<var>cursor</var> (a [=cursor=] for <var>input</var>)` (ignoring nested `<var>` references inside the parenthetical type clause),
  `an optional <var>mode</var> (a [=mode=])`,
  and nullable/defaulted forms such as `<var>base</var> (null or a [=gadget=]) with default null`,
  `<var>flag</var> (a boolean) with default false`,
  `<var>mode</var> (a [=mode=]) with default [=default mode=]` (unrecognized `with default` values, legacy `(default ...)`, or unbalanced parentheses fail closed with `CompileError`).
  Only `nonnegative integer` (or `non-negative integer`) maps automatically to `Nat`; bare `number` and bare `integer` fail closed unless explicitly typed or annotated.
  For generic collection operations, write prose type variables (`of <var>Elem</var>`, `from <var>Key</var> to <var>Value</var>`, `[a value] of type <var>Elem</var>`, omitting single-use `of <var>Elem</var>` when the element type is unused elsewhere in the signature) and declare local typeclass bounds with section-scopable `lean-needs-equality` and `lean-needs-inhabited`.
  Supply explicit `lean-params` only when you need custom polymorphic binders (such as `[StringLike S C]`), custom parameter types overriding the prose noun, or handler-state conventions.
- **`lean-effect`** is inferred automatically across callers and callees:
  1. `except`: throws an exception (`throw a [=RangeError=]`), inferring the error type from the thrown `<type-ref>`.
  2. `parse`: records an error enum constructor or transitively calls a `parse` algorithm, inferring the error enum type automatically.
  3. `option`: returns `failure` (without error constructors) or transitively calls an `option` algorithm.
  4. `mut-pos`: advances its last `Nat` parameter (or calls a `mut-pos` helper passing an unshadowed `Nat` parameter), returning `α × Nat` (or `Nat` if void); can also be stated explicitly with `updating <var>position</var>` in the header.
  5. `mut-self`: mutates its first parameter in place — declared either via `lean-effect="mut-self"` or naturally in header prose via `, in place,` / `in place` / `updating <var>`.
     Undeclared in-place mutation fails closed with `CompileError` across all specifications.
  6. `pure`: default when none of the above apply.
  7. `mut-queue` *(explicit only)*: a queue-processing handler loop that drains an input queue and returns `(optionalError, outputQueue, remainingInputQueue)`.
  8. `state-machine`: inferred on state-machine algorithms (see [Section 2.13](#213-state-machine)).
- **`lean-ret`** is inferred from explicit header return clauses (`They return [failure|null|nothing or] <T>.`, `which return <T>:`, `a tuple of <T1> and <T2>`, disjunctive variants sharing a `sum` or dotted-`const` parent type, `if these steps return true`, `To check if ...`, `into a(n) <T>`, single-sentence delegation), state-machine callers (`<Struct> × List <Err>`), and `mut-self` / `mut-pos` / mutating-`except` defaults.
  Bare untyped container returns (such as `a [=list=]` without `of <var>Elem</var>`) fail closed rather than guessing an element type.
  Supply explicit `lean-ret` for refined return-type upgrades (such as upgrading `String` to a generated refinement type like `TokenText`), polymorphic return types, or dependent return types.
- **Canonical imperative body prose:**
  - **Conditions:** use `is` / `is not` / `is neither A nor B` for identity and linked `<a for=/>equals</a>` / `does not <a for=/>equal</a>` for equality; unlinked bare `equals` and factored or elided comparison subjects fail closed.
  - **Inline control flow:** require `, then` on inline `If` / `Otherwise, if` steps (`If <cond>, then <action>.`), cap inline `and`-joined actions at `2` (unpacking 3+ actions into nested `<ol>` steps), use nested `<ol>` for `For each` loops inside `<ol>` algorithms, and avoid reversed `Return ... if ...` or `Append to <var> <val>` wording.
  - **Sum-type dispatch:** use `<dl class="switch">` for payload-destructuring dispatches on a `sum` type (omitted constructors automatically compile to a no-op `pure ()`, so empty `"Do nothing."` arms are unnecessary).
- **`lean-state-type`** (on non-state-machine algorithms) is inferred from a local `<dl>` struct placed between a heading-hosted `<hN dfn algorithm>` and its `<ol>`, or from bare (non-possessive) references to fields of a unique local struct inside the `<ol>`.
- **`lean-context-params`** propagates transitively across every caller (algorithms, setters, state machines, and grammar rules) from a single root declaration.

**Example `.bs` (covering `lean-elem-fn`, `mut-pos`, `mut-self` + leading `Assert:`, `parse` + propagated `oracle`, `except`, and heading-hosted `<h4 dfn algorithm>` + `<dl>` struct):**

```html
<!-- Single-sentence range-shift with lean-elem-fn -->
<p>To <dfn export id="op-lower" lean-name="lowercaseString" lean-elem-fn="lowerRune">lowercase</dfn> <var>input</var> (a [=string=]), replace all [=upper rune=]s in <var>input</var> with their corresponding [=lower rune=]s.</p>

<!-- Inferred mut-pos -->
<div algorithm>
<p>To <dfn export id="op-collect-digits">collect digits</dfn> from <var>input</var> (a [=string=]), updating <var>position</var> (a position variable):</p>
<ol>
  <li>Let <var>result</var> be the empty string.</li>
  <li>
    <p>While <var>position</var> is not past the end of <var>input</var> and the code point at <var>position</var> in <var>input</var> is a [=digit rune=]:</p>

    Note: Termination: each iteration strictly decreases the number of remaining code points in <var>input</var>.

    <ol>
      <li>Append the code point at <var>position</var> in <var>input</var> to <var>result</var>.</li>
      <li>Advance <var>position</var> by 1.</li>
    </ol>
  </li>
  <li>Return <var>result</var>.</li>
</ol>
</div>

<!-- Explicit mut-self with leading Assert: proof parameter -->
<div algorithm>
<p>To <dfn export id="op-shorten" lean-name="Gadget.shorten">shorten</dfn> <var>g</var> (a [=gadget=]), in place:</p>
<ol>
  <li>Assert: <var>g</var> does not [=gadget/has a raw payload|have a raw payload=].</li>
  <li>Let <var>items</var> be <var>g</var>'s [=gadget/payload=].</li>
  <li>Remove <var>items</var>'s last item, if any.</li>
</ol>
</div>

<!-- Inferred parse + error type + propagated context param -->
<div algorithm>
<p>To <dfn export id="op-parse-tag">parse tag</dfn> given <var>input</var> (a [=string=]):</p>
<ol>
  <li>If <var>input</var> is the empty string, then record an [=empty-widget=] error and return failure.</li>
  <li>If the result of running [=accept tag=] on <var>input</var> is false, then record a [=bad-rune=] error and return failure.</li>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<!-- Inferred except -->
<div algorithm>
<p>To <dfn export id="op-require-nonempty">require non-empty</dfn> given <var>input</var> (a [=string=]):</p>
<ol>
  <li>If <var>input</var> is the empty string, then throw a [=RangeError=].</li>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<!-- Heading-hosted algorithm with inferred lean-state-type from sibling <dl> -->
<h4 dfn algorithm export id="op-step-tracker" lean-name="stepTracker" lean-params="(st : StepTracker)" lean-ret="Nat × StepTracker">Step tracker</h4>
<p>Each tracker maintains an associated:</p>
<dl lean-name="StepTracker">
  <dt><dfn id="st-steps">steps</dfn></dt>
  <dd>A nonnegative integer, initially 0.</dd>
</dl>
<ol>
  <li>Set [=steps=] to [=steps=] + 1.</li>
  <li>Return [=steps=].</li>
</ol>
```

**Generated Lean 4 (signatures and key bodies):**

```lean
def lowerRune (char : Char) : Char := ...
def lowercaseString (input : String) : String :=
  String.ofList (input.toList.map lowerRune)

def collectDigits (input : String) (position : Nat) : String × Nat := ...

def Gadget.shorten (g : Gadget) (_precondition : Gadget.hasRaw g = false := by b2l_assert) : Gadget := ...

def parseTag (oracle : TagOracle) (input : String) : Bikeshed2Lean.ParseOutcome ParseErr String := ...

def requireNonEmpty (input : String) : Except String String := ...

def stepTracker (st : StepTracker) : Nat × StepTracker := ...
```

*(Leading `Assert:` steps become caller proof parameters with automatic proof defaults; see [Section 3.2](#32-normative-invariant-blocks-and-assert-steps) and [Section 3.7](#37-reading-generated-and-hand-written-lean-code).)*

**Relevant attributes:**

| Attribute | Effect on `algorithm` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-params` *(Proof engineer for custom polymorphic binders)* | Explicit parameter binder list. | Inferred for concrete `<var> (a <type>)` / `with default`, prose type variables (`of <var>Elem</var>`), setters, and subjects; **explicit** for custom `{...}` binders or type overrides. |
| `lean-needs-equality` | Adds `[BEq <Var>]` constraints for prose type variables declared in the header (inheritable from enclosing headings/sections). | **Explicit** when comparing generic elements with `==`. |
| `lean-needs-inhabited` | Adds `[Inhabited <Var>]` constraints for prose type variables declared in the header (inheritable from enclosing headings/sections). | **Explicit** when a generic element needs `default`. |
| `lean-ret` *(Proof engineer for refined/dependent returns)* | Return payload type (inside `Option`/`Except`/`ParseOutcome`/`× Nat` for effectful algorithms). | Inferred from `They return` / `which return` header prose and effect defaults; **explicit** for refined return upgrades or polymorphic/dependent return types. |
| `lean-effect` *(Proof engineer for `mut-queue`)* | Calling convention (`pure`, `option`, `except`, `parse`, `state-machine`, `mut-pos`, `mut-self`, `mut-queue`). | Inferred for all except `mut-queue` and in-place mutations without `, in place,` / `updating <var>`; optional override. |
| `lean-context-params` | Ambient parameters threaded into this function and all callers. | Propagated transitively; **explicit** only at the root declaration (usually a `lean-manual` oracle helper). |
| `lean-state-type` | Local state struct name for bare field reads/writes. | Inferred from sibling `<dl>` struct or unique bare local struct field refs; optional override. |
| `lean-elem-fn` *(Proof engineer)* | Also emits the element-level helper on range-shift sequence transforms. | **Explicit** when the helper is desired. |
| `lean-ignore` *(on `<li>`)* | Skips an individual step inside `<ol>`. | Optional opt-out. |

---

### 2.13 `state-machine`

Compiles a `<div algorithm>` containing a `<dl class="switch">` (or `<dl>` introduced by `state machine` prose) into a state enum (`<StateType>` with `rank` from the visible `Termination:` note),
a local environment record (`<EnvType>`) holding the pre-loop variables,
per-state step handlers with machine-checked termination,
and a driver function.
*(Proof engineers: see [ADR 0004](decisions/0004-polymorphic-state-machine-and-parser-dialect.md) and [ADR 0009](decisions/0009-prose-sum-types-invariants-and-assert-proofs.md) for the generated `StepM` handlers, progress lemmas, and state-invariant bundles.)*

**How to structure prose/DOM:**
- Write a `<div algorithm>` containing `switching on <var>state</var>` followed by a `<dl class="switch">` whose `<dt><dfn>` elements name each state (multiple `<dt>`s may share a single `<dd>`).
- Bikeshed infers `lean-kind="state-machine"` automatically on the `<div algorithm>` and normalizes every `<dt><dfn>` state with `data-lean-kind="enum"`, `data-lean-member-of="<StateType>"`, and `data-lean-ctor` (stripping any trailing word `state`).
- Provide a [`Termination:` note](#31-termination-notes) right above the `<dl>` giving a numeric rank for each state.
- Error enum types and `lean-context-params` are inferred automatically from referenced error constructors and callees.

**Example `.bs`:**

```html
<div algorithm="parse-widget" lean-name="parseWidget" lean-state-type="WidgetState">
<p>The <dfn export id="sm-widget">widget parser</dfn> takes <var>input</var> (a [=string=]):</p>
<ol>
  <li>Let <var>gadget</var> be a new [=gadget=].</li>
  <li>Let <var>buffer</var> be the empty string.</li>
  <li>Let <var>state</var> be [=tag state=].</li>
  <li>Let <var>pointer</var> be a pointer for <var>input</var>.</li>
  <li>
    <p>Keep running the following state machine by switching on <var>state</var>:</p>

    Note: Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: tag state = 2, body state = 1.

    <dl class="switch">
      <dt><dfn id="st-tag">tag state</dfn></dt>
      <dd>
        <ol>
          <li>Assert: <var>buffer</var> is a [=token text=].</li>
          <li>If [=c=] is the [=EOF code point=], then set <var>gadget</var>'s [=gadget/tag=] to <var>buffer</var> and return.</li>
          <li>Otherwise, if [=c=] is U+003A (:):
            <ol>
              <li>Set <var>gadget</var>'s [=gadget/tag=] to <var>buffer</var>.</li>
              <li>Set <var>buffer</var> to the empty string.</li>
              <li>Set <var>state</var> to [=body state=].</li>
            </ol>
          </li>
          <li>Otherwise, if [=c=] is a [=digit rune=], then append [=c=] to <var>buffer</var>.</li>
          <li>Otherwise, [=bad-rune=] error.</li>
        </ol>
      </dd>
      <dt><dfn id="st-body">body state</dfn></dt>
      <dd>
        <ol>
          <li>If [=c=] is the [=EOF code point=], then return.</li>
          <li>Otherwise, append [=c=] to <var>buffer</var>.</li>
        </ol>
      </dd>
    </dl>
  </li>
  <li>Return <var>gadget</var>.</li>
</ol>
</div>
```

**Generated Lean 4 (key declarations):**

```lean
/-- State enum for `parseWidget` (`widget.bs`). -/
inductive WidgetState where
  | tag
  | body
  deriving DecidableEq, Repr, Inhabited

/-- Termination rank for `WidgetState`: each step must advance the pointer or move to a strictly smaller rank. -/
def WidgetState.rank : WidgetState → Nat
  | .tag => 2
  | .body => 1

/-- Mutable state threaded through `parseWidget` steps. -/
structure WidgetEnv where
  gadget : Gadget := ({} : Gadget)
  buffer : String := ""
  deriving Repr

-- Plus per-state step handlers, termination proofs, and the `parseWidget` driver function.
```

**Relevant attributes:**

| Attribute | Effect on `state-machine` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-state-type` | Names the generated state enum (propagated as `data-lean-member-of` to `<dt><dfn>` states) and derives the environment struct name (e.g., `WidgetState` → `WidgetEnv`). | Optional (defaults from algorithm name); **explicit** to choose a clean type pair like `WidgetState` / `WidgetEnv`. |
| `lean-params` | Explicit driver parameter binders (including `with default ...` optional args). | Inferred from header `<p>`; optional override. |
| `lean-context-params` | Ambient parameters threaded to step handlers and driver. | Propagated transitively from callees; optional override. |
| `lean-ctor` *(on `<dt><dfn>`)* | Overrides derived state constructor name (which strips trailing `state`). | Optional override. |
| `lean-ignore` *(on `<li>`)* | Skips an individual step. | Optional opt-out. |

---

### 2.14 `alias`

Compiles a synonym, converse, or negated wrapper calling another compiled definition with its exact (or permuted) parameters.

**How to structure prose/DOM:**
Bikeshed automatically infers `lean-kind="alias"` for all four standard spec idioms (and `bikeshed2lean` resolves the target symbol and `<var>` permutation automatically):

1. **Negated sibling predicate** in the same `<p>` (`is not X` or `does not X` following a sibling `<dfn>` defining `is X` or `X`).
2. **Synonym** (`<dfn>A</dfn> is a synonym for [=B=].`).
3. **Converse parenthetical** (`(and conversely, <var>big</var> is a <dfn>superset</dfn> of <var>small</var>)`).
4. **Imperative forwarding** (`To <dfn>A</dfn> ... is to [=B=] ...`).

**Example `.bs`:**

```html
<p><var>input</var> (a [=string=]) <dfn export id="p-is-empty-tok">is blank</dfn> if <var>input</var> is the empty string.
<var>input</var> (a [=string=]) <dfn export id="p-is-not-empty-tok">is not blank</dfn> if it is not [=is blank|blank=].</p>
<p>An <dfn export id="a-syn-blank" lean-name="isEmptyText">empty text</dfn> is a synonym for a [=string=] that [=is blank=].</p>

<p><var>small</var> (a [=list=] of <var>Elem</var>) is a <dfn export id="p-subset" lean-name="isSubset" lean-needs-equality="Elem">subset</dfn> of <var>big</var> (a [=list=] of <var>Elem</var>)
(and conversely, <var>big</var> is a <dfn export id="a-superset" lean-name="isSuperset">superset</dfn> of <var>small</var>)
if, for each <var>item</var> of <var>small</var>, <var>big</var> [=list/contains=] <var>item</var>.</p>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs` (`#p-is-empty-tok`). -/
def isBlank (input : String) : Bool :=
  (Bikeshed2Lean.isIdentical (input) (""))

/-- Compiled from `widget.bs` (`#p-is-not-empty-tok`). -/
def isNotBlank (input : String) : Bool :=
  !(isBlank input)

/-- Compiled from `widget.bs` (`#a-syn-blank`). -/
def isEmptyText (input : String) : Bool :=
  isBlank input

/-- Compiled from `widget.bs` (`#p-subset`). -/
def isSubset {Elem : Type} [BEq Elem] (small : List Elem) (big : List Elem) : Bool :=
  (small).all (fun item => (big.contains item))

/-- Compiled from `widget.bs` (`#a-superset`). -/
def isSuperset {Elem : Type} [BEq Elem] (big : List Elem) (small : List Elem) : Bool :=
  isSubset small big
```

---

### 2.15 `invariant`

Declares a named invariant group (`def <Name> : <Type> → Prop`) composed from a `<ul>` of inline `.invariant` blocks, direct `#id` links to standalone `.invariant` blocks, and references to other invariant groups.

**How to structure prose/DOM:**
Write `<dfn lean-invariant>` (see the [`lean-invariant` reference](#41-valid-author-input-attributes) for its Bikeshed defaults and automatic opt-in) immediately followed by a `<ul>`.
See [Section 3.2](#32-normative-invariant-blocks-and-assert-steps) for full syntax, mixed-list examples, and cycle-checking rules.

---

## 3. Cross-Cutting Constructs

### 3.1 `Termination:` Notes

Every opted-in algorithm step beginning "While" and every state machine needs a visible note explaining why it ends (loops written with "For each" over a finite sequence do not need one).
The note stays visible to human readers by design so termination reasoning is part of the published specification;
`bikeshed2lean` parses the note against the fixed forms below (not arbitrary free-form prose), looking inside the `<li>` containing a "While" step (or right before a state machine's `<dl class="switch">`), and exits `1` with `CompileError: <file>:<line>: ...` if a required note is missing or unrecognized.
Write `Note: Termination: ...` or `<p class="note">Termination: ...</p>`;
both Unicode minus (`−`, U+2212) and ASCII hyphen (`-`) are accepted.

Recognized `Termination:` forms:

1. **State-machine lexicographic measure** *(state machines only)*:
   ```markdown
   Note: Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: tag state = 2, body state = 1.
   ```
   Accepts `remaining code points`, `remaining bytes`, or `remaining items`.
   The state names must match the `<dt><dfn>` texts in the `<dl>` (case-insensitively), and the integers become `<StateType>.rank`.

2. **Remaining elements in a sequence** *(pure `mut-pos` and `parse` loops)*:
   ```markdown
   Note: Termination: each iteration strictly decreases the number of remaining code points in <var>input</var>.
   ```
   Accepts `remaining bytes`, `remaining code points`, `remaining code units`, or `remaining items` (with optional `the number of`).

3. **Bounded subtraction (`N − var`)**:
   ```markdown
   Note: Termination: each iteration strictly decreases 8 − <var>slotIndex</var>.
   ```

4. **Queue consumer with optional pending error** *(paired with `lean-effect="mut-queue"` calls)*:
   ```markdown
   Note: Termination: each iteration strictly decreases the length of <var>itemQueue</var> plus 1 if <var>pendingError</var> is non-null.
   ```

5. **Sequence length difference (`length − var`, with optional `+ N` offset and optional linked `length` function)**:
   ```markdown
   Note: Termination: each iteration strictly decreases <var>input</var>'s [=code point length=] + 1 − <var>position</var>.
   ```
   Also accepts `the [code point] length of <var>input</var> [+ N] − <var>position</var>`.
   When `length` or `code point length` is an `<a>` link to a compiled length function, `bikeshed2lean` emits calls to that linked function in the termination proof in `Generated.lean`.

6. **Linked termination rank function** *(calls a compiled measure function on `<var>obj</var>` and an optional second `<var>arg</var>` via `on`, `for`, or `of`)*:
   ```markdown
   Note: Termination: each continuing iteration strictly decreases <var>processor</var>'s [=remaining work=] on <var>input</var>.
   ```
   Also accepts `each iteration` and omits `on <var>input</var>` for single-argument measures.

7. **Direct decreasing variable** *(supports `Nat` and signed `Int`, emitting `.toNat` for `Int` variables compared with `< 0`)*:
   ```markdown
   Note: Termination: each iteration strictly decreases <var>remaining</var>.
   ```

---

### 3.2 Normative `Invariant:` Blocks and `Assert:` Steps

#### Type Invariants (`Invariant:` / `.invariant`) and Named Invariant Groups (`<dfn lean-invariant for=...>`)

Patched Bikeshed adds a dedicated `.invariant` block (leaving `<assert>` and inline `Assert:` untouched) and a `<dfn lean-invariant>` definition type for named invariant groups.
Plain Markdown `Invariant:` works **anywhere** in a specification—even outside an opted-in section—whenever its subject is an opted-in local `struct` or `sum`.
Bind the invariant's subject explicitly with **`Given <var>x</var> (a [=type=]), ...`** (using `<div class="invariant">` with `<ul class="brief">` bullets for multi-clause invariants):

```markdown
Invariant: Given <var>g</var> (a [=gadget=]), if <var>g</var> [=gadget/is reserved=], then <var>g</var>'s [=gadget/payload=] is a [=list=] (never a [=widget payload/raw payload=]).
```

- **Strict one invariant per block:**
  Each non-ignored `.invariant` block must state a single invariant (a single `<p>` or a `<div class="invariant">` with a `Given ...` lead-in `<p>` and `<ul class="brief">` conjunct bullets).
  When a `.invariant` block omits an explicit `id`, Bikeshed automatically synthesizes a content-hashed `invariant-<8hex>` `id`;
  give the block an explicit `id` (non-empty and whitespace-free) if links to it should survive wording edits.
  Lean opt-in attributes are not allowed on strict descendants of `.invariant` blocks.
  Explanatory `, i.e., ...` glosses are stripped automatically, so editors can keep human-readable clarifications alongside normative prose.
- Add `<p class="invariant" lean>` to make `bikeshed2lean` error when the block's subject does not resolve to an opted-in local type.
- Add `lean-ignore` to an individual `.invariant` block (or an enclosing heading/section) to skip a prose-only invariant.

**Named invariant groups (`<dfn lean-invariant for="...">` + `<ul>`):**
Use a possessive header with an explicit `for=` attribute naming the subject type (`A [=gadget=]'s <dfn lean-invariant for="gadget" lean-name="Gadget.Invariant">invariants</dfn> are:`), immediately followed by a `<ul>`.
`bikeshed2lean` resolves `for=` directly to the subject local `struct` or `sum` and fails closed on missing `for=` or unclaimed opted-in `.invariant` blocks once a type defines an explicit `<Type>.Invariant` group.
Supply `lean-name="<Type>.Invariant"` on a type's primary invariant group (and e.g. `lean-name="BaseGadgetInvariant"` on extension groups); omitting `lean-name` derives `PascalCase` from the `<dfn>` text (such as `Invariants`):

```html
<p>A [=gadget=]'s <dfn lean-invariant for="gadget" lean-name="Gadget.Invariant">invariants</dfn> are:</p>
<ul>
  <li><a href="#inv-gadget-reserved">The reserved-gadget payload invariant</a>.</li>
  <li><p class="invariant" id="inv-gadget-label">Given <var>g</var> (a [=gadget=]), <var>g</var>'s [=gadget/label=] is not the empty string.</p></li>
</ul>

<p>A [=base gadget=]'s <dfn lean-invariant for="base gadget" lean-name="BaseGadgetInvariant">invariants</dfn> are:</p>
<ul>
  <li>All of a [=gadget=]'s <a for="gadget">invariants</a>.</li>
  <li><p class="invariant" id="inv-base-gadget-path">Given <var>g</var> (a [=gadget=]), if <var>g</var>'s [=gadget/kind=] is "<code>local</code>", then <var>g</var>'s [=gadget/payload=] is a non-empty [=list=].</p></li>
</ul>
```

Each `<li>` in the group's `<ul>` may be:
1. An inline `.invariant` block (`<li><p class="invariant">...</p></li>` or `<li class="invariant">...</li>`),
2. A direct `#id` link (`<a href="#inv-...">`) to a standalone `.invariant` block defined elsewhere in the spec, or
3. A link to another `<dfn lean-invariant>` group of the same subject type (`<a for="gadget">invariants</a>`).

`bikeshed2lean` resolves `for=` directly to the subject local `struct` or `sum`, checks that invariant-group dependencies are acyclic (`CompileError` on cycles), orders groups topologically, and emits each group with provenance citing both `#<group-id>` and the contributing `#<invariant-id>` anchors.
Atomic invariant clauses route through the same expression compiler as algorithm conditions (supporting possessive field access, `Option` nullability checks such as `if <var>g</var>'s [=gadget/parent=] is non-null, then <var>g</var>'s [=gadget/parent=]'s <a for="gadget">invariants</a> are satisfied`, sum-variant guards, predicate/grammar checks, and `<ul class="brief">` conjunctions).
Extension groups (such as `BaseGadgetInvariant`) never overwrite the subject type's canonical `<Type>.Invariant` used by state machines and setters:

```lean
/-- Invariant `Gadget.Invariant` for `Gadget`, compiled from `widget.bs`:L42 (`#invariant-gadget-invariants`; clauses: `#inv-gadget-reserved`, `#inv-gadget-label`). -/
def Gadget.Invariant (record : Gadget) : Prop :=
  (Gadget.isReserved record = true → Payload.isList record.payload = true) ∧ record.label ≠ ""

/-- Invariant `BaseGadgetInvariant` for `Gadget`, compiled from `widget.bs`:L48 (`#invariant-base-gadget-invariants`; clauses: `#invariant-gadget-invariants`, `#inv-base-gadget-path`). -/
def BaseGadgetInvariant (record : Gadget) : Prop :=
  Gadget.Invariant record ∧ (record.kind = "local" → (∃ items, record.payload = .list items ∧ items ≠ []))
```

Type invariants describe completed, post-parse records:
state-machine parsers assume the invariant on read-only base inputs and entry records,
not on the mutating output record mid-parse while its fields are still being populated.

#### Algorithm `Assert:` Steps

> [!WARNING]
> **Leading `Assert:` steps change the Lean function signature.**
> Any `Assert:` step placed before the first non-assert step in an algorithm's `<ol>` becomes an explicit proof parameter that every caller must prove.
> If an assertion is meant only as prose documentation rather than a formal caller precondition, mark that list item `<li lean-ignore>`.

`bikeshed2lean` compiles normative `Assert:` list items in three contexts (exiting `1` with `CompileError: <file>:<line>: ...` if an assertion cannot be compiled):

1. **Leading algorithm `Assert:` steps** (before the first non-assert step in an `<ol>`):
   compiled into proof parameters (`(precondition : ...)` or `(precondition1 : ...)`, `(precondition2 : ...)`, prefixed with `_` when unused in the body) on the generated Lean function (with automatic proof discharge at call sites when possible).
   For `mut-self` algorithms asserting a struct sum-predicate (like `Gadget.shorten` in [Section 2.12](#212-algorithm)),
   `bikeshed2lean` automatically narrows the sum field and emits a preservation theorem in `Generated.lean`.
2. **Mid-algorithm `Assert:` steps** (inside a loop or branch):
   compiled into an inline proof step (including closed `set-family` inclusion checks).
3. **State-machine `<ol>` and `<dd>` `Assert:` steps:**
   pre-loop `Assert:` steps become entry proof preconditions,
   while per-state `<dd>` `Assert:` steps (such as `Assert: <var>buffer</var> is a [=token text=].`) become per-state entry preconditions on that state's step handler.

---

### 3.3 Normative `Theorem:` Blocks, `Challenge.lean`, and `lake comparator`

Patched Bikeshed supports `Theorem:` paragraph shorthand and `<p class="theorem">` / `<div class="theorem">` callouts.

#### Proof Engineer Recipe: Opt In a Theorem and Verify Proofs with `lake comparator`

Building on `digit rune` and `alnum rune` from [Section 2.3](#23-set):

1. **Annotate the theorem in `widget.bs`:**

   ```html
   <p class="theorem" id="theorem-digit-alnum" lean-name="digitRune_is_alnumRune">For any <var>char</var> (a [=digit rune=]), <var>char</var> is an [=alnum rune=].</p>
   ```

2. **Create `lean/Widget/Spec.lean`** from the [Section 3.4 template](#34-writing-lean-manual-bindings-preludelean-vs-speclean-and-the-5-layer-module-layout), add `public import Widget.Spec` and `public import Widget.Solution` to `lean/Widget.lean` ([Section 3.4](#34-writing-lean-manual-bindings-preludelean-vs-speclean-and-the-5-layer-module-layout) template), and create `lean/Widget/Solution.lean`:

   ```lean
   -- lean/Widget/Solution.lean
   module

   public import Widget.Spec

   namespace Widget

   public theorem digitRune_is_alnumRune (char : Char) (inputValid : isDigitRune char = true) :
       isAlnumRune char = true := by
     simp [isAlnumRune, inputValid]

   end Widget
   ```

3. **Generate `lean/Widget/Challenge.lean` and `lean/comparator.json`, build, and audit with `lake comparator`:**

   ```bash
   lake --dir lean env bikeshed2lean --input widget.bs

   # Build the Lean package
   lake --dir lean build

   # Judge Widget.Solution against Widget.Challenge
   (cd lean && lake comparator)
   ```

   The generated `lean/comparator.json` follows Lake's [`comparator.json` schema](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator-config):

   ```json
   {
     "challenge_module": "Widget.Challenge",
     "solution_module": "Widget.Solution",
     "theorem_names": [
       "Widget.digitRune_is_alnumRune"
     ],
     "permitted_axioms": [
       "propext",
       "Quot.sound",
       "Classical.choice"
     ]
   }
   ```

   *(Note: [`lake comparator`'s sandbox](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator-requirements) requires `bubblewrap` (`bwrap`) with unprivileged user namespaces on Linux; in local environments without `bwrap`, run `(cd lean && lake comparator --inadvisably-no-sandbox)`.)*

#### Theorem Compilation Rules

Opt individual `.theorem` blocks in explicitly via `lean`, `lean-name`, or `lean-signature` **directly on `<p class="theorem">` or `<div class="theorem">`** (strictly **one theorem per `.theorem` block**).
Lean opt-in attributes are not allowed on strict descendants of `.theorem` blocks;
split multiple theorems into separate `.theorem` blocks.
When a `.theorem` block omits an explicit `id`, Bikeshed automatically synthesizes a content-hashed `theorem-<8hex>` `id` (like `.example`), which changes whenever the theorem's wording changes;
give the theorem an explicit `id` (non-empty and whitespace-free) if links to it should survive wording edits:

- **Prose compilation (primary path, aiming for `0` `lean-signature` annotations):**
  Each prose `.theorem` block compiles through a unified first-order-logic proposition compiler (sharing its `Prop` combinator core with `.invariant` blocks) into one `public theorem ... := by sorry` obligation in `<NS>/Challenge.lean` (omitting `lean-name` derives a `lowerCamelCase` name from the block's `id`).
  A prose `<div class="theorem">` may use a lead-in `<p>` plus `<ul class="brief">` conjunct bullets for multi-part conclusions.
  Supported prose forms include:
  - **Universal quantifiers & post-var typing (`For any ...`):**
    `For any <var>x</var> (a [=type=]), ...` (using `is` for equational theorems, `let <var>r</var> be the result of running [=algo=] ...` for local bindings, and `(updating <var>p</var> to <var>p'</var> ...)` for tuple-out-parameter algorithms).
    Implications in theorems and invariants require explicit `if <cond>, then <prop>` (comma-only `if <cond>, <prop>` fails closed).
  - **Precondition-guarded state-machine & parser theorems:**
    `Whenever the preconditions of [=parser=] hold, let <var>result</var> be the result of running [=parser=]; ...`
    (automatically threading the parser's state-machine preconditions and invariant witnesses without duplicating them in prose, and projecting state-machine results with `Bikeshed2Lean.StateMachineResult.toParseOutcome`).
    For invariant-carrying state machines, `bikeshed2lean` automatically emits `public theorem <driver>_state_assertions_hold : Nonempty <driver>_Invariants := by sorry` in `<NS>/Challenge.lean` without requiring a prose `.theorem` block.
  - **Unique parse trees (`∃!`):**
    `For any <var>input</var> (a [=valid widget string=]), there exists a unique <var>tree</var> (a parse tree of a [=valid widget string=]) such that <var>tree</var> renders to <var>input</var>.`
    Links directly to the grammar rule `<dfn>` (`ValidWidgetString` → `ValidWidgetParseTree` + `.render`) and compiles to `∃! tree : ValidWidgetParseTree, tree.render = input` using `Bikeshed2Lean.ExistsUnique`.
- **Explicit signature escape hatch (`lean-name` + `lean-signature`):**
  Prefer prose compilation (`0` `lean-signature`s is the goal for normal specifications).
  When a theorem truly requires Lean-only syntax that prose cannot express cleanly,
  annotate the `.theorem` element directly with **both** `lean-name="..."` (required whenever `lean-signature` is used) and `lean-signature="..."`.
  A `<div class="theorem" lean-name="..." lean-signature="...">` block may contain multiple explanatory `<p>` paragraphs describing that single theorem.
- **Challenge & comparator invariants:**
  - `<NS>/Challenge.lean` imports `<NS>.Spec` and emits `set_option warn.sorry false` so package-level `warningAsError = true` allows intentional challenge `sorry` stubs while still catching other warnings.
    Each generated theorem carries a `/-- ... -/` docstring containing the normalized spec prose and ``Compiled from `<spec>.bs`:L<line> (`#<id>`).``.
    **Never** import `<NS>.Challenge` from `<NS>.lean` or `<NS>.Solution`.
  - Theorem statements in `Solution.lean` must match `Challenge.lean` verbatim — including type-alias (`abbrev`) names rather than their expansions (observed in the Lake bundled with Lean `v4.36.0`); only parameter names may differ.
  - Published HTML emits **zero** `data-lean-*` attributes on `.theorem` elements or their descendants, and `bikeshed2lean` keeps theorems outside `manifest["symbols"]` ([ADR 0003](decisions/0003-cross-spec-symbol-manifest-and-resolution.md)).

---

### 3.4 Writing `lean-manual` Bindings (`Prelude.lean` vs. `Spec.lean`) and the 5-Layer `module` Layout

Formalized packages layer their Lean `module` files in dependency order — (1) `<NS>/Prelude.lean` (pre-`Generated`) → (2) `<NS>/Generated.lean` → (3) `<NS>/Spec.lean` (post-`Generated`, builds without `Proofs/` or `Solution.lean`) → (4) `<NS>/Proofs/*.lean` + `<NS>/Solution.lean` → (5) `<NS>.lean` — as summarized in the [file-lifecycle table](#file-lifecycle-summary) and [ADR 0010](decisions/0010-lean-module-five-layer-package-layout.md).

**Minimal module templates (for Layers 3–5):**

```lean
-- lean/Widget/Spec.lean (proof engineer)
module

public import Widget.Generated

@[expose] public section
namespace Widget
-- Post-Generated helpers, serializers, and parse tree types go here.
end Widget
end
```

```lean
-- lean/Widget/Proofs/Basic.lean (proof engineer)
module

public import Widget.Spec

namespace Widget
theorem helper : True := trivial
end Widget
```

```lean
-- lean/Widget/Solution.lean (proof engineer)
module

public import Widget.Spec
import Widget.Proofs.Basic  -- private import keeps internal proof scripts hidden

namespace Widget
-- Public theorems matching Widget/Challenge.lean go here.
end Widget
```

```lean
-- lean/Widget.lean (top-level package entry point)
module

-- public import Widget.Prelude  -- uncomment if you create lean/Widget/Prelude.lean
public import Widget.Generated
public import Widget.Spec
public import Widget.Solution
```

**`Prelude.lean` vs. `Spec.lean` rule of thumb:**
Every `lean-manual` target referenced directly inside `Generated.lean` **must exist before `Generated.lean`** (in Lean core, an upstream `Lean-Import`, or `<NS>/Prelude.lean`).
By contrast, `lean-manual` helpers that reference types compiled in `Generated.lean` (such as generated refinement structures) and are only used by `Spec.lean`, `Challenge.lean`, or downstream specs belong in `<NS>/Spec.lean` rather than `<NS>/Prelude.lean` — `Challenge.lean` imports `<NS>.Spec`, so compiled theorems and `Spec.lean` definitions can reference them cleanly without circular imports.

**Inference vs. explicit attributes on `lean-manual` definitions:**
`bikeshed2lean` compiles strictly from Bikeshed's in-memory DOM and imported JSON manifests — it **never parses `.lean` source files or invokes Lean's elaborator**.
However, Bikeshed and `bikeshed2lean` infer most `lean-manual` metadata automatically from target casing and prose headers:

- **`lean-kind`**: inferred automatically from the `lean-manual` target's casing/shape and callable attributes (`UpperCamelCase` last segment → `type`; `is<Upper>` or `lean-ret="Bool"` → `predicate`; callable attrs, `<ol>`, or `To ...` → `algorithm`; `lean-ctor`, 1-segment target, or 3-segment `Ns.Type.ctor` → `const`). Supply explicitly only to override inference.
- **`lean-params` and `lean-ret`**: inferred from `<p>` header prose (`<var>x</var> (a <T>)`, `of <var>Elem</var>`, `They return <T>.`) just like compiled definitions. Supply explicitly only for custom polymorphic binders, refined return upgrades, or headers that do not spell out types.
- **`lean-effect`** *(required when non-`pure`)*: e.g. `option`, `except`, `parse`, `mut-pos`, `mut-self`, or `mut-queue`.
- **`lean-context-params`** *(required on root oracle helpers)*: declare once on the manual oracle helper (e.g. `lean-context-params="(oracle : TagOracle)"`) and let `bikeshed2lean` propagate it automatically to every caller and grammar rule.
- **`lean-type`** *(when needed)*: e.g. `lean-type="List"` on list-backed type aliases, or an explicit type on a manual `const`.
- **`lean-ctor`** *(optional override on manual constructors; 3-segment `Ns.Type.ctor` derives it automatically; see [Section 2.1](#21-type))*.

*(Proof engineer)* **`Assert:` preconditions on `lean-manual` callables:**
When a `lean-manual` algorithm starts with `Assert:` steps in Bikeshed prose,
declare one trailing `Prop` parameter per leading `Assert:` step, in order, with `:= by b2l_assert` (for example `(_precondition : ... := by b2l_assert)`, prefixing with `_` if unused in the body),
so callers and `Challenge.lean` theorem statements can omit routine proof arguments automatically.
Ensure `Prelude.lean` or `Spec.lean` imports `Bikeshed2Lean` (or `Bikeshed2Lean.Tactics`) via `public import` so [`b2l_assert`](#automated-proof-tags-and-tactics-b2l_-b2l_) is in scope.

**Example `Prelude.lean` + `.bs` pair:**

```lean
-- lean/Widget/Prelude.lean (auto-imported by lean/Widget/Generated.lean)
module

@[expose] public section

namespace Widget

structure TagOracle where
  accepts : String → Bool

structure NonEmptyToken where
  val : String

end Widget

end
```

```html
<!-- widget.bs -->
<p>A <dfn export id="t-nonempty-tok" lean-manual="Widget.NonEmptyToken">non-empty token</dfn> is a non-empty [=token text=].</p>
<p>To <dfn export id="op-oracle" lean-manual="oracle.accepts" lean-context-params="(oracle : TagOracle)">accept tag</dfn> given <var>s</var> (a [=string=]), run the host's tag-acceptance oracle on <var>s</var>. They return a boolean.</p>
```

---

### 3.5 Identity (`is`), Equality (`equals`), and Type `equality`

`bikeshed2lean` separates value identity from structural equality (see [ADR 0012](decisions/0012-value-identity-equality-and-future-store-monad.md)):

- **Identity (`is` / `identical to`):**
  compiles to `Bikeshed2Lean.isIdentical`, guarded by `Bikeshed2Lean.ValueIdentity`.
  Instances exist for value types (primitives, `Option` of value types, `CharLike` / `StringLike`, generated enums/state enums, and refinement structs over value types; see ADR 0012),
  and are intentionally omitted for `List`, `Prod`, plain structs, and sum types so accidental reference-identity checks fail Lean typechecking.
  *(Proof engineer)* Manual nominal sequence types (`A <dfn lean-manual="Ns.OctetSeq">octet sequence</dfn> is a sequence of [=octets=].`) should be wrapper `structure`s implementing `ValueIdentity` and `Bikeshed2Lean.SeqLike` (without `Coe` from `List`).
- **Equality (linked `<a for=/>equals</a>` / `does not <a for=/>equal</a>` / `is [not] equal to`):**
  compiles to Lean `==` / `!=` (`BEq`); unlinked bare `equals` fails closed.
- **Type `equality` definitions (`instance : BEq <Type>`):**
  Because structs omit `DecidableEq` by default, `equals` on a struct requires an opted-in `equality` definition in one of three forms (inside an opted-in section or marked `<p lean>` / `<div algorithm lean>`):
  1. **Itemwise:** `<p lean>A [=gadget=]'s [=equality=] is <a for=struct>itemwise equality</a>.</p>`
  2. **Declarative:** `<p lean>A [=gadget=]'s [=equality=], given <var>A</var> (a [=gadget=]) and <var>B</var> (a [=gadget=]), returns true if <var>A</var>'s [=gadget/tag=] is <var>B</var>'s [=gadget/tag=]; otherwise false.</p>`
  3. **Imperative:** `<div algorithm="gadget equality" lean>` with header `A [=gadget=]'s [=equality=], given ...` and `<ol>` steps.

  Emitted `instance : BEq <Type>` blocks are ordered topologically after referenced helpers and before callers,
  and override `DecidableEq` when a struct also has a `DecidableEq` instance.

### 3.6 Aliasing Contract

Every compiled specification must declare `Lean-Aliasing` metadata (see [ADR 0012](decisions/0012-value-identity-equality-and-future-store-monad.md)):

- `no-aliasing` requires at least one non-empty, normative (non-ignored) element marked with the boolean `lean-aliasing-note` attribute.
- `explicit-in-place-algorithms` requires every `mut-self` algorithm to declare or inherit `lean-aliasing="both"` (only valid in this mode).
  Across all `Lean-Aliasing` modes, in-place mutation of a parameter fails closed unless explicitly declared via `lean-effect="mut-self"` or header prose (`in place` / `updating <var>`).
- `alias-via-store` is reserved and currently fails closed both at document level and on individual callables (`lean-aliasing="alias-via-store"`).
- *(Proof engineer)* `mut-self` algorithms with a value return type other than the receiver type compile to return `<RetType> × <SelfType>`, threading the updated receiver in `.2`.

---

### 3.7 Reading Generated and Hand-Written Lean Code

You do not need to be a Lean programmer to audit `Generated.lean`, `Challenge.lean`, or the small `Bikeshed2Lean/*.lean` runtime library.
This section translates the Lean idioms that appear most frequently into web-specification terms.

> [!TIP]
> **What spec editors can safely skip:**
> When auditing whether Lean code matches your specification's runtime behavior, you can skip machine-checked proof artifacts that Lean verifies automatically:
> `:= by ...` proof scripts (including `by b2l_*` tactics),
> `False.elim (...)` unreachable-branch proofs,
> `decreasing_by ...` termination proofs,
> `@[b2l_*]` attribute tags (see [Automated Proof Tags and Tactics](#automated-proof-tags-and-tactics-b2l_-b2l_)),
> `@[simp] theorem ...` helper equations,
> `*_progress` / `*_advances` / `*_preserves_*` lemmas,
> `have ...` local proof facts,
> and internal helper or termination `theorem`s inside `Bikeshed2Lean/`, `Generated.lean`, or `Spec.lean` (such as `*_ge`, `*_le`, or `*_length_lt` helper lemmas).
> The specification's own public theorem obligations live in `Challenge.lean`.
> Focus on `def`, `structure`, `inductive`, `Challenge.lean` `theorem` *statements* (before `:= by`), and runtime expressions.

#### Module & Visibility Boilerplate

| Lean syntax | Meaning for spec readers |
| --- | --- |
| `module` | Opts the file into Lean's module system so imports and public APIs are explicit. |
| `public import Foo` / `public meta import Foo` | Re-exports definitions from `Foo` to downstream specs (whereas plain `import` is private to proofs, and `public meta import` imports compile-time tactic code). |
| `open Foo` | Brings names from namespace `Foo` into scope without repeating `Foo.`. |
| `@[expose] public section ... end` | Makes the enclosed definitions transparent so callers and proofs can unfold and evaluate them; files with both a section and `namespace Foo` close with paired `end Foo` and `end`. |
| `public meta section ... end` | Marks compile-time tactic automation (for proof engineers only; safe for spec editors to skip). |
| `set_option warn.sorry false` / `:= by sorry` | Allows intentional `sorry` theorem stubs in `Challenge.lean` while keeping `warningAsError = true` (see [Section 3.3](#33-normative-theorem-blocks-challengelean-and-lake-comparator)). |
| `abbrev Name := ...` | A transparent type or function alias that Lean treats identically to its right-hand side. |
| `protected def Foo.bar` | Requires callers to write the qualified name `Foo.bar` even after `open Foo`, avoiding name clashes. |

#### Core Lean Constructs, Binders, and Capabilities

| Lean syntax | Web-spec equivalent | Example |
| --- | --- | --- |
| `def name (arg : Type) : RetType := ...` | An algorithm, predicate, constant, or grammar rule. | `def isDigitRune (char : Char) : Bool := ...` |
| `structure Name where ...` | A spec struct with named fields and optional initial defaults (`:= ...`). | `structure Gadget where tag : String := ""` |
| `inductive Name where \| ctor ...` | A closed enumeration (error names, states, set families) or a tagged union (`sum` type) where constructors carry payload fields. | `inductive Payload where \| raw (val : String) \| list (val : List String)` |
| `(arg : T)` and `(name : P := by ...)` | `(arg : T)` is an explicit parameter; a leading `_` (such as `_precondition`, `_stateValid`, `_env`, or `_unused`) marks a parameter whose value the body does not use. A defaulted proof parameter `(name : P := by ...)` (such as `:= by b2l_assert`) lets Lean fill in a routine proof automatically at call sites when omitted. | `(_precondition : Gadget.hasRaw g = false := by b2l_assert)` |
| `(param := value)` | Named argument: passes `value` by parameter name so optional or defaulted parameters can be skipped without relying on positional order. | `parseWidget (mode := some WidgetMode.strict)` |
| `@fn` | Passes the function `fn` itself with all of its implicit, typeclass, and defaulted parameters made explicit. | `applyAll @isSubset lists` |
| `{T : Type}` | An implicit type parameter that Lean infers automatically from arguments (including generic effect wrappers like `{m : Type → Type} [Monad m]`). | `def isSubset {Elem : Type} ...` |
| `[Class T]` and `outParam` | Requires a capability (typeclass) on one or more types, such as `ValueIdentity`, `BEq` (`==`), `Inhabited` (`default`), `SeqLike`, `CharLike`, or multi-parameter `[StringLike S C]`. An `outParam` inside a typeclass marks an associated type (like a sequence's element type) inferred automatically from the main type. | `[BEq Elem]`, `[StringLike S C]` |
| Implicit coercions (`Coe`) | When an expression's type has a `Coe` instance to the expected return or argument type, Lean wraps or unwraps it automatically—so a bare `Char`, `UInt8`, `List UInt8`, or refined wrapper like `TokenText` can appear directly where a tagged union (like `StepOut`) or plain `String` is expected. | `instance : Coe TokenText String := ⟨TokenText.val⟩` |
| `Bool` vs. `Prop` | `Bool` is a computable `true`/`false` value produced by algorithms and predicates; `Prop` is a mathematical statement to be proved (writing grammars, `Invariant`s, `Assert:` preconditions, and `theorem`s). | `isDigitRune char : Bool` vs. `ValidWord input : Prop` |
| `Nonempty T` | States in `Prop` (typically in `Challenge.lean`) that at least one value or witness of type `T` exists. | `Nonempty parseWidgetWith_Invariants` |
| `Option T`, `?` / `.getD` / `!`, and `Option.elim` | `Option T` is a nullable value (`none` = null/absent/failure, `some value` = present). Identifiers ending in `?` (`weight?`, `head?`, `items[index]?`) return an `Option` via bounds-checked lookup; `.getD fallback` unwraps with a default; `items[index]!` and `.getLast!` do direct lookup only where bounds are already established; `Option.elim opt True P` means "if `opt` is non-null, `P` holds for its payload". | `Option.elim base True Gadget.Invariant` |
| `Except Err Val` / `Except.error` | Algorithm-level error or throw return (corresponding to spec "throw an exception", distinct from `LoopOutcome` in [Loops](#loops-native-for-loops-loopoutcome-and-loopstep) below which models normal loop exits): `Except.ok value` succeeds and `Except.error err` throws `err`. | `Except String Gadget` |
| `List T` and `::` | An ordered sequence: `[]` is empty, `head :: tail` prepends one item (or pattern-matches the first item and rest), `a ++ b` concatenates, and `items.length` is its size. | `item :: rest` |
| `A × B × C`, `.1`/`.2`/`.2.1`, and `Prod.snd` | Multi-value tuple return types, right-nested in Lean so `.1` is the first component, `.2` (or `Prod.snd` as a function) is the rest, `.2.1` is the second component, and `.2.2` is the third. Value-returning mutating helpers (like `listRemove xs pred` returning `(removed?, updatedList)`) often project `.2` to take the updated collection. | `let (output, nextPos) := collectDigits input position`; `(listRemove items ...).2` |
| `Id.run do`, `let mut`, `:=`, and `return` | Uses step-by-step imperative syntax inside pure algorithms (`Id.run do`, which returns the result with no side effects) and `ParseM` parsers (`Bikeshed2Lean.runParseM (do ...)`). Mutable local variables use `let mut x := ...` and update via `x := ...` (or tuple reassignment `(_, x) := ...`), allowing flat one-armed `if` statements without duplicating subsequent steps and early `return value`. | `def countDigits (input : String) : Nat := Id.run do`; `(_, buf) := readN 3 buf` |
| `for item in items do`, `continue`, `break` | Native Lean 4 iteration over a list or map (`for (key, value) in map do`) inside `Id.run do` and `ParseM` `do`-blocks: `continue` skips to the next item, `break` exits the loop, and `return value` exits the enclosing algorithm. | `for item in items do if item == 0 then break` |
| `do`, `←`, and `pure` | Sequential imperative steps inside a parser (`ParseM`) or state-machine step (`StepM`): `let value ← action` runs `action` and binds its result, `pure value` returns `value` from a `do` branch or `if` join expression, and `pure ()` is a no-op (also used in empty `match` arms). | `let c ← Bikeshed2Lean.currentChar` |
| `let x := ...` shadowing | Re-binding a spec variable name in place (such as `let position := position + 1`) to model mutation purely without introducing numbered copies (seen in `StepM` code, `termination_by` variables inside `while` loops, and one-off values; reassigned variables in `Id.run do` and `ParseM` `do`-blocks use `let mut` + `x := ...` instead). | `let gadget := { gadget with tag := buffer }` |
| `if cond` vs. dependent `if name : cond` | Plain `if cond then ... else ...` branches on a boolean; dependent `if isValid : cond then ... else ...` also names the proof `isValid` that `cond` holds (or fails) so the branch can construct a refined value like `⟨input, isValid⟩`. | `if isValid : isTokenText input = true then ... ⟨input, isValid⟩` |
| `let ⟨env, joinProof⟩ : { nextEnv : ... // ... } ← if ...` | A control-flow join subtype inside a state-machine step: `{ nextEnv : WidgetEnv // P }` pairs the updated `env` returned by both branches of an `if` with a proof `joinProof` that property `P` still holds after the `if`, so later steps can rely on `P`. | `let ⟨env, joinProof⟩ : { nextEnv : WidgetEnv // ... } ← if ...` |
| `match expr with \| pat => ...` | Branching on an enum, tagged union, `Option`, or `LoopOutcome` (analogous to "Switch on ..."). Function definitions can also pattern-match directly with equation-style `\| pat => ...` arms. | `match result with \| none => ... \| some value => ...` |
| `⟨a, b⟩` and inline proofs | Anonymous constructor for a tuple, struct, or refinement value paired with an inline validity proof (`⟨expr, by b2l_refine⟩` or `⟨"", rfl⟩`, where `rfl` means "true by evaluation"). When reading generated code for behavior, the computed value is `expr` and you can skip the `, by ...` proof tactic. | `⟨"", rfl⟩`, `⟨String.ofList ..., by b2l_refine⟩` |
| `(expr : Type)` and `.val.val` | `(0x26 : UInt8)` is a type ascription pinning an expression's type; stacked `.val.val` unwraps nested wrapper structs (such as a non-empty wrapper around a refined string). | `(0x26 : UInt8)`, `token.val.val` |
| `Unit`, `()`, `default`, `({} : Struct)` | `Unit` is the "no return value" type whose sole value is `()`, `default` is a type's fallback value, and `({} : Struct)` creates a struct with all fields at their declared defaults. | `({} : Gadget)` |

#### Logic, Functional, and Bitwise Notation

- **Logical operators (in `Prop`, grammars, invariants, and theorems):**
  `∀` ("for all", including proof-carrying implications written `∀ h : P, Q` meaning "for every proof `h` of `P`, `Q` holds"),
  `∃` ("there exists"), `∃!` ("there exists a unique", from `Bikeshed2Lean.ExistsUnique`), `∈` ("is an element of"), `→` ("implies", or function arrow in types), `↔` ("if and only if"), `∧` ("and"), `∨` ("or"), `¬` ("not"), `≠` ("not equal").
- **Functional shorthand:**
  `fun x => expr` is an anonymous function (lambda); `(·.field)` is shorthand for `fun item => item.field`; `x |> f` applies `f x` left-to-right.
- **Bitwise operators (in byte/codec algorithms):**
  `&&&` (bitwise AND), `|||` (bitwise OR), `<<<` (left shift), `>>>` (right shift).
- **Naming conventions and common helpers you may see in specs:**
  `Loop` marks an internal recursive helper for a public function (such as `collectWhileLoop` or `natToDecListLoop`),
  a trailing `_` (as in `.continue_` or `end_`) avoids colliding with a Lean reserved keyword such as `continue` or `end` (distinct from a leading `_`, which marks an unused parameter),
  and single-letter variable names inside compiled algorithm bodies (such as `c`, `A`, `B`, `R`, `n`) intentionally mirror the upstream specification's `<var>` names.
  Common sequence and queue helpers include `rangeExclusive start end_` (the half-open integer range `[start, end)`),
  `StringLike.intercalate sep list` (joining `list` with separator `sep`),
  overloaded typeclass writers such as `pushVal output item` (pushing a single item, list of items, or end-of-stream `none` depending on the argument type),
  and handler-constructor pairs `(stepFn, fun queue state => ...)` where the second component is the termination rank measure proving queue processing finishes.

#### Loops: Native `for` Loops, `LoopOutcome`, and `LoopStep`

Standard `For each` loops in pure imperative algorithms and `ParseM` parsers compile directly to Lean 4's native `for item in items do` (or `for (key, value) in map do`) inside `do`-blocks,
using `let mut` updates together with native `continue`, `break`, and early `return`.

Where native `for` does not apply—state-machine `StepM` loops (`forEachStepM`),
`for` loops inside a `while` loop that mutate a `termination_by` variable (`forEachLoop` / `forEachLoopM`),
and terminating `While` loops (`let rec loop ... termination_by ... decreasing_by ...`, since Lean's `do`-`while` is `partial`, meaning unchecked for termination, and is rejected in verified specs)—`Bikeshed2Lean` models loop control flow with two small types (defined in `Bikeshed2Lean/Loop.lean`),
both parameterized as `(State Ret : Type)`:

- **`Bikeshed2Lean.LoopStep State Ret` (what one callback iteration returns):**
  - `.continue_ state` — continue to the next element with the updated loop variables `state` (the trailing `_` avoids Lean's reserved keyword `continue`).
  - `.stop state` — corresponds to spec **break**: exit the loop normally with `state` and continue with the steps after the loop.
  - `.ret value` — corresponds to an early **return `value`** from the enclosing algorithm.
- **`Bikeshed2Lean.LoopOutcome State Ret` (what the whole loop returns):**
  - `.earlyReturn value` — an iteration returned early from the enclosing algorithm, so the caller immediately propagates `value` (inside a nested loop, `.earlyReturn value => ... LoopOutcome.earlyReturn value` forwards the early return out to the enclosing loop).
  - `.completed state` — the loop finished normally (reached the end of the sequence or hit `.stop`), so the steps after the loop resume with `state`.

Even when a `forEachLoop`, `forEachLoopM`, or `While` (`let rec loop`) body never returns early,
Lean requires `match` to handle every constructor of `LoopOutcome`,
so the generated `match` still includes `| .earlyReturn value => return value` alongside `| .completed state => ...`.
Simple `While true` loops with no `break` and no trailing steps after the loop bypass `LoopOutcome` and return their algorithm's result type directly (for example, `let rec loop (i : Nat) : Bool := Id.run do ...`).

#### Termination: `termination_by`, `decreasing_by`, and `<StateType>.rank`

Lean rejects any recursive function unless it can verify that recursion always finishes:

- **`While` loops (`let rec loop`):**
  `termination_by <expr>` states the natural-number measure compiled from your [`Termination:` note](#31-termination-notes),
  and `decreasing_by b2l_decreases` runs the automated proof that `<expr>` is strictly smaller on every recursive call.
  Internal `let _prevMeasure` bindings and `if _measureDecreased : ...` fallback branches inside recursive loops are termination-proof scaffolding rather than reachable runtime fallbacks.
  Sequential or nested `While` loops use distinct names (`loop`, `loop2`, `innerLoop`, `innerLoop2`, `nestedLoop`) so each recursive loop has its own scope.
- **State machines (`<StateType>.rank`):**
  Every state machine compiles your `Termination:` note's state rankings into `<StateType>.rank : <StateType> → Nat`.
  Each state's `*_progress` theorem checks that every step either advances the input pointer (shrinking the remaining input)
  or reprocesses the current character only while moving to a state with a strictly smaller rank,
  guaranteeing that the lexicographic pair `(state rank, remaining input)` strictly decreases.
  Two states may share the same rank whenever every transition between them advances the input pointer.

#### Preconditions, Invariant Bundles, and `<name>With` Wrappers

- **`precondition` / `precondition1`, `precondition2`, ...:**
  Leading `Assert:` steps in an algorithm become proof parameters with automatic proof defaults (`:= by b2l_assert`),
  so callers and `Challenge.lean` theorems can omit routine proof arguments and supply an explicit proof only when needed.
- **State-machine helpers (`_stateAssert`, `_inv`, `_initPre`, `_dispatch`, `InvWitness`, `_Invariants`):**
  When a state machine has per-state `Assert:` steps or struct invariants, `bikeshed2lean` emits:
  - `<fn>_stateAssert`: the entry conditions required for each state (compiled from `<dd>` `Assert:` steps),
  - `<fn>_inv`: the step invariant maintained across transitions (combining read-only struct invariants with `<fn>_stateAssert`),
  - `<fn>_initPre`: the initial entry precondition established before the state-machine loop starts,
  - `<fn>_dispatch`: the single-step dispatcher mapping each `<StateType>` constructor to its `*_step_<state>` handler,
  - `<fn>_Invariants`: a type alias of the form `∀ ..., Bikeshed2Lean.InvWitness (<fn>_initPre ...) (<fn>_inv ...) ... (<fn>_dispatch ...)`,
    whose value (`invariants`) supplies an `InvWitness` (defined in `Bikeshed2Lean/StateMachine.lean`) proving that an inductive invariant implying `<fn>_inv` holds across every transition, passed into `Bikeshed2Lean.runStateMachineInv`.
- **`stateValid` and `*Valid` parameters (`baseValid`, `entryStateValid`, etc.):**
  Inside each generated `*_step_<state>` handler, `stateValid` carries the proof that `<fn>_inv` holds on entry to that state,
  allowing per-state `Assert:` checks and narrowed sum-type projections to typecheck without runtime fallbacks.
  On the driver, `<param>Valid` (such as `baseValid` or `gadgetValid`) carries the struct invariant for an optional or required struct input,
  and `entryStateValid` carries the entry `<fn>_stateAssert` proof when a state override is given.
- **`<name>With` wrappers and `StateMachineResult.toParseOutcome`:**
  When an algorithm or state machine takes a `<fn>_Invariants` bundle,
  `bikeshed2lean` emits `<name>With` accepting that bundle explicitly;
  `Bikeshed2Lean.StateMachineResult.toParseOutcome` projects a `StateMachineResult` and field extractor into `ParseOutcome Err α` for parser theorems.
  Once proof engineers construct the invariant witness in `<NS>/Proofs/`, `<NS>/Spec.lean` or `<NS>/Solution.lean` typically re-exports a plain `<name>` entry point with `invariants` already filled in.

#### State-Machine Steps (`StepM`) and `Bikeshed2Lean.finish`

Each per-state handler returns an action in `Bikeshed2Lean.StepM` (defined in `Bikeshed2Lean/StateMachine.lean`),
which threads the current state, environment record (`<EnvType>`), input characters, pointer, and error list:

- `Bikeshed2Lean.currentChar` — reads the code point at the current pointer (`none` at EOF).
- `Bikeshed2Lean.remaining` — reads the remaining code points strictly after the current pointer.
- `Bikeshed2Lean.setState` / `Bikeshed2Lean.setEnv` — updates the current state or environment struct fields.
- `Bikeshed2Lean.decreasePointer` / `Bikeshed2Lean.increasePointer` / `Bikeshed2Lean.startOver` — adjusts the input pointer (matching spec "decrease pointer by 1", etc.).
- `Bikeshed2Lean.forEachStepM` — runs a finite `for each` loop inside a single step; `.ret ()` and `.stop ()` behave identically here (both exit **only that inner loop**, not the enclosing state machine).
- `Bikeshed2Lean.MonadParse.recordError` — records a parse error and keeps running.
- `Bikeshed2Lean.MonadParse.fail` — aborts the state machine with failure (`succeeded := false`).
- **`Bikeshed2Lean.finish` — stops the state machine normally (`succeeded := true`)** corresponding to spec "return" inside a state;
  it is a normal early exit, **not** an error.

#### Automated Proof Tags and Tactics (`@[b2l_*]`, `b2l_*`)

To keep generated algorithms and `Challenge.lean` theorems readable, `Generated.lean` delegates routine proof obligations to built-in tactics defined in `Bikeshed2Lean/Tactics.lean` (and `Bikeshed2Lean/StateMachine.lean` for step-progress proofs):

- **`@[b2l_pred]`, `@[b2l_refine]`, and `@[b2l_inv]`:**
  scoped attribute tags marking compiled boolean predicates, refinement predicates, and invariant definitions so Lean's tactics know which definitions to unfold on demand (rather than registering them globally as automatic simplification rules).

| Tactic | What it proves |
| --- | --- |
| `b2l_assert` | `Assert:` preconditions, mid-algorithm assertions, and proven-non-null `Option` unwraps (`Option.get`). |
| `b2l_refine` | Refinement-struct validity (`⟨expr, by b2l_refine⟩`). |
| `b2l_impossible` | Unreachable sum-type match arms. |
| `b2l_decreases` | Loop termination obligations (`decreasing_by b2l_decreases`). |
| `b2l_bound` | Arithmetic loop bounds. |
| `b2l_preserves` | Preservation lemmas for `mut-self` operations. |
| `b2l_sm_init` | State-machine entry invariants inside `runStateMachineInv`. |
| `spec_advances` | State-machine step-progress theorems (`*_progress`). |

#### Identity (`isIdentical`) vs. Equality (`==`)

Spec **`is`** compiles to `Bikeshed2Lean.isIdentical` (`ValueIdentity`) and spec **`equals`** compiles to `==` (`BEq`); see [Section 3.5](#35-identity-is-equality-equals-and-type-equality).
Because `isIdentical` returns a `Bool`, `Assert:` preconditions and `Challenge.lean` theorems lift it into `Prop` as `Bikeshed2Lean.isIdentical x y = true`.

#### Going Deeper in Lean 4

For full background on Lean 4 syntax, types, and proof scripts, see
[The Lean Language Reference](https://lean-lang.org/doc/reference/latest/)
and the introductory book
[Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/).

---

## 4. Attribute and Metadata Reference Summary

Bikeshed accepts the author input attributes below (some reflected into published HTML as `data-lean-*` and others internal-only),
and computes three derived-only public HTML attributes automatically on opted-in `<dfn>`s, heading-hosted definitions (`<h2 dfn>`–`<h6 dfn>`), and anonymous opted-in `<div algorithm>`s.

### 4.1 Valid Author Input Attributes

#### Public Reflected Input Attributes

| Input Attribute | Published HTML (`<dfn>`) | Valid Elements | Inferred When Omitted? | Purpose |
| --- | --- | --- | --- | --- |
| `lean-name` | `data-lean-name` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<table>`, `<dl>`, `<ul>`, `<p>`, and `.theorem` elements | Yes on `<dfn>`/`<div algorithm>`/prose theorems; **explicit** on enum/`<dl>`-struct containers and with `lean-signature` | Explicit Lean local or qualified declaration name. |
| `lean-kind` | `data-lean-kind` | `<section>`, `<h2>`–`<h6>`, `<div>`, `<p>`, `<dfn>`, `<table>`, `<dl>`, `<ul>`, `<ol>` | Yes (except `grammar` and literal-free union `set`s; `lean-manual` infers from target casing/shape and `<dfn lean-invariant>` infers `invariant`) | Construct kind from [Section 2](#2-authoring-guide-for-all-lean-kinds). |
| `lean-params` | `data-lean-params` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>`; plus `<section>`, non-`<dfn>` `<h2>`–`<h6>`, non-algorithm `<div>` *(require an active `lean-kind`)* | Yes for concrete and prose-type-variable signatures (including `lean-manual` `<p>` defs); explicit for custom `{...}` polymorphism | Explicit Lean parameter binder list. |
| `lean-context-params` | `data-lean-context-params` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>`, `<section>`, `<h2>`–`<h6>` | Yes (propagated transitively + auto-discovered `Option <Struct>` grammar context) | Ambient oracle/context parameters. |
| `lean-ret` | `data-lean-ret` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>` | Yes from `They return` / `which return` prose (including `lean-manual` `<p>` defs); explicit for refined upgrades or polymorphic/dependent returns | Return payload type expression. |
| `lean-effect` | `data-lean-effect` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>`, `<section>`, `<h2>`–`<h6>` | Yes (except `mut-queue`, non-`pure` `lean-manual`, and in-place mutations without `, in place,` / `updating <var>`) | Calling convention: `pure`, `option`, `except`, `parse`, `state-machine`, `mut-pos`, `mut-self`, or `mut-queue`. |
| `lean-aliasing` | `data-lean-aliasing` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>`, `<section>`, `<h2>`–`<h6>` *(inherited onto callables only)* | Optional (required as `both` on `mut-self` algorithms under `Lean-Aliasing: explicit-in-place-algorithms`) | Callable aliasing contract: `no-aliasing`, `alias-via-store` *(fails closed)*, or `both`. |
| `lean-type` | `data-lean-type` | `<dfn>`, `<hN dfn>`, `<p>`, `<td>`, `<th>`, `<table>`, `<dl>`, `<div algorithm>`; plus `<section>`, non-`<dfn>` `<h2>`–`<h6>`, non-algorithm `<div>` *(require an active `lean-kind`)* | Defaults from context/prose | Explicit element, field, constant, or `List`-backed alias type. |
| `lean-value-type` | `data-lean-value-type` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>` | Yes (from `lean-refined-type` or `optionally with a <T>` constructor prose) | Lean value type when referenced in type position. |
| `lean-refined-type` | `data-lean-refined-type` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>` | No (opt-in feature) | Generates a proof-carrying refinement `structure <Ident>` alongside a predicate/set. |
| `lean-ctor` | `data-lean-ctor` | `<dfn>`, `<dt>` *(state-machine states)* | Yes (acronym/suffix-aware lowerCamelCase, 3-segment manual targets, stripping shared suffix on `sum` and `state` on state machines) | Explicit Lean constructor identifier. |
| `lean-elem-fn` | `data-lean-elem-fn` | `<dfn>`, `<hN dfn>`, `<p>`, `<div algorithm>` | No (opt-in feature) | Emits an auxiliary element-level helper on range-shift sequence transforms. |
| `lean-needs-equality` | `data-lean-needs-equality` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>`, `<section>`, `<h2>`–`<h6>` *(inherited onto callables/predicates/sets/grammars)* | No (explicit local `[BEq]` requirement) | Whitespace-separated prose type variable names requiring `[BEq <Var>]`. |
| `lean-needs-inhabited` | `data-lean-needs-inhabited` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>`, `<section>`, `<h2>`–`<h6>` *(inherited onto callables/predicates/sets/grammars)* | No (explicit local `[Inhabited]` requirement) | Whitespace-separated prose type variable names requiring `[Inhabited <Var>]`. |

#### Internal-Only Input Attributes (Stripped from Published HTML)

| Input Attribute | Valid Elements | Inferred When Omitted? | Purpose |
| --- | --- | --- | --- |
| `lean` | `<section>`, `<h2>`–`<h6>`, `<div>`, `<p>`, `<dfn>`, `<ol>`, `<ul>`, `<dl>`, `<table>`, and `.theorem` elements | Optional whenever any other non-ignore, non-`lean-aliasing-note` `lean-*` attribute is present | Boolean opt-in marker. |
| `lean-invariant` | `<dfn>`, `<hN dfn>` | No (Bikeshed definition-type attribute) | Declares a named invariant group (`data-dfn-type="lean-invariant"`, auto-ID `invariant-<slug>`, defaults `noexport` unless `export` is written, automatically opts in even outside opted-in sections with `data-lean-kind="invariant"`, and derives `PascalCase` unless overridden with `lean-name="..."`). |
| `lean-ignore` | Any element | No (explicit opt-out) | Excludes a heading subsection, container, paragraph, `<li>` step, `<dfn>`, `.invariant`, or `.theorem`. |
| `lean-aliasing-note` | Any normative element (typically `<p>`) | Required under `Lean-Aliasing: no-aliasing` | Empty boolean marker on normative prose documenting the spec's no-aliasing assumption; does not trigger Lean opt-in. |
| `lean-manual` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>` | No (explicit manual binding) | Binds verbatim to a hand-written Lean declaration without namespace prefix (reflected via `data-lean-name`). |
| `lean-deriving` | `<dfn>`, `<table>`, `<dl>` | Defaults to `Repr` (+ `Inhabited` on defaulted structs) on `struct`, and `DecidableEq, Repr` on `enum` / `sum` / `set-family` | Comma-separated Lean [`deriving`](https://lean-lang.org/doc/reference/latest/Type-Classes/Deriving-Instances/#deriving-instances) clause list. |
| `lean-spec-name-fn` | `<table>`, `<dl>`, `<ul>` | No (opt-in feature) | Emits `<Enum>.<fn> : <Enum> → String` returning original `<dfn>` strings. |
| `lean-state-type` | `<div algorithm>`, `<hN dfn algorithm>`, `<dl>`, `<ol>`, `<li>`, `<h2>`–`<h6>` | Yes for sibling `<dl>` / bare-field structs; defaults from algorithm name on state machines | Names a state machine's state enum (and derives its env struct, e.g., `WidgetState` → `WidgetEnv`) or an algorithm's local state struct. |
| `lean-signature` | `.theorem` elements directly | No (explicit escape hatch; requires `lean-name`) | Explicit Lean theorem binder and proposition signature (must be non-empty, balanced, and contain neither `:=` nor `sorry`). |

### 4.2 Derived-Only Public HTML Attributes

Bikeshed computes these automatically and rejects them with a fatal error if written by hand in `.bs` source:

| Derived HTML Attribute | Source | Meaning |
| --- | --- | --- |
| `data-lean-module` | `Lean-Namespace` metadata | `<Lean-Namespace>.Generated` on every generated definition (omitted on `lean-manual`). |
| `data-lean-member-of` | Struct `<dfn for="...">` / `<dl>` structs, `enum` containers, `sum` siblings, `set-family` members, state-machine `<dt><dfn>`s, and qualified `lean-manual` + `lean-ctor` | Local Lean name of the enclosing parent type (`struct`, `enum`, `sum`, `set-family`, or state enum). |
| `data-lean-field` | Paragraph-style `<dfn for="<struct>">` and `<dl>` struct `<dt><dfn>` entries | Derived Lean `lowerCamelCase` struct field identifier. |

### 4.3 Document Metadata Keys

| Metadata Key | Syntax & Cardinality | Purpose |
| --- | --- | --- |
| `Lean-Aliasing` | One of `no-aliasing`, `explicit-in-place-algorithms`, or `alias-via-store` | Required by `bikeshed2lean`; emits `<meta name="lean-aliasing" content="...">` in HTML and top-level `"aliasing"` in `*.lean-manifest.json` (see [Section 3.6](#36-aliasing-contract)). |
| `Lean-Namespace` | Single [Lean identifier](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/#keywords-and-identifiers) | Wraps generated Lean `module` in `@[expose] public section` and `namespace ... end ...`, qualifies `data-lean-name`, and derives `<Namespace>.Generated` and optional sibling `<Namespace>.Prelude` import. |
| `Lean-Root` | Relative path (`.` or `/`-separated segments with no leading/trailing `/`, no `\` or whitespace anywhere, and no empty/`.`/`..` segments; default `lean`) | Identifies the Lean package directory relative to the directory containing the `.bs` file, supplies default CLI output paths when `--output` is omitted, and emits `<meta name="lean-root" content="...">` in `<spec>.html` when `Lean-Namespace` is set. |
| `Lean-Import` | Repeatable `<Namespace> <git-url> [<rev> [<subDir>]]` (2–4 tokens; `<subDir>` defaults to `lean`, `.` for root) | Emits `public import <Namespace>` in `Generated.lean`, syncs `# BEGIN/END bikeshed2lean-deps` in `lakefile.toml`, requires a normative citation (`[[!SPEC]]` or normative link), and drives Lake manifest discovery. |

---

## Appendix A: Offline and Local Multi-Repo Lake Setup

To develop against local sibling checkouts without editing `lean/lakefile.toml` (and without fetching Git remotes):

1. Create the gitignored file [`lean/.lake/package-overrides.json`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#package-overrides)
   (you can also commit the JSON below as `lean/package-overrides.example.json` so contributors can run `cp lean/package-overrides.example.json lean/.lake/package-overrides.json` and adjust paths,
   or pass an explicit overrides file via [`lake --packages=<file>`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-option--packages)):

   ```json
   {
     "version": "1.3.0",
     "packagesDir": ".lake/packages",
     "packages": [
       {"type": "path", "name": "Bikeshed2Lean", "inherited": false, "dir": "../../bikeshed2lean/lean"},
       {"type": "path", "name": "UpstreamCore", "inherited": false, "dir": "../../upstream-core/lean"}
     ]
   }
   ```

   Each entry overrides the same-named `[[require]]` in `lean/lakefile.toml`;
   `"dir"` resolves relative to `lean/`, and `"inherited": false` marks it as a direct override.
   With a committed pinned `lean/lake-manifest.json`, Lake merges these local path overrides offline without modifying the manifest;
   temporarily move `lean/.lake/package-overrides.json` aside before running `lake --dir lean update` when refreshing committed Git pins.

2. **Local-only offline manifest bootstrap (when `lean/lake-manifest.json` does not exist yet and you have no network access):**
   If `lean/lake-manifest.json` is absent, `lake build` ignores `.lake/package-overrides.json` while creating a manifest from scratch and tries to fetch Git remotes.
   As a **local-only** bootstrap until you can run `lake --dir lean update` on a networked machine (do **not** commit this empty manifest to a repo whose networked CI runs `lake build` without overrides), write this minimal [`lean/lake-manifest.json`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#--tech-term-manifest) matching `name` in `lakefile.toml`:

   ```json
   {
     "version": "1.3.0",
     "packagesDir": ".lake/packages",
     "packages": [],
     "name": "widget",
     "lakeDir": ".lake",
     "fixedToolchain": false
   }
   ```

   Once dependencies are reachable, move `lean/.lake/package-overrides.json` aside, run `lake --dir lean update`, commit `lean/lake-manifest.json`, and restore your overrides.
