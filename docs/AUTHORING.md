# Spec Author's Guide to `bikeshed2lean`

This guide explains how to annotate a Bikeshed (`.bs`) specification so that `bikeshed2lean` compiles its normative prose into total Lean 4 definitions and a cross-spec JSON symbol manifest,
while Bikeshed emits clean, validated HTML5 `data-lean-*` attributes aligned with [`spec-dfn-contract`](https://github.com/speced/spec-dfn-contract).

For architecture decisions, manifest design, and Bikeshed patch rationale, see [docs/decisions/README.md](decisions/README.md).
For installation and CLI setup, see [README.md](../README.md).

---

## 1. Quick Start, Minimal Recipes, and Failure Modes

### 1.1 Metadata and Lake Project Setup

Add `Lean-Namespace`, optional `Lean-Root`, and any `Lean-Import` entries for normatively cited upstream compiled specs to `<pre class="metadata">`:

```html
<pre class="metadata">
Title: Widget Protocol Specification
Shortname: widget
Level: none
Status: LS
ED: https://example.test/widget/
Editor: Spec Author
Lean-Namespace: Widget
Lean-Root: lean
Lean-Import: UpstreamCore https://example.test/upstream-core main lean
</pre>
```

- Every `Lean-Import` spec must appear in Bikeshed's normative bibliography (either via a `[[!SPEC]]` citation or a normative link whose target matches the upstream manifest's shortname or base URL),
  or `bikeshed2lean` fails closed with `CompileError`.
- See [Section 4.3](#43-document-metadata-keys) for exact metadata syntax (including `Invariant Class` and `Theorem Class` customization).

In `lean/lakefile.toml`, enable package-level `warningAsError = true`, depend on `Bikeshed2Lean`, and keep the managed `# BEGIN/END bikeshed2lean-deps` block for `Lean-Import` synchronization:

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

- For multi-repo or offline local development without editing `lakefile.toml`,
  keep a `lean/lake-manifest.json` file alongside `lakefile.toml` and override dependencies in the gitignored `lean/.lake/package-overrides.json` (each `"dir"` resolves relative to `lean/` and sets `"inherited": false`).
- If a sibling `Prelude.lean` file sits next to `--output`, `bikeshed2lean` automatically emits `public import <Namespace>.Prelude`.

### 1.2 Opting In, Naming Defaults, and Writing for Human Readers

Specification content is **opted out by default**,
so you can formalize one section or definition at a time without touching surrounding prose.

- **Write clear prose for human readers first.**
  Never distort specification prose to satisfy a compiler pattern.
  When a definition, invariant, step, or theorem cannot be expressed naturally without awkward wording,
  keep the human-readable prose and use an escape hatch (`lean-ignore`, `lean-manual`, or `lean-signature` on `.theorem` blocks).
- **Opt in** with bare `lean` on a `<section>`, heading (`<h2>`–`<h6>`), container, `<p>`, `<dfn>`, or `<div algorithm>`.
  Bare `lean` is optional whenever the same element already carries any other `lean-*` attribute except `lean-ignore`.
  (If you later remove other `lean-*` attributes from an element in an unopted section because the compiler now infers them, keep bare `lean` so it stays opted in.)
- **Heading and container scopes:**
  A Lean attribute on a non-`<dfn>` heading (`<h2>`–`<h6>`) applies until the next heading of equal or higher level;
  a sub-heading with `lean-ignore` suspends opt-in for that subsection only (including `.invariant` and `.theorem` blocks inside it).
  Container-level `lean-params` and `lean-type` on a heading, `<section>`, or non-algorithm `<div>` **require an active `lean-kind`** on that element or an enclosing scope (otherwise Bikeshed reports a fatal error rather than silently ignoring them).
- **Rely on inference and default naming first:**
  All **20** author input attributes are optional unless noted, and explicit values always override inference.
  When `lean-name` is omitted, Bikeshed derives deterministic local names from the `<dfn>` text:
  - `set` → `isPascalCase` (preserving an existing leading `is`).
  - `type`, `struct`, `enum`, `sum`, `set-family`, `grammar` → `PascalCase`.
  - `const`, `predicate`, `algorithm`, `state-machine`, `unit`, `lookup-table`, `alias`, struct fields, and enum/sum/state constructors → `lowerCamelCase`.
- **Skipped automatically (no `lean-ignore` needed):**
  explanatory `<p>` paragraphs without `<dfn>` (unless consumed by a grammar rule or lookup table),
  `<dfn><var>...</var></dfn>` parameter-definition wrappers,
  unannotated `Theorem:` / `.theorem` blocks,
  `<pre>`, `<script>`, `<style>`,
  and non-normative elements (`.note`, `.example`, `.warning`, `.xxx`, `.non-normative`, `.informative`, `.domintro`),
  **except** `<p class="note">Termination: ...</p>` notes for loops and state machines.

### 1.3 Copy-Pasteable Minimal Recipes

#### Recipe A: Opt In a New Standalone Spec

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
</pre>

<section lean>
<h2>Tokens</h2>
<p>The <dfn export id="c-delim">default delimiter</dfn> is "<code>:</code>".</p>
</section>
```

```bash
# Generate Lean + JSON manifest (also runs built-in HTML-reflection parity check)
lake --dir lean env bikeshed2lean \
  --input widget.bs \
  --output lean/Widget/Generated.lean \
  --manifest-out lean/widget.lean-manifest.json

# Build Lean (enforcing warningAsError = true) and verify HTML builds cleanly
lake --dir lean build
bikeshed --no-update --die-on warning --dry-run --print plain spec widget.bs -
```

#### Recipe B: Opt In a Single Algorithm in an Unopted Section

```html
<div algorithm lean>
<p>To <dfn export id="op-echo">echo tag</dfn> given a [=string=] <var>input</var>:</p>
<ol>
  <li>Return <var>input</var>.</li>
</ol>
</div>
```

#### Recipe C: Add a Type Invariant in Plain Markdown

Plain `Invariant:` works anywhere in the spec (even outside an opted-in section) whenever its subject is an opted-in local `struct` or `sum`:

```markdown
Invariant: A [=gadget=]'s [=gadget/tag=] is not the empty string.
```

#### Recipe D: Opt In a Theorem and Verify Proofs with `lake comparator`

```html
<p class="theorem" lean>Every [=digit string=] is a [=token string=].</p>
```

```bash
# Generate Generated.lean, manifest, Challenge.lean, and comparator.json
lake --dir lean env bikeshed2lean \
  --input widget.bs \
  --output lean/Widget/Generated.lean \
  --manifest-out lean/widget.lean-manifest.json \
  --challenge-out lean/Widget/Challenge.lean \
  --comparator-out lean/comparator.json

# Verify no drift in CI, build Lean, and judge Solution.lean against Challenge.lean
lake --dir lean env bikeshed2lean \
  --input widget.bs \
  --output lean/Widget/Generated.lean \
  --manifest-out lean/widget.lean-manifest.json \
  --challenge-out lean/Widget/Challenge.lean \
  --comparator-out lean/comparator.json \
  --check
lake --dir lean build
(cd lean && lake comparator)
```

### 1.4 Compilation, Built-In Checks, and Failure-Mode Triage

Run `bikeshed2lean` through `lake --dir lean env` whenever the spec has a `lean/` Lake project:
it automatically discovers upstream `*.lean-manifest.json` files from Lake packages (via `LEAN_SRC_PATH` or `lake-manifest.json` + `.lake/package-overrides.json`),
synchronizes `# BEGIN/END bikeshed2lean-deps` in `lakefile.toml`,
and runs a **built-in HTML-reflection parity check** on Bikeshed's serialized HTML (verifying zero leaked internal `lean*`/`bs-lean*` attributes, zero `data-lean-*` on `.theorem` blocks, and exact 1-to-1 parity between HTML `data-lean-*` attributes and `manifest["symbols"]`).
Reserve repeatable `--import-manifest <path>` flags for external or hand-authored non-Lean manifests (such as external algorithm or IDL oracle manifests).

When a build fails, the failing tool tells you which layer and escape hatch applies:

| Stage | Command | Typical Failures | Spec Editor / Proof Engineer Fix |
| --- | --- | --- | --- |
| **1. HTML build** | `bikeshed --die-on warning --dry-run spec ...` | Unknown `lean-*` typo, invalid `lean-kind`/`lean-effect`, `Lean-Root`/`Lean-Import` syntax error, scoped `lean-params`/`lean-type` without `lean-kind`, invalid `lean-signature` (`:=`, `sorry`, unbalanced delimiters, outside `.theorem`), broken autolink. | Fix attribute spelling/placement or metadata; HTML build never runs Lean. |
| **2. Compiler & HTML parity** | `lake --dir lean env bikeshed2lean ... [--check]` | Unrecognized prose/step/invariant/theorem, unresolved link, missing `Termination:` note, missing normative citation for `Lean-Import`, HTML-reflection leak/mismatch, or `--check` drift. | Prefer fixing links/notes or using `lean-ignore` (skip prose-only item), `lean-manual` (hand-written def in `Prelude.lean`), or `lean-name` + `lean-signature` (for `.theorem` items); re-run generation on `--check` drift. |
| **3. Lean typecheck** | `lake --dir lean build` | Type mismatch, unprovable `Assert:` / termination step, or any Lean warning (rejected by `warningAsError = true`). | Add missing `lean-type` / `lean-ret` / `lean-params` hint, adjust `Prelude.lean` / `Spec.lean`, or fix the warning. |
| **4. Proof audit** | `(cd lean && lake comparator)` | Statement mismatch between `Challenge.lean` and `Solution.lean` (remember `lake comparator` checks types syntactically and does **not** unfold `abbrev`s!), forbidden axiom, or `sorry` in `Solution.lean`. | Align `Solution.lean` theorem types syntactically with `Challenge.lean` and finish proofs without `sorry`/extra axioms. |

---

## 2. Authoring Guide for All 14 `lean-kind`s

Every opted-in definition belongs to one of 14 `lean-kind` values.
Except where noted (`type` with `lean-manual`, `grammar`, and pure-union `set`s without literals),
you can omit `lean-kind` and let Bikeshed and `bikeshed2lean` infer it from standard Bikeshed markup and prose.
The tables below list only kind-specific attributes (see [Section 1.2](#12-opting-in-naming-defaults-and-writing-for-human-readers) for default `lean-name` derivation and [Section 4](#4-attribute-and-metadata-reference-summary) for the full reference).

---

### 2.1 `type`

Declares a primitive, external, or hand-written Lean type (almost always paired with `lean-manual`).

**How to structure prose/DOM:**
Write a normal `<dfn>` sentence and supply both `lean-kind="type"` and `lean-manual="<LeanType>"` (Bikeshed never guesses `lean-kind` for `lean-manual` bindings).

- For list-backed container type aliases (such as a stream buffer backed by `List`),
  add `lean-type="List"` so `bikeshed2lean` enables `String ↔ List Char` conversions and list operations on values of that type.
- For a manual wrapper over a generated refinement type,
  write `is a [non-empty] [=refined-type=]` in the `<dfn>` sentence;
  `bikeshed2lean` automatically records `"refined_base"` in the manifest.
- For manual sum/inductive constructors,
  write `lean-kind="const"`, `lean-manual="<Ns>.<Type>.<ctor>"`, and `lean-ctor="<ctor>"`;
  Bikeshed derives `data-lean-member-of="<Type>"`,
  and if the prose says `optionally with a(n) [=payload-type=]`,
  `bikeshed2lean` infers `value_type` as `Option <PayloadType>`.

**Example `.bs`:**

```html
<p>A <dfn export id="t-cp" lean-kind="type" lean-manual="Char">rune</dfn> is a scalar character.</p>
<p>A <dfn export id="t-list" lean-kind="type" lean-manual="List">list</dfn> holds ordered elements.</p>
<p>A <dfn export id="t-nonempty-tok" lean-kind="type" lean-manual="Widget.NonEmptyToken">non-empty token</dfn> is a non-empty [=token text=].</p>

<p>A <dfn export id="t-step-res" lean-kind="type" lean-manual="Widget.StepOut">step result</dfn> is one of:</p>
<p>An <dfn export id="t-step-err" lean-kind="const" lean-manual="Widget.StepOut.err" lean-ctor="err">error</dfn> optionally with a [=rune=].</p>
```

**Effect on Lean / manifest:**
No Lean declaration is emitted in `Generated.lean` (the types live in Lean core or `Widget/Prelude.lean`).
In `widget.lean-manifest.json`, `#t-cp` binds to `Char`, `#t-nonempty-tok` records `"refined_base": "Widget.TokenText"`,
and `#t-step-err` records `"member_of": "StepOut"`, `"ctor": "err"`, and `"value_type": "Option Char"`.

**Relevant attributes:**

| Attribute | Effect on `type` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-kind="type"` | Marks the symbol as a type declaration. | **Explicit** whenever paired with `lean-manual`. |
| `lean-manual` | Binds verbatim to a Lean stdlib or `<Namespace>.Prelude` type. | **Explicit** for manual types. |
| `lean-type="List"` | Marks a manual type alias as list-backed for sequence operations. | **Explicit** when wrapping `List`. |
| `lean-value-type` | Overrides the type expression used when referenced in type position (e.g. `Option Char` on a constructor). | Inferred from `optionally with a(n) [=T=]` on `lean-ctor` constructors; optional override otherwise. |
| `lean-ctor` | Declares constructor name on a manual sum variant (derives `data-lean-member-of` from `Ns.Parent.ctor`). | **Explicit** on manual constructors. |

---

### 2.2 `const`

Compiles a named literal constant (`String`, `Char`, `UInt8`, `Nat`, `Int`, or `Bool`),
or binds a manual constant / object slot (such as `this`, current character `c`, or an internal slot `r0`).

**How to structure prose/DOM:**
Write `The <dfn>name</dfn> is "<code>literal</code>".` (or a single `U+XXXX`, `0xHH`, integer, or boolean literal with no `<var>` or `<a>` references).
Bikeshed automatically infers `lean-kind="const"` and derives `lowerCamelCase` for `data-lean-name`.

**Example `.bs`:**

```html
<p>The <dfn export id="c-delim">default delimiter</dfn> is "<code>:</code>".</p>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs`:L25 (`#c-delim`). -/
def defaultDelimiter : String :=
  ":"
```

**Manual slot / constant form:**

```html
<p>The <dfn export id="c-cur" lean-kind="const" lean-manual="c">c</dfn> is the current code point.</p>
<p>A <dfn export id="slot-this" lean-kind="const" lean-manual="this">this</dfn> object has:</p>
<ul>
  <li><dfn export id="slot-gadget" lean-kind="const" lean-manual="g0">gadget</dfn>: a [=gadget=].</li>
</ul>
```

For manual slots formatted as `<dfn lean-kind="const" lean-manual="g0">gadget</dfn>: a [=gadget=].`,
`bikeshed2lean` infers the slot's type (`Gadget`) automatically for Web IDL setter parameter inference.

**Relevant attributes:**

| Attribute | Effect on `const` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-kind="const"` | Marks a constant or manual slot. | Inferred for `The <dfn>X</dfn> is "<code>...</code>"` / scalar literals; **explicit** on `lean-manual` constants or container headings. |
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
- Bikeshed derives `is<PascalCase>` as the default name for `set` definitions (preserving an existing leading `is`).

**Example `.bs`:**

```html
<p>A <dfn export id="s-digit">digit rune</dfn> is a [=rune=] in the range U+0030 (0) to U+0039 (9), inclusive.</p>
<p>A <dfn export id="s-letter">lower rune</dfn> is a [=rune=] in the range U+0061 (a) to U+007A (z), inclusive.</p>
<p>An <dfn export id="s-alnum" lean-kind="set">alnum rune</dfn> is a [=digit rune=] or a [=lower rune=].</p>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs`:L29 (`#s-digit`). -/
def isDigitRune (c : Char) : Bool :=
  (0x0030 ≤ c.toNat && c.toNat ≤ 0x0039)

/-- Compiled from `widget.bs`:L30 (`#s-letter`). -/
def isLowerRune (c : Char) : Bool :=
  (0x0061 ≤ c.toNat && c.toNat ≤ 0x007A)

/-- Compiled from `widget.bs`:L31 (`#s-alnum`). -/
def isAlnumRune (c : Char) : Bool :=
  isDigitRune c || isLowerRune c
```

*Optional polymorphic sets (for foundational library specs):*
to make a section of sets generic over both `Char` and refined character types,
put `lean-kind="set" lean-params="{C : Type} [CharLike C] (c : C)"` on the enclosing heading (`<h3>`) or `<dfn>`.

**Relevant attributes:**

| Attribute | Effect on `set` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-kind="set"` | Compiles as a character/byte membership predicate and derives `is<PascalCase>` naming. | Inferred when `U+XXXX`/`0xHH` appears or inside a `set-family`; **explicit** for pure unions of sets or heading scopes. |
| `lean-type` | Sets concrete element type (`Char`, `UInt8`, or shorthand `CharLike`). | Defaults to `Char` (or `UInt8` for `0xHH` byte sets); optional override (inheritable from a container with `lean-kind="set"`). |
| `lean-params` | Explicit binder list for optional polymorphic `[CharLike C]` sets. | Inferred for concrete `Char`/`UInt8` sets; **explicit** for polymorphic binders (inheritable from a container with `lean-kind="set"`). |
| `lean-value-type` | Lean value type when this set is referenced in type position (e.g. a refined subset represented as `Char`). | Optional (inferred from `lean-refined-type` if present). |
| `lean-refined-type` | Also generates a proof-carrying refinement `structure` for values satisfying the set. | **Explicit** when a refinement struct is desired. |
| `lean-ctor` | Constructor name when this `set` is a member of a `set-family`. | Optional (defaults to lowerCamelCase of `<dfn>` text). |
| `lean-deriving` | Overrides `deriving` clauses on the enclosing `set-family` enum if set on a member. | Optional override. |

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
/-- Compiled from `widget.bs`:L35 (`#s-mask-base`). -/
def inBaseMask (c : Char) : Bool :=
  c == ' ' || c == '%'

/-- Compiled from `widget.bs`:L36 (`#s-mask-ext`). -/
def inExtendedMask (c : Char) : Bool :=
  inBaseMask c || c == ':'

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
| `lean-kind="set-family"` | Marks the family umbrella `<dfn>`. | Inferred from `is a set of code points/bytes` or `is one of:`; optional override. |
| `lean-type` | Element type passed to `.contains` (`Char` or `UInt8`). | Defaults to `Char`; optional override. |
| `lean-deriving` | `deriving` clauses on the generated `inductive` (default `DecidableEq, Repr`). | Optional override. |
| `lean-ctor` *(on member `set`s)* | Names each enum constructor cleanly (e.g. `base`, `extended`). | Optional override (defaults to lowerCamelCase of member `<dfn>` text). |

---

### 2.5 `predicate`

Compiles a `Bool`-returning predicate over strings, lists, structs, or other values from a declarative sentence, a `<ul>` conjunction/disjunction (`if all/any of the following are true:`), or an `<ol>`.

**How to structure prose/DOM:**
- Declarative `<dfn>` paragraphs that are not `struct`, `sum`, `set-family`, `unit`, `lookup-table`, `alias`, `algorithm`, `const`, or `set` default to `lean-kind="predicate"` with inferred return type `Bool`.
- Parameter types are inferred from `<type-ref> <var>`, pre-`<dfn>` subjects (`A [=gadget=] <dfn>is reserved</dfn> if ...`), post-`<dfn>` subjects (`A <dfn>token text</dfn> is a [=string=] whose ...`), or typed constants in disjunctive predicates (`is [=A=] or [=B=]`).
- Adding `lean-refined-type="<StructName>"` emits a proof-carrying refinement `structure` alongside the predicate and automatically defaults `data-lean-value-type` to `<Namespace>.<StructName>` so downstream parameters and struct fields referencing this `<dfn>` use the refined type.

**Example `.bs`:**

```html
<p>A <dfn export id="p-token" lean-name="isTokenText" lean-refined-type="TokenText">token text</dfn> is a [=string=] whose code points are all [=digit rune=]s.</p>

<p>A [=string=] <var>s</var> <dfn export id="p-valid-code" lean-name="isValidCode" lean-list-helper="isValidCodeList">is a valid code</dfn> if all of the following are true:</p>
<ul>
  <li>Its length is 2.</li>
  <li><var>s</var> starts with "<code>w</code>".</li>
</ul>
```

**Generated Lean 4 (key declarations):**

```lean
/-- Compiled from `widget.bs`:L40 (`#p-token`). -/
def isTokenText (s : String) : Bool :=
  s.toList.all (fun c => isDigitRune c)

/-- Refinement type compiled from `widget.bs`:L40 (`#p-token`). -/
structure TokenText where
  val : String
  valid : isTokenText val = true := by decide
-- Plus generated `TokenText.ext`, `DecidableEq`, `Repr`, `Coe TokenText String`, `of?`, and `toList`.

/-- Compiled from `widget.bs`:L41 (`#p-valid-code`). -/
def isValidCode (s : String) : Bool :=
  (((s.toList.length) == 2)) && ((s.startsWith "w"))

def isValidCodeList (cs : List Char) : Bool :=
  isValidCode (String.ofList cs)
```

*Optional polymorphic predicates:*
for reusable foundation specs whose string predicates should work over both `String` and refined string types,
add `lean-params="{S C : Type} [StringLike S C] [CharLike C] (s : S)"` on the `<dfn>`.

**Relevant attributes:**

| Attribute | Effect on `predicate` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-kind="predicate"` | Marks a `Bool` predicate. | Inferred by default for declarative predicates; optional override. |
| `lean-params` | Explicit parameter binders (only needed for optional polymorphic `{S C : Type} [StringLike S C] [CharLike C]` binders or type overrides). | Inferred for concrete subjects and `<type-ref> <var>`. |
| `lean-refined-type` | Emits proof-carrying `structure <Ident>` + standard coercion/extensionality helpers. | **Explicit** when generating a refinement type. |
| `lean-value-type` | Lean type used when the predicate `<dfn>` is referenced as a type noun. | Defaults to `<Namespace>.<RefinedType>` when `lean-refined-type` is set; optional override (e.g. `String`). |
| `lean-list-helper` | Also emits `def <name> (cs : List Char) : Bool` on `<ul>`-based `String` predicates. | **Explicit** when a `List Char` wrapper is desired. |
| `lean-context-params` | Ambient context parameters threaded to callers. | Propagated transitively from callees; optional override. |

---

### 2.6 `enum`

Compiles a finite enumeration (`inductive`) from a `<table>`, `<dl>`, or `<ul>` containing constructor `<dfn>`s (as well as state-machine `<dt><dfn>` states, covered in [Section 2.13](#213-state-machine)).

**How to structure prose/DOM:**
Place `lean-name="<EnumName>"` on a `<table>`, `<dl>`, or `<ul>` whose entries contain `<dfn>` constructors.
Bikeshed infers `lean-kind="enum"` automatically (as long as a `<table>` does not have `<th><a>` lookup-table header links and a `<dl>` does not have `initially` struct-field prose),
propagates `data-lean-member-of="<EnumName>"` to every inner `<dfn>`,
and derives `lowerCamelCase` `data-lean-ctor` names (e.g. `empty-widget` → `emptyWidget`).

**Example `.bs`:**

```html
<table lean-name="ParseErr" lean-spec-name-fn="specName">
  <tr><td><dfn export id="e-empty">empty-widget</dfn></td></tr>
  <tr><td><dfn export id="e-bad-rune">bad-rune</dfn></td></tr>
</table>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs`:L57. -/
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
| `lean-kind="enum"` | Marks container as an enumeration. | Inferred on `<table>`/`<dl>`/`<ul>` with `lean-name` + `<dfn>`s; optional override. |
| `lean-ctor` *(on member `<dfn>`)* | Overrides derived `lowerCamelCase` constructor name. | Optional override. |
| `lean-spec-name-fn` *(on container)* | Emits `<Enum>.<fn> : <Enum> → String` returning each constructor's original `<dfn>` text. | **Explicit** when needed. |
| `lean-deriving` *(on container)* | Overrides `deriving` clauses (default `DecidableEq, Repr`). | Optional override. |

---

### 2.7 `sum`

Compiles a prose tagged-union definition into a Lean `inductive`, `Inhabited` instance, per-variant `is<Ctor>` discriminators, and `@[simp]` constructor/complement lemmas that power flow-sensitive `match` narrowing.

**How to structure prose/DOM:**
Write `A <dfn>parent name</dfn> is either a(n) <dfn for="parent name">variant name</dfn> (<payload type>) or a list of [zero or more] <elem type>s.` in a single `<p>`.
Bikeshed detects `is either` together with a sibling `<dfn for="parent name">` and automatically infers `lean-kind="sum"` on both the parent and variant,
deriving `data-lean-member-of` and `data-lean-ctor` (stripping trailing words shared with the parent name, so `raw payload` for `widget payload` becomes `.raw`).

**Example `.bs`:**

```html
<p>A <dfn export id="sum-payload" lean-name="Payload">widget payload</dfn> is either an
<dfn export for="widget payload" id="sum-payload-raw">raw payload</dfn> (a [=string=]) or a list of zero or more [=string=]s.</p>
```

**Generated Lean 4 (key declarations):**

```lean
/-- Compiled from `widget.bs`:L71 (`#sum-payload`). -/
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
-- Plus generated `@[simp]` constructor/complement lemmas for proof automation.
```

**Relevant attributes:**

| Attribute | Effect on `sum` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-kind="sum"` | Compiles as a prose tagged union. | Inferred from `is either` + sibling `<dfn for="...">`; optional override (keep bare `lean` if in an unopted section). |
| `lean-ctor` *(on variant `<dfn>`)* | Overrides derived constructor name. | Optional override. |
| `lean-deriving` | Overrides `deriving` clauses (default `DecidableEq, Repr`). | Optional override. |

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
with its <dfn export id="lt-weight">default weight</dfn> (null or a number) in the second column:</p>
<table>
  <tr><th>[=reserved tag=]</th><th>[=default weight=]</th></tr>
  <tr><td>"alpha"</td><td>10</td></tr>
  <tr><td>"beta"</td><td>null</td></tr>
</table>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs`:L63 (`#lt-weight`). -/
def defaultWeight (key : String) : Option Nat :=
  match key with
  | "alpha" => some 10
  | "beta" => none
  | _ => none

/-- Compiled from `widget.bs`:L63 (`#lt-tag`). -/
def reservedTag (key : String) : Bool :=
  key == "alpha" || key == "beta"
```

**Relevant attributes:**

| Attribute | Effect on `lookup-table` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-kind="lookup-table"` | Compiles table rows into lookup/membership functions. | Inferred on `<table>` with `<th><a>` links and on the linked `<dfn>`s; optional override. |
| `lean-params` / `lean-ret` *(on `<dfn>`)* | Overrides inferred key parameter or return type. | Optional override. |

---

### 2.9 `struct`

Compiles a specification record into a Lean `structure` with typed fields, inferred initial defaults, and optional `<Struct>.Invariant`.

**How to structure prose/DOM (two supported styles):**

1. **Paragraph-style fields:**
   Write `A <dfn>gadget</dfn> is a struct.` (Bikeshed infers `lean-kind="struct"`).
   Then declare each field in possessive or `has a(n) [associated]` prose using `<dfn for="gadget">field</dfn>` with `It is initially ...` or `, initially ...` for its default.
   Bikeshed automatically opts in each field `<dfn>` with derived `data-lean-field` and `data-lean-member-of` (while ensuring predicates like `has a <dfn for="gadget">raw payload</dfn> if ...` are not misclassified as fields).
2. **`<dl>`-style state structs:**
   Write `<dl lean-name="CounterState">` containing `<dt><dfn>field</dfn></dt>` and `<dd>... initially ...</dd>` (multiple `<dt>`s may share one `<dd>`).
   Bikeshed infers `lean-kind="struct"` on the `<dl>` from `initially` in `<dd>` and derives `data-lean-field` and `data-lean-member-of` on each `<dt><dfn>`.

**Example `.bs` (paragraph style):**

```html
<p>A <dfn export id="st-gadget" lean-name="Gadget" lean-deriving="DecidableEq, Repr, Inhabited">gadget</dfn> is a struct.</p>
<p>A [=gadget=]'s <dfn export for="gadget" id="f-gadget-tag">tag</dfn> is a [=string=]. It is initially the empty string.</p>
<p>A [=gadget=]'s <dfn export for="gadget" id="f-gadget-payload">payload</dfn> is a [=widget payload=]. It is initially « ».</p>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs`:L73. -/
structure Gadget where
  tag : String := ""
  payload : Payload := .list []
  deriving DecidableEq, Repr, Inhabited
```

**Example `.bs` (`<dl>` style):**

```html
<dl lean-name="CounterState">
  <dt><dfn id="cs-total">total</dfn></dt>
  <dd>A number, initially 0.</dd>
</dl>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs`:L162. -/
structure CounterState where
  total : Nat := 0
  deriving DecidableEq, Repr, Inhabited
```

**Relevant attributes:**

| Attribute | Effect on `struct` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-kind="struct"` | Marks the struct `<dfn>` or `<dl>` container. | Inferred from `<dfn>X</dfn> is a struct` or `<dl lean-name="...">` with `initially` in `<dd>`; optional override. |
| `lean-name` | Names the `structure` (defaults to `PascalCase` on `<dfn>`; **explicit** on `<dl>`). | Optional on `<dfn>`; **explicit** on `<dl>`. |
| `lean-deriving` | Overrides `deriving` clauses (default `DecidableEq, Repr`, plus `Inhabited` when all fields have defaults). | Optional override. |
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
/-- Compiled from `widget.bs`:L85 (`#u-esc`). -/
def escapedRuneList (cs : List Char) : Bool :=
  Bikeshed2Lean.hasPairMatching '%' isDigitRune cs

def escapedRune (s : String) : Bool :=
  escapedRuneList s.toList

/-- Compiled from `widget.bs`:L86 (`#u-tok`). -/
def tokenUnit (excluded : Char → Bool) (cs : List Char) : Bool :=
  Bikeshed2Lean.matchesEscapedUnits isLowerRune '%' isDigitRune excluded cs
```

**Relevant attributes:**

| Attribute | Effect on `unit` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-kind="unit"` | Compiles to generic `Bikeshed2Lean` escaped-unit matchers. | Inferred for Form 1 and Form 2 prose; optional override. |

---

### 2.11 `grammar`

Compiles declarative writing-grammar rules into topologically ordered Lean 4 `Prop` definitions (`... (s : String) : Prop`),
with automatic `lean-context-params` propagation, optional `Option <Struct>` context discovery, and auto-detected piece-count measures.

**How to structure prose/DOM:**
Because grammar rules look syntactically similar to declarative predicates,
`lean-kind="grammar"` is **never guessed** — place `lean-kind="grammar"` on the grammar section heading (e.g. `<h3 lean-kind="grammar">`) or on individual grammar `<dfn>`s.
(If an ordinary algorithm or predicate lives inside a `lean-kind="grammar"` heading scope, override it with `lean-kind="algorithm"` or `lean-kind="predicate"`.)

Supported grammar prose includes:
- sequences (`followed by`, `optionally followed by`),
- repetitions (`zero or more`, `one or more`, `between M and N`, `separated from each other by U+XXXX`),
- `<ul>` alternatives (`must be one of the following:`),
- `<dl class="switch">` conditional branches,
- negative lookaheads (`that does not start with ...`),
- decimal ranges (`a decimal integer between 0 and 255, inclusive`),
- predicate filters (`must be an [=oracle-accepted tag=]`),
- optional context preconditions (`requires a non-null [=base gadget=]`, `when a non-null [=base gadget=] is given`, `switching on [=base gadget=]`, `if [=base gadget=] has ...`) — which automatically synthesize `(base : Option Gadget)` and propagate it to dependent rules without writing `lean-context-params`!
- piece-count measure paragraphs (`The <dfn>piece count</dfn> of a [=valid chunks=] is the number of [=valid chunk=]s it contains[, plus 2].`), which automatically synthesize `(measure : Nat)` on subject rules.

**Example `.bs`:**

```html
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
`(oracle : TagOracle)` propagates automatically from `oracleAcceptedTag` (which calls `accept tag`),
and `(base : Option Gadget)` is discovered automatically from `requires a non-null [=base gadget=]` and propagated to `ValidWidgetString`!

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs`:L99 (`#g-word`). -/
def ValidWord (s : String) : Prop :=
  tokenUnit (fun _ => false) s.toList = true ∧ s ≠ ""

/-- Compiled from `widget.bs`:L100 (`#g-tag`). -/
def ValidTag (oracle : TagOracle) (s : String) : Prop :=
  oracleAcceptedTag oracle s = true

/-- Compiled from `widget.bs`:L101 (`#g-rel`). -/
def RelativeWidgetString (oracle : TagOracle) (base : Option Gadget) (s : String) : Prop :=
  base.isSome = true ∧ (∃ (s1 : String) (s2 : String), (ValidTag oracle s1) ∧ (ValidWord s2) ∧ s = s1 ++ "/" ++ s2)

/-- Compiled from `widget.bs`:L102 (`#g-widget`). -/
def ValidWidgetString (oracle : TagOracle) (base : Option Gadget) (s : String) : Prop :=
  (ValidTag oracle s) ∨ (RelativeWidgetString oracle base s)
```

If a grammar production cannot be stated cleanly in these prose forms without hurting human readability,
keep the readable prose and bind it via `lean-manual` (or skip it with `lean-ignore`) rather than distorting the specification text.

**Relevant attributes:**

| Attribute | Effect on `grammar` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-kind="grammar"` | Compiles rules into `Prop` definitions. | **Explicit** (on heading/section or `<dfn>`). |
| `lean-context-params` | Explicit ambient parameters (such as `(mode : String)` for a `<dl class="switch">` on a plain `<var>`). | Propagated transitively from callees and auto-discovered for `Option <Struct>` refs; optional override. |

---

### 2.12 `algorithm`

Compiles imperative `<div algorithm>` blocks, heading-hosted `<hN dfn algorithm>` definitions, single-sentence imperative or declarative `<p>` algorithms, and anonymous `<div algorithm="... setter">` blocks into total Lean 4 `def`s.

**How to structure prose/DOM:**
- **`lean-kind="algorithm"`** is inferred automatically on `<div algorithm>` (without a state-machine `<dl>`), `<hN dfn algorithm>`, `<ol>`-backed `<p>`s, `To <dfn>...</dfn>` paragraphs, and value-returning declarative `<p>`s (`is the result of ...`, `<obj>'s <dfn>...</dfn> is the ...`).
- **`lean-params`** is inferred from `<type-ref> <var>`, `<Container> of <Elem> <var>`, plain-text type phrases, `<var>` nested inside `<dfn>`, `<var>` names matching registered concrete types, `(default ...)` optional parameters, and Web IDL setter slots (`[=this=]'s [=gadget=]` + `the given value`).
  Supply explicit `lean-params` when you need polymorphic `{α : Type}` / `[StringLike S C]` binders, custom parameter types overriding the prose noun, or `<var ignore>` / handler-state conventions.
- **`lean-effect`** is inferred via a call-graph fixpoint across all 8 effects:
  1. `except`: throws an exception (`throw a [=RangeError=]`), inferring the error type from the thrown `<type-ref>`.
  2. `parse`: records an error enum constructor or transitively calls a `parse` algorithm, inferring the error enum type automatically.
  3. `option`: returns `failure` (without error constructors) or transitively calls an `option` algorithm.
  4. `mut-pos`: advances its last `Nat` parameter (or calls a `mut-pos` helper passing an unshadowed `Nat` parameter), returning `α × Nat` (or `Nat` if void).
  5. `mut-self`: mutates its first parameter without returning a separate value (or calls a `mut-self` helper on it), returning the updated first parameter.
  6. `pure`: default when none of the above apply.
  7. `mut-queue` *(explicit only)*: a queue-processing handler loop that drains an input queue and returns `(optionalError, outputQueue, remainingInputQueue)`.
  8. `state-machine`: inferred on state-machine algorithms (see [Section 2.13](#213-state-machine)).
- **`lean-ret`** is inferred from header prose (`They return [failure|null or] <T>`, `a tuple of <T1> and <T2>`, disjunctive variants sharing a `sum` or dotted-`const` parent type, `if these steps return true`, `To check if ...`, `into a(n) <T>`, single-sentence delegation), state-machine callers (`<Struct> × List <Err>`), uniform `<ol>` `Return` statements, and `mut-self` / `mut-pos` / mutating-`except` defaults.
  Supply explicit `lean-ret` for refined return-type upgrades (such as upgrading `String` to a generated refinement type like `TokenText`), polymorphic return types, or dependent return types.
- **`lean-state-type`** (on non-state-machine algorithms) is inferred from a local `<dl>` struct placed between a heading-hosted `<hN dfn algorithm>` and its `<ol>`, or from bare (non-possessive) references to fields of a unique local struct inside the `<ol>`.
- **`lean-context-params`** propagates transitively across every caller (algorithms, setters, state machines, and grammar rules) from a single root declaration.

**Example `.bs` (covering `lean-elem-fn`, `mut-pos`, `mut-self` + leading `Assert:`, `parse` + `lean-injectable` + propagated `oracle`, `except`, and heading-hosted `<h4 dfn algorithm>` + `<dl>` struct):**

```html
<!-- Single-sentence range-shift with lean-elem-fn -->
<p>To <dfn export id="op-lower" lean-name="lowercaseString" lean-elem-fn="lowerRune">lowercase</dfn> a [=string=], replace all [=upper rune=]s in the string with their corresponding code point in [=lower rune=].</p>

<!-- Inferred mut-pos -->
<div algorithm>
<p>To <dfn export id="op-collect-digits">collect digits</dfn> from a [=string=] <var>input</var> given a [=position variable=] <var>position</var>:</p>
<ol>
  <li>Let <var>result</var> be the empty string.</li>
  <li>While <var>position</var> is not past the end of <var>input</var> and the code point at <var>position</var> in <var>input</var> is a [=digit rune=]:
    <p class="note">Termination: each iteration strictly decreases the number of remaining code points in <var>input</var>.</p>
    <ol>
      <li>Append the code point at <var>position</var> in <var>input</var> to <var>result</var>.</li>
      <li>Advance <var>position</var> by 1.</li>
    </ol>
  </li>
  <li>Return <var>result</var>.</li>
</ol>
</div>

<!-- Inferred mut-self with leading Assert: proof parameter + preservation theorem -->
<div algorithm>
<p>To <dfn export id="op-shorten" lean-name="Gadget.shorten">shorten</dfn> a [=gadget=] <var>g</var>:</p>
<ol>
  <li>Assert: <var>g</var> does not have a [=gadget/raw payload=].</li>
  <li>Let <var>items</var> be <var>g</var>'s [=gadget/payload=].</li>
  <li>Remove <var>items</var>'s last item, if any.</li>
</ol>
</div>

<!-- Inferred parse + error type + propagated context param + lean-injectable -->
<div algorithm>
<p>To <dfn export id="op-parse-tag">parse tag</dfn> given a [=string=] <var>input</var>:</p>
<ol>
  <li>If <var>input</var> is the empty string, then [=empty-widget=] error, return failure.</li>
  <li>If the result of running [=accept tag=] on <var>input</var> is false, then [=bad-rune=] error, return failure.</li>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<div algorithm lean-injectable="#op-parse-tag:tagFn:TagOracle → String → ParseOutcome ParseErr String">
<p>To <dfn export id="op-parse-labeled">parse labeled</dfn> given a [=string=] <var>input</var>:</p>
<ol>
  <li>Return the result of running [=parse tag=] on <var>input</var>.</li>
</ol>
</div>

<!-- Inferred except -->
<div algorithm>
<p>To <dfn export id="op-require-nonempty">require non-empty</dfn> given a [=string=] <var>input</var>:</p>
<ol>
  <li>If <var>input</var> is the empty string, then throw a [=RangeError=].</li>
  <li>Return <var>input</var>.</li>
</ol>
</div>

<!-- Heading-hosted algorithm with inferred lean-state-type from sibling <dl> -->
<h4 dfn algorithm export id="op-step-counter" lean-name="stepCounter" lean-params="(st : CounterState) (b : UInt8)" lean-ret="Nat × CounterState">Step counter</h4>
<p>A counter has an associated:</p>
<dl lean-name="CounterState">
  <dt><dfn id="cs-total">total</dfn></dt>
  <dd>A number, initially 0.</dd>
</dl>
<ol>
  <li>Set [=total=] to [=total=] + 1.</li>
  <li>Return [=total=].</li>
</ol>
```

**Generated Lean 4 (signatures and key bodies):**

```lean
def lowerRune (c : Char) : Char := ...
def lowercaseString (s : String) : String :=
  String.ofList (s.toList.map lowerRune)

def collectDigits (input : String) (position : Nat) : String × Nat := ...

def Gadget.shorten (g : Gadget) (_h_assert_1 : Gadget.hasRaw g = false) : Gadget := ...

def parseTag (oracle : TagOracle) (input : String) : Bikeshed2Lean.ParseOutcome ParseErr String := ...

def parseLabeledWith
    (tagFn : TagOracle → String → ParseOutcome ParseErr String)
    (oracle : TagOracle) (input : String) : Bikeshed2Lean.ParseOutcome ParseErr String := ...

def parseLabeled (oracle : TagOracle) (input : String) : Bikeshed2Lean.ParseOutcome ParseErr String :=
  parseLabeledWith parseTag oracle input

def requireNonEmpty (input : String) : Except String String := ...

def stepCounter (st : CounterState) (_b : UInt8) : Nat × CounterState := ...
```

**Relevant attributes:**

| Attribute | Effect on `algorithm` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-kind="algorithm"` | Compiles as a Lean `def`. | Inferred on `<div algorithm>`, `<hN dfn algorithm>`, `<ol>`-backed `<p>`, and `To <dfn>`; **explicit** only to override an enclosing `grammar`/`set` scope or on `lean-manual`. |
| `lean-params` | Explicit parameter binder list. | Inferred for concrete `<type-ref> <var>`, `<Container> of <Elem>`, setters, and subjects; **explicit** for polymorphic `{...}` binders or type overrides. |
| `lean-ret` | Return payload type (inside `Option`/`Except`/`ParseOutcome`/`× Nat` for effectful algorithms). | Inferred from header prose, `<ol>` returns, and effect defaults; **explicit** for refined return upgrades or polymorphic/dependent return types. |
| `lean-effect` | Calling convention (`pure`, `option`, `except`, `parse`, `mut-pos`, `mut-self`, `mut-queue`). | Inferred for all except `mut-queue`; optional override. |
| `lean-context-params` | Ambient parameters threaded into this function and all callers. | Propagated transitively; **explicit** only at the root declaration (usually a `lean-manual` oracle helper). |
| `lean-state-type` | Local state struct name for bare field reads/writes. | Inferred from sibling `<dl>` struct or unique bare local struct field refs; optional override. |
| `lean-type` *(on `<var>`)* | Overrides a local or parameter `<var>`'s type (e.g. `lean-type="Int"` for signed countdowns). | Optional override. |
| `lean-elem-fn` | Also emits the element-level helper on range-shift sequence transforms. | **Explicit** when the helper is desired. |
| `lean-list-helper` | Also emits a `List Char` helper on byte-hex formatting algorithms. | **Explicit** when the helper is desired. |
| `lean-injectable` | Syntax `"#target-id:paramName:ParamType[:wrapperName]"`; emits `<wrapperName>` (default `<name>With`) taking `paramName` plus default `<name>`. | **Explicit** when dependency injection is desired. |
| `lean-ignore` *(on `<li>`)* | Skips an individual step inside `<ol>`. | Optional opt-out. |

---

### 2.13 `state-machine`

Compiles a `<div algorithm>` containing a `<dl class="switch">` (or `<dl>` introduced by `state machine` prose) into:
- a state enum (`<StateType>`) with `rank` from the visible `Termination:` note,
- a local environment `structure` (`<EnvType>`, derived deterministically from `state_type`: `<Prefix>Env` when `state_type` ends with `State` and has length `> 5`, otherwise `<state_type>Env`) synthesized from pre-loop variables,
- per-state `StepM` handlers and proven `StateStepProgress` / `StateStepProgressInv` lemmas via `spec_advances`, and
- a total driver (`Bikeshed2Lean.runStateMachine`, or state-indexed `Bikeshed2Lean.runStateMachineInv` with `<driver>_stateAssert`, `<driver>_inv`, `<driver>_initPre`, and `<driver>_InvBundle` whenever the primary struct has an `Invariant:` or the machine has `<ol>`/`<dd>` `Assert:` steps).

**How to structure prose/DOM:**
- Write a `<div algorithm>` containing `switching on <var>state</var>` followed by a `<dl class="switch">` whose `<dt><dfn>` elements name each state (multiple `<dt>`s may share a single `<dd>`).
- Bikeshed infers `lean-kind="state-machine"` automatically on the `<div algorithm>` and normalizes every `<dt><dfn>` state with `data-lean-kind="enum"`, `data-lean-member-of="<StateType>"`, and `data-lean-ctor` (stripping any trailing word `state`).
- Provide the visible `<p class="note">Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: ...</p>` note right above the `<dl>`.
- Error enum types and `lean-context-params` are inferred automatically from referenced error constructors and callees.

**Example `.bs`:**

```html
<div algorithm="parse-widget" lean-name="parseWidget" lean-state-type="WidgetState">
<p>The <dfn export id="sm-widget">widget parser</dfn> takes a [=string=] <var>input</var>:</p>
<ol>
  <li>Let <var>gadget</var> be a new [=gadget=].</li>
  <li>Let <var>buffer</var> be the empty string.</li>
  <li>Let <var>state</var> be [=tag state=].</li>
  <li>
    <p>Keep running the following state machine by switching on <var>state</var>:</p>
    <p class="note">Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: tag state = 2, body state = 1.</p>
    <dl class="switch">
      <dt><dfn id="st-tag">tag state</dfn></dt>
      <dd>
        <ol>
          <li>Assert: <var>buffer</var> is a [=token text=].</li>
          <li>If [=c=] is the EOF code point, then set <var>gadget</var>'s [=gadget/tag=] to <var>buffer</var> and return.</li>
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
          <li>If [=c=] is the EOF code point, then return.</li>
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
/-- State enum for `parseWidget` (`widget.bs`:L173). -/
inductive WidgetState where
  | tag
  | body
  deriving DecidableEq, Repr, Inhabited

def WidgetState.rank : WidgetState → Nat
  | .tag => 2
  | .body => 1

structure WidgetEnv where
  gadget : Gadget := ({} : Gadget)
  buffer : String := ""
  deriving Repr

-- Plus generated per-state step handlers, termination proofs, and invariant bundle:
def parseWidgetWith (w : parseWidgetWith_InvBundle) (input : String) :
    Bikeshed2Lean.StateMachineResult ParseErr WidgetEnv := ...
```

**Relevant attributes:**

| Attribute | Effect on `state-machine` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-kind="state-machine"` | Compiles as a state-machine driver + step handlers. | Inferred from `<dl class="switch">` or `state machine` `<dl>` with `<dt><dfn>` states; optional override. |
| `lean-state-type` | Names the generated state enum (propagated as `data-lean-member-of` to `<dt><dfn>` states) and determines the generated environment struct name (`<Prefix>Env` if ending in `State` with length `> 5`, e.g. `WidgetState` → `WidgetEnv`, otherwise `<state_type>Env`). | Optional (defaults from algorithm name); **explicit** to choose a clean type pair like `WidgetState` / `WidgetEnv`. |
| `lean-params` | Explicit driver parameter binders (including `(default ...)` optional args). | Inferred from header `<p>`; optional override. |
| `lean-context-params` | Ambient parameters threaded to step handlers and driver. | Propagated transitively from callees; optional override. |
| `lean-injectable` | Emits an injectable `<name>With` variant replacing a called parser with a parameter. | **Explicit** when dependency injection is desired. |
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
<p>A [=string=] <var>input</var> <dfn export id="p-is-empty-tok">is blank</dfn> if <var>input</var> is the empty string.
A [=string=] <var>input</var> <dfn export id="p-is-not-empty-tok">is not blank</dfn> if it is not [=is blank=].</p>
<p><dfn export id="a-syn-blank">is empty text</dfn> is a synonym for [=is blank=].</p>

<p>A [=list=] <var>small</var> is a <dfn export id="p-subset" lean-name="isSubset" lean-params="{α : Type} [BEq α] (small : List α) (big : List α)">subset</dfn> of another [=list=] <var>big</var>
(and conversely, <var>big</var> is a <dfn export id="a-superset" lean-name="isSuperset">superset</dfn> of <var>small</var>)
if, for each <var>item</var> of <var>small</var>, <var>big</var> [=contains=] <var>item</var>.</p>
```

**Generated Lean 4:**

```lean
/-- Compiled from `widget.bs`:L48 (`#p-is-empty-tok`). -/
def isBlank (input : String) : Bool :=
  (input == "")

/-- Compiled from `widget.bs`:L49 (`#p-is-not-empty-tok`). -/
def isNotBlank (input : String) : Bool :=
  !(isBlank input)

/-- Compiled from `widget.bs`:L50 (`#a-syn-blank`). -/
def isEmptyText (input : String) : Bool :=
  isBlank input

/-- Compiled from `widget.bs`:L53 (`#p-subset`). -/
def isSubset {α : Type} [BEq α] (small : List α) (big : List α) : Bool :=
  (small).all (fun item => (big.contains item))

/-- Compiled from `widget.bs`:L53 (`#a-superset`). -/
def isSuperset {α : Type} [BEq α] (big : List α) (small : List α) : Bool :=
  isSubset small big
```

**Relevant attributes:**

| Attribute | Effect on `alias` | Explicit vs. inferred |
| --- | --- | --- |
| `lean-kind="alias"` | Compiles as a forwarding / negated / permuted wrapper. | Inferred for all four idioms above; optional override. |

---

## 3. Cross-Cutting Constructs

### 3.1 `Termination:` Notes

Lean 4 requires every recursive `while` loop and state machine to be total.
`bikeshed2lean` reads visible `<p class="note">Termination: ...</p>` elements (placed inside the `<li>` containing a `While` loop, or right before a state machine's `<dl class="switch">`) and fails closed if a loop lacks one.
Both Unicode minus (`−`, U+2212) and ASCII hyphen (`-`) are accepted.

All **6** recognized `Termination:` forms (parsed in `b2l/stmt.py`):

1. **State-machine lexicographic measure** *(state machines only)*:
   ```html
   <p class="note">Termination: each iteration strictly decreases the lexicographic pair (state rank, remaining code points in <var>input</var>), where the state ranks are: tag state = 2, body state = 1.</p>
   ```
   Accepts `remaining code points`, `remaining bytes`, or `remaining items`.
   The state names must match the `<dt><dfn>` texts in the `<dl>` (case-insensitively), and the integers become `<StateType>.rank`.

2. **Remaining elements in a sequence** *(pure `mut-pos` and `ParseM` loops)*:
   ```html
   <p class="note">Termination: each iteration strictly decreases the number of remaining code points in <var>input</var>.</p>
   ```
   Accepts `remaining bytes`, `remaining code points`, `remaining code units`, or `remaining items` (with optional `the number of`).

3. **Bounded subtraction (`N − var`)**:
   ```html
   <p class="note">Termination: each iteration strictly decreases 8 − <var>slotIndex</var>.</p>
   ```

4. **Queue consumer with optional pending error** *(paired with `lean-effect="mut-queue"` calls)*:
   ```html
   <p class="note">Termination: each iteration strictly decreases the length of <var>itemQueue</var> plus 1 if <var>pendingError</var> is non-null.</p>
   ```

5. **Sequence length difference (`length − var`, with optional `+ N` offset and optional linked `length` function)**:
   ```html
   <p class="note">Termination: each iteration strictly decreases <var>input</var>'s [=code point length=] + 1 − <var>position</var>.</p>
   ```
   Also accepts `the [code point] length of <var>input</var> [+ N] − <var>position</var>`.
   When `length` or `code point length` is an `<a>` link to a compiled length function, `bikeshed2lean` emits calls to that linked function in the termination proof.

6. **Direct decreasing variable** *(supports `Nat` and signed `Int`, emitting `.toNat` for `Int` variables compared with `< 0` or annotated `lean-type="Int"`)*:
   ```html
   <p class="note">Termination: each iteration strictly decreases <var>remaining</var>.</p>
   ```

---

### 3.2 Normative `Invariant:` Blocks and `Assert:` Steps

#### Type Invariants (`Invariant:` / `.invariant`)

Patched Bikeshed adds a dedicated `.invariant` block (leaving `<assert>` and inline `Assert:` untouched).
Plain Markdown `Invariant:` works **anywhere** in a specification—even outside an opted-in section—whenever its subject is an opted-in local `struct` or `sum` (including manual disjoint-union `type`s and intermediate unions, or when citing a variant directly):

```markdown
Invariant: A [=is reserved|reserved=] [=gadget=]'s [=gadget/payload=] is always a list, i.e., it is never a [=widget payload/raw payload=].
```

- You do **not** need `<p class="invariant" lean>` outside opted-in sections unless you want a fail-closed check that the block's subject resolves.
- Add `lean-ignore` to an individual `.invariant` block (or an enclosing heading/section) to skip a prose-only invariant.
- Explanatory `, i.e., ...` glosses are stripped automatically, so editors can keep human-readable clarifications alongside normative prose.
- **Do not distort prose for the compiler:** if an invariant cannot be stated cleanly in natural prose, mark it `lean-ignore` and record the corresponding property in `<Namespace>/Spec.lean` or `Solution.lean`.

Bikeshed renders `.invariant` with its built-in `style-invariant` stylesheet (customizable via `Invariant Class`).
`bikeshed2lean` resolves the subject local `struct` or `sum` (including manual sum types defined by disjoint-union prose such as `A <dfn>T</dfn> is a <V1>, ..., or a <Vk>.`, with optional `lean-ctor` overrides, or intermediate union types forwarding to sub-variants) and compiles every active `.invariant` block for that type into `<Type>.Invariant`, scheduled topologically after all helper predicates and grammar rules it references and before state-machine/setter callers:

```lean
/-- Invariant compiled from `widget.bs`:L81. -/
def Gadget.Invariant (u : Gadget) : Prop :=
  (Gadget.isReserved u = true → Payload.isList u.payload = true)
```

Supported invariant prose shapes include:

- **Sum-type variant clauses** (compiled into pattern-matching `def <Sum>.Invariant : <Sum> → Prop`):
  negative/positive element membership (`does not contain any <pred>`, `contains only <pred>`),
  exact list/string lengths (`has <N> <items>` / `'s size is <N>`),
  non-empty checks, and predicate/grammar/normalizer checks.
- **Struct clauses** (compiled into `def <Struct>.Invariant (u : <Struct>) : Prop`):
  normalizer + grammar/predicate checks (`<field> is a <normalizer> <grammar>`),
  `Option` propagation (`If a <S>'s <field> is non-null, it satisfies the <T> invariants`),
  conditionals with conjoined clauses (`If <cond>, <c1>, <c2>, and <c3>`),
  compound possessive subjects (`its <f1> and <f2> are the empty string`),
  variant guards (`is not a <v1> or a <v2>`, `is a <v> only when <cond>`),
  predicate negations (`does not have a <pred>`, `does not satisfy <pred>`, `is not the case that ...`),
  and function/table inequalities (`its <f1> is not the <fn> for its <f2>`).

Type invariants describe completed, post-parse records:
state-machine parsers assume the invariant on read-only base inputs and entry records,
not on the mutating output record mid-parse while its fields are still being populated.

Opted-in `.invariant` blocks are fail-closed:
if an opted-in `.invariant` does not reference a local `struct` or `sum` type (or contains unrecognized prose), compilation fails with a `CompileError` unless you mark the block `lean-ignore`.

#### Algorithm `Assert:` Steps

`bikeshed2lean` compiles normative `Assert:` list items fail-closed in three contexts:

1. **Leading algorithm `Assert:` steps** (before the first non-assert step in an `<ol>`):
   compiled into proof parameters (`(_h_assert_1 : ...)`) on the generated Lean function (with automatic proof discharge at call sites when possible).
   For `mut-self` algorithms asserting a struct sum-predicate (like `Gadget.shorten` above),
   `bikeshed2lean` automatically narrows the sum field and emits a preservation theorem.
2. **Mid-algorithm `Assert:` steps** (inside a loop or branch):
   compiled into an inline proof step (including closed `set-family` inclusion checks).
3. **State-machine `<ol>` and `<dd>` `Assert:` steps:**
   pre-loop `Assert:` steps become entry proof preconditions,
   while per-state `<dd>` `Assert:` steps (such as `Assert: <var>buffer</var> is a [=token text=].`) become per-state entry preconditions on that state's step handler.

If a spec contains a prose-only `Assert:` step that is intentionally not formalized in Lean,
mark that specific list item with `<li lean-ignore>` so compilation skips just that step.

---

### 3.3 Normative `Theorem:` Blocks, `Challenge.lean`, and `lake comparator`

Patched Bikeshed supports `Theorem:` paragraph shorthand and `<p class="theorem">` / `<div class="theorem">` callouts (styled with its built-in `style-theorem` stylesheet and customizable via `Theorem Class`).
Unannotated `.theorem` blocks remain prose-only and are ignored by `bikeshed2lean` even inside opted-in sections.

**Division of labor:**
Spec editors write clear, human-readable theorem statements;
proof engineers opt them into Lean verification, add internal `lean-signature` escape hatches only where prose alone is insufficient, and write the proofs in `<NS>/Solution.lean` (never twist specification prose just to match a prose pattern).

To compile theorem obligations into `<NS>/Challenge.lean` (`--challenge-out`) and `comparator.json` (`--comparator-out`, both supporting `--check`),
opt individual `.theorem` blocks in explicitly via `lean`, `lean-name`, or `lean-signature` on `<p class="theorem">`, `<div class="theorem">`, or child `<li>` / `<p>` / `<span>` items:

- **Prose compilation (primary path):**
  `bikeshed2lean` compiles natural-language theorem prose directly into `public theorem ... := by sorry` obligations:
  - **Subtype containment:** `Every <a>A</a> is a(n) <a>B</a>.`
  - **Input-refinement preservation** (single or multi-function `or`/`and` lists):
    `Applying <a>f1</a>, <a>f2</a>, or <a>f3</a> to a(n) <a>A</a> returns a(n) <a>B</a>.`,
    list-element preservation (`on any delimiter <a>D</a> returns a <a>list</a> of <a>B</a>s`),
    and sequence-element preservation (`returns a <a>S</a> whose <a>items</a> are all <a>P</a>`).
  - **Precondition-guarded and unconditional return preservation:**
    `Whenever the precondition of <a>f</a> holds (...), the result is always a(n) <a>B</a>.`
    and `The <a>f1</a> and <a>f2</a> always return a(n) <a>B</a>.`
  - **Mutual inverses and left inverses:**
    `<a>f</a> and <a>g</a> are mutual inverses ...` (automatically threading dependent proof witnesses emitted earlier in the spec),
    `<a>f</a> is a left inverse of <a>g</a> ...`,
    `<a>f</a> the <a>g</a> of any <a>X</a> returns that <a>X</a>.`,
    and `For any ... <var>x</var> (...), <a>f</a> applied to the result of <a>g</a> on <var>x</var> returns <var>x</var>.`
  - **Zero-error grammar equivalence:**
    `For any <a>InputType</a>, [running] the <a>parser</a> [with <i>flag</i> set to false/true] succeeds with no <a>error-type</a> if and only if the input is [the empty string or] a <a>Grammar</a>.`
    Follow-up sentences or adjacent `<span>`s in the same `.theorem` block may say `Running it with <i>flag</i> set to true ...` to reuse the preceding input type and parser.
    *(Note: unique-derivation clauses and grammars requiring extra context parameters fail closed in pure prose and must use `lean-signature`.)*
- **Multi-theorem blocks (`<div>` and `<span>` rules):**
  - Inside `<div class="theorem" lean>` containing `<ul>`/`<ol>`, every non-ignored `<li>` is compiled (unannotated `<p>` lead-ins before the list are treated as headers unless explicitly annotated with `lean`/`lean-name`/`lean-signature`).
    If the `<div>` has no list, every non-ignored `<p>` is compiled.
    If the `<div>` omits `lean`, only child `<li>`/`<p>`/`<span>` items carrying a Lean opt-in attribute are compiled.
  - Inside `<p class="theorem" lean>` (or an `<li>`), wrapping individual clauses in `<span lean>` (prose) or `<span lean-name="..." lean-signature="...">` compiles each annotated `<span>` in order without turning prose into a bullet list.
- **Explicit signature escape hatch (`lean-name` + `lean-signature`):**
  When a theorem references helpers or derivation types defined in `<NS>/Spec.lean`, or needs Lean-only plumbing (`Option.elim`, measure lambdas, tuple projections, witness bundles, dependent proof arguments),
  annotate the `.theorem` element or child item with **both** `lean-name="..."` (required whenever `lean-signature` is used) and `lean-signature="..."`.
  Both Bikeshed and `bikeshed2lean` reject empty signatures, unbalanced delimiters, `:=`, and `sorry`.
- **Generated `Challenge.lean`, `comparator.json`, and `lake comparator`:**
  - `<NS>/Challenge.lean` imports `<NS>.Spec` and emits `set_option warn.sorry false` so package-level `warningAsError = true` allows intentional challenge `sorry` stubs while still catching other warnings.
    **Never** import `<NS>.Challenge` from `<NS>.lean` or `<NS>.Solution`.
  - `comparator.json` follows Lake's `Check.Config` schema (`challenge_module`, `solution_module`, `theorem_names`, and `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`).
  - Run `lake --dir lean build` followed by `(cd lean && lake comparator)` to verify that every named theorem in `<NS>.Solution` matches `<NS>.Challenge` and uses only permitted axioms.
    Note that `lake comparator` treats binder names as alpha-equivalent, **but compares types syntactically without unfolding `abbrev`s** (so `Solution.lean` must use the exact same type aliases as `Challenge.lean`).
  - Published HTML emits **zero** `data-lean-*` attributes on `.theorem` elements or their descendants, and `bikeshed2lean` keeps theorems outside `manifest["symbols"]`.

---

### 3.4 Writing `lean-manual` Bindings (`Prelude.lean` vs. `Spec.lean`) and the 5-Layer `module` Layout

Formalized specification packages follow a 5-layer Lean `module` layout under `lean/` (see [ADR 0010](decisions/0010-lean-module-five-layer-package-layout.md)):

1. **`<NS>/Prelude.lean`** (`module`, `@[expose] public section`) — **pre-`Generated`** hand-written types, combinators, and oracle signatures referenced by `lean-manual` attributes.
2. **`<NS>/Generated.lean`** (`module`, `@[expose] public section`) — mechanically compiled from `.bs` (auto-importing `<NS>.Prelude` when present).
3. **`<NS>/Spec.lean`** (`module`, `@[expose] public section`) — **post-`Generated`** human-checked specification helpers, typeclass instances, derivation types, and invariants (must build cleanly even if `Proofs/` and `Solution.lean` are deleted).
4. **`<NS>/Proofs/*.lean`** (`module`, importing `<NS>.Spec`) + **`<NS>/Solution.lean`** (`module`, **private** `import <NS>.Proofs.*`) — internal proof scripts hidden from downstream modules, with `Solution.lean` re-exporting only curated `public theorem`s and verified wrappers under `namespace <NS>`.
5. **`<NS>.lean`** (`module`, `public import <NS>.{Prelude, Generated, Spec, Solution}`) — top-level entry point for downstream specs (`Lean-Import: <NS>`).

**`Prelude.lean` vs. `Spec.lean` rule of thumb:**
Every `lean-manual` target is referenced directly inside `Generated.lean` and therefore **must exist before `Generated.lean`** (in Lean core, an upstream `Lean-Import`, or `<NS>/Prelude.lean`).
By contrast, `Challenge.lean` imports `<NS>.Spec`, so `lean-signature` theorems can freely reference post-`Generated` definitions, derivation types, and serializers in `<NS>/Spec.lean`.

When a definition is implemented by hand in Lean core or `<NS>/Prelude.lean`,
annotate its Bikeshed `<dfn>` with `lean-manual="<LeanTarget>"`.

**Why explicit signature attributes are required on `lean-manual` definitions:**
`bikeshed2lean` compiles strictly from Bikeshed's in-memory DOM and imported JSON manifests — it **never parses `.lean` source files or invokes Lean's elaborator**.
Therefore, whenever you add `lean-manual` to a definition, you must tell `bikeshed2lean` the Lean-level interface that callers depend on:

- **`lean-kind`** *(always required on `lean-manual`)*: `type`, `const`, `algorithm`, `predicate`, `set`, etc.
- **`lean-params` and `lean-ret`** *(required on `lean-manual` functions/algorithms/predicates)*: exact Lean binders and return type so call sites pass arguments in the right order, insert coercions, and infer caller return types.
- **`lean-effect`** *(required when non-`pure`)*: e.g. `option`, `except`, `parse`, `mut-pos`, `mut-self`, or `mut-queue`.
- **`lean-context-params`** *(required on root oracle helpers)*: declare once on the manual oracle helper (e.g. `lean-context-params="(oracle : TagOracle)"`) and let `bikeshed2lean` propagate it automatically to every caller and grammar rule.
- **`lean-type`** *(when needed)*: e.g. `lean-type="List"` on list-backed type aliases, or an explicit type on a manual `const`.
- **`lean-ctor`** *(on manual constructors)*: triggers derived `data-lean-member-of` from `Ns.Parent.ctor` and optional `Option <T>` `value_type` inference.

**How Bikeshed reflects `lean-manual`:**
- `data-lean-name` is emitted verbatim as `<LeanTarget>` (Bikeshed **never** prepends `Lean-Namespace`).
- `data-lean-module` is **omitted** (only generated definitions carry `<Namespace>.Generated`).
- `lean-manual` itself is stripped from published HTML.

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
<p>A <dfn export id="t-nonempty-tok" lean-kind="type" lean-manual="Widget.NonEmptyToken">non-empty token</dfn> is a non-empty [=token text=].</p>
<p>To <dfn export id="op-oracle" lean-kind="algorithm" lean-manual="oracle.accepts" lean-context-params="(oracle : TagOracle)" lean-params="(s : String)" lean-ret="Bool">accept tag</dfn> a [=string=] <var>s</var>.</p>
```

---

## 4. Attribute and Metadata Reference Summary

Bikeshed accepts exactly **20** author input attributes (`12` reflected in published HTML + `8` internal-only)
and computes **3** derived-only public HTML attributes automatically,
yielding exactly **15** public `data-lean-*` attributes on opted-in `<dfn>`s, heading-hosted definitions (`<h2 dfn>`–`<h6 dfn>`), and anonymous opted-in `<div algorithm>`s.

### 4.1 The 20 Valid Author Input Attributes

#### Public Reflected Input Attributes (12)

| Input Attribute | Published HTML (`<dfn>`) | Valid Elements | Inferred When Omitted? | Purpose |
| --- | --- | --- | --- | --- |
| `lean-name` | `data-lean-name` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<table>`, `<dl>`, `<ul>`, `<p>`, and `<li>`/`<span>` inside `.theorem` | Yes on `<dfn>`/`<div algorithm>`/prose theorems; **explicit** on enum/`<dl>`-struct containers and with `lean-signature` | Explicit Lean local or qualified declaration name. |
| `lean-kind` | `data-lean-kind` | `<section>`, `<h2>`–`<h6>`, `<div>`, `<p>`, `<dfn>`, `<table>`, `<dl>`, `<ul>`, `<ol>` | Yes (except `grammar`, `lean-manual`, and literal-free union `set`s) | One of the 14 construct kinds in [Section 2](#2-authoring-guide-for-all-14-lean-kinds). |
| `lean-params` | `data-lean-params` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>`; plus `<section>`, non-`<dfn>` `<h2>`–`<h6>`, non-algorithm `<div>` *(require an active `lean-kind`)* | Yes for concrete signatures (explicit for `{...}` polymorphism / `lean-manual`) | Explicit Lean parameter binder list. |
| `lean-context-params` | `data-lean-context-params` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>`, `<section>`, `<h2>`–`<h6>` | Yes (propagated transitively + auto-discovered `Option <Struct>` grammar context) | Ambient oracle/context parameters. |
| `lean-ret` | `data-lean-ret` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>` | Yes (explicit for refined upgrades, polymorphic/dependent returns, `lean-manual`) | Return payload type expression. |
| `lean-effect` | `data-lean-effect` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>`, `<section>`, `<h2>`–`<h6>` | Yes (except `mut-queue` and non-`pure` `lean-manual`) | One of 8 effects: `pure`, `option`, `except`, `parse`, `state-machine`, `mut-pos`, `mut-self`, `mut-queue`. |
| `lean-type` | `data-lean-type` | `<dfn>`, `<hN dfn>`, `<var>`, `<p>`, `<td>`, `<th>`, `<table>`, `<dl>`, `<div algorithm>`; plus `<section>`, non-`<dfn>` `<h2>`–`<h6>`, non-algorithm `<div>` *(require an active `lean-kind`)* | Defaults from context/prose | Explicit element, field, constant, `<var>`, or `List`-backed alias type. |
| `lean-value-type` | `data-lean-value-type` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>` | Yes (from `lean-refined-type` or `optionally with a <T>` constructor prose) | Lean value type when referenced in type position. |
| `lean-refined-type` | `data-lean-refined-type` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>` | No (opt-in feature) | Generates a proof-carrying refinement `structure <Ident>` alongside a predicate/set. |
| `lean-ctor` | `data-lean-ctor` | `<dfn>`, `<dt>` *(state-machine states)* | Yes (lowerCamelCase, stripping shared suffix on `sum` and `state` on state machines) | Explicit Lean constructor identifier. |
| `lean-elem-fn` | `data-lean-elem-fn` | `<dfn>`, `<hN dfn>`, `<p>`, `<div algorithm>` | No (opt-in feature) | Emits an auxiliary element-level helper on range-shift sequence transforms. |
| `lean-list-helper` | `data-lean-list-helper` | `<dfn>`, `<hN dfn>`, `<p>`, `<div algorithm>` | No (opt-in feature) | Emits an auxiliary `List Char` helper on `<ul>` string predicates or byte-hex formatters. |

#### Internal-Only Input Attributes (8 — Stripped from Published HTML)

| Input Attribute | Valid Elements | Inferred When Omitted? | Purpose |
| --- | --- | --- | --- |
| `lean` | `<section>`, `<h2>`–`<h6>`, `<div>`, `<p>`, `<dfn>`, `<ol>`, `<ul>`, `<dl>`, `<table>`, and `<li>`/`<span>` inside `.theorem` | Optional whenever any other non-ignore `lean-*` attribute is present | Boolean opt-in marker. |
| `lean-ignore` | Any element | No (explicit opt-out) | Excludes a heading subsection, container, paragraph, `<li>` step, `<dfn>`, `.invariant`, or `.theorem`. |
| `lean-manual` | `<dfn>`, `<hN dfn>`, `<div algorithm>`, `<p>` | No (explicit manual binding) | Binds verbatim to a hand-written Lean declaration without namespace prefix (reflected via `data-lean-name`). |
| `lean-deriving` | `<dfn>`, `<table>`, `<dl>` | Defaults to `DecidableEq, Repr` (+ `Inhabited` on defaulted structs) | Comma-separated `deriving` clause list. |
| `lean-spec-name-fn` | `<table>`, `<dl>`, `<ul>` | No (opt-in feature) | Emits `<Enum>.<fn> : <Enum> → String` returning original `<dfn>` strings. |
| `lean-state-type` | `<div algorithm>`, `<hN dfn algorithm>`, `<dl>`, `<ol>`, `<li>`, `<h2>`–`<h6>` | Yes for sibling `<dl>` / bare-field structs; defaults from algorithm name on state machines | Names a state machine's state enum (deriving its env struct as `<Prefix>Env` or `<state_type>Env`) or an algorithm's local state struct. |
| `lean-injectable` | `<div algorithm>`, `<dfn>` | No (opt-in feature) | Dependency-injection wrapper `#id:param:Type[:wrapperName]`. |
| `lean-signature` | `.theorem` elements and `<li>`/`<p>`/`<span>` items inside `.theorem` | No (explicit escape hatch; requires `lean-name`) | Explicit Lean theorem binder and proposition signature (must be non-empty, balanced, and contain neither `:=` nor `sorry`). |

### 4.2 The 3 Derived-Only Public HTML Attributes

Bikeshed computes these automatically and rejects them with a fatal error if written by hand in `.bs` source.
Together with the 12 public reflected input attributes above, they make up the **15** public `data-lean-*` attributes:

| Derived HTML Attribute | Source | Meaning |
| --- | --- | --- |
| `data-lean-module` | `Lean-Namespace` metadata | `<Lean-Namespace>.Generated` on every generated definition (omitted on `lean-manual`). |
| `data-lean-member-of` | Struct `<dfn for="...">` / `<dl>` structs, `enum` containers, `sum` siblings, `set-family` members, state-machine `<dt><dfn>`s, and qualified `lean-manual` + `lean-ctor` | Local Lean name of the enclosing parent type (`struct`, `enum`, `sum`, `set-family`, or state enum). |
| `data-lean-field` | Paragraph-style `<dfn for="<struct>">` and `<dl>` struct `<dt><dfn>` entries | Derived Lean `lowerCamelCase` struct field identifier. |

### 4.3 Document Metadata Keys

| Metadata Key | Syntax & Cardinality | Purpose |
| --- | --- | --- |
| `Lean-Namespace` | Single Lean identifier | Wraps generated Lean `module` in `@[expose] public section` and `namespace ... end ...`, qualifies `data-lean-name`, and derives `<Namespace>.Generated` and optional sibling `<Namespace>.Prelude` import. |
| `Lean-Root` | Relative path (`.` or `/`-separated segments without leading/trailing `/`, `\`, whitespace, or `..`; default `lean`) | Identifies the Lean package directory relative to `Repository` and emits `<meta name="lean-root" content="...">` when `Lean-Namespace` is set. |
| `Lean-Import` | Repeatable `<Namespace> <git-url> [<rev> [<subDir>]]` (2–4 tokens; `<subDir>` defaults to `lean`, `.` for root) | Emits `public import <Namespace>`, syncs `# BEGIN/END bikeshed2lean-deps` in `lakefile.toml`, requires a normative citation (`[[!SPEC]]` or normative link), and drives Lake manifest discovery. |
| `Invariant Class` | Single CSS class (default `invariant`) | Configures Bikeshed's CSS class for `Invariant:` / `.invariant` blocks (see patched Bikeshed docs `#notes-etc`). |
| `Theorem Class` | Single CSS class (default `theorem`) | Configures Bikeshed's CSS class for `Theorem:` / `.theorem` blocks (see patched Bikeshed docs `#notes-etc`). |
