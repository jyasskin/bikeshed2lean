# `bikeshed2lean` Architecture & Language Specification

`bikeshed2lean` is a compiler from Bikeshed (`.bs`) specifications to total Lean 4 definitions and per-spec JSON symbol manifests.
It extends Bikeshed with first-class `lean-*` markup attributes and `Lean-*` metadata keys that normalize to standard HTML5 `data-lean-*` attributes aligned with [`spec-dfn-contract`](https://github.com/speced/spec-dfn-contract).
For a practical specification author's guide with worked `.bs` → Lean 4 examples for every `lean-kind`, see [docs/AUTHORING.md](docs/AUTHORING.md).

---

## 1. Strict Spec-Agnosticism Contract

No specification-specific names, types, section IDs, validation errors, scheme names, state names, encodings, or prose heuristics may appear anywhere in:

- the patched Bikeshed fork (`bikeshed/lean.py` and its Lean hooks)
- `bikeshed2lean.py` and the `b2l/` compiler package
- `lean/` (the `Bikeshed2Lean` Lake package)

All sets, lookup tables, enums, structs, writing grammars, algorithms, and state machines are compiled purely from `.bs` DOM structure, Bikeshed link resolution, general `lean-*` / `Lean-*` annotations, and imported JSON symbol manifests.
Every generic sequence helper in `Bikeshed2Lean` (`matchesEscapedUnits`, `collapseRuns`, `replacePair`, `QueueConsumer`, etc.) is parameterized over triggers, predicates, and replacements, and `Bikeshed2Lean` radix helpers never shadow compiled upstream spec predicates (such as `Infra.isASCIIDigit` or `Infra.isASCIIHexDigit`) when a spec links to them.
An automated test in `tests/` enforces this invariant by checking for forbidden spec-specific identifiers across the compiler, `bikeshed/lean.py`, and `Bikeshed2Lean`.

---

## 2. `Lean-*` Metadata Keys (`<pre class=metadata>`)

Bikeshed registers the following first-class metadata keys in `bikeshed/metadata/keys.py` and `MetadataManager` (and validates them in `bikeshed/lean.py`).
Because Bikeshed title-cases metadata keys, authors write hyphenated keys (`Lean-Namespace`, `Lean-Import`).
These keys do not alter the visible Spec Metadata `<dl>` header.

| Metadata Key | Cardinality | Purpose |
| --- | --- | --- |
| `Lean-Namespace` | Single string | Lean `namespace ... end ...` wrapping generated definitions (e.g. `Infra`, `URL`). Emitted as `<meta name="lean-namespace" content="...">` in HTML `<head>` and used to qualify generated `data-lean-name` and manifest `lean_name`. Bikeshed and `bikeshed2lean` derive `<Lean-Namespace>.Generated` for `<meta name="lean-module" content="...">`, default `data-lean-module`, and manifest `"module"`. When a sibling `Manual.lean` file exists next to `--output`, `bikeshed2lean` automatically emits `import <Lean-Namespace>.Manual`. |
| `Lean-Import` | Repeatable | Lean module name for a referenced specification emitted as `import <Module>` at the top of the generated `.lean` file (`import Bikeshed2Lean` is always emitted first implicitly, and sibling `<Lean-Namespace>.Manual` is auto-imported when present; duplicates are removed). |
| `Invariant Class` | Single string (default `invariant`) | Bikeshed metadata key naming the CSS class used for normative `.invariant` blocks (`<p class="invariant">`, `<div class="invariant">`, and the `Invariant:` markdown shorthand). |

---

## 3. `lean-*` Attribute Taxonomy & Opt-In Semantics

In `.bs` source, authors write concise `lean` / `lean-*` attributes (or explicit `data-lean-*` spellings for the 12 public input attributes).
Bikeshed's `ATTR_SHORTCUTS` in `bikeshed/h/parser/html.py` normalizes all 19 supported `lean` / `lean-*` input shortcuts (plus `data-lean` and the 6 internal `data-lean-*` spellings) into internal `bs-lean` / `bs-lean-*` slots in `Element.rareBs`.
`bikeshed/lean.py` validates all Lean attributes (catching unknown `lean-*` / `data-lean-*` / `bs-lean-*` attributes and author-written derived-only `data-lean-*` attributes immediately with `m.die`), resolves opt-in scopes, automatically derives `data-lean-module`, `data-lean-member-of`, and `data-lean-field`, and reflects **only the 15 public `data-lean-*` attributes (`PUBLIC_DATA_LEAN_ATTRS`)** onto opted-in `<dfn>` elements, heading-hosted definitions (`<h2 dfn>`–`<h6 dfn>`, `<hN dfn algorithm>`), and anonymous opted-in `<div algorithm>` containers.
`bikeshed/cleanup.py` strips any remaining `data-lean*` attributes from non-definition elements (including plain scoping headings and `<dl>`/`<table>`/`<ul>` containers) and strips any non-public `data-lean*` attributes, while preserving all `bs-lean*` attributes in `Element.rareBs` for in-memory consumers like `bikeshed2lean`.

The **15 public reflected attributes (`PUBLIC_DATA_LEAN_ATTRS`)** consist of **12 public input attributes** (`data-lean-name`, `data-lean-kind`, `data-lean-params`, `data-lean-context-params`, `data-lean-ret`, `data-lean-effect`, `data-lean-type`, `data-lean-value-type`, `data-lean-refined-type`, `data-lean-ctor`, `data-lean-elem-fn`, `data-lean-list-helper`) plus **3 derived-only output attributes** (`data-lean-module`, `data-lean-member-of`, `data-lean-field`) that Bikeshed computes automatically and rejects if authored manually.
The remaining **7 internal-only input attributes** (`lean`, `lean-ignore`, `lean-manual`, `lean-deriving`, `lean-spec-name-fn`, `lean-state-type`, `lean-injectable`) remain in `Element.rareBs` (`bs-lean*`) and are never serialized into published HTML.

### 3.1 Opt-In, Opt-Out, and Manual Binding

| Author Attribute | Reflected HTML Attribute | Valid Elements | Semantics |
| --- | --- | --- | --- |
| `lean` | *(internal `bs-lean`)* | `<section>`, `<h2>`–`<h6>`, `<div>`, `<p>`, `<dfn>`, `<ol>`, `<ul>`, `<dl>`, `<table>` | Opts the element (or, for headings `<h2>`–`<h6>`, all following sibling content until the next heading of equal or higher rank) into Lean compilation. Optional whenever any other `lean-*` attribute except `lean-ignore` is present on the same element; never serialized as `data-lean=""`. |
| `lean-ignore` | *(internal `bs-lean-ignore`)* | Any element (including `<li>` inside an opted-in `<ol>` and individual `<dfn>`s inside multi-`<dfn>` `<p>`s) | Opts this element (or heading subsection) out of Lean compilation inside an opted-in scope. Suppresses compilation of out-of-scope `<dfn>`s, fields, or `<ol>` steps; never serialized into HTML. |
| `lean-manual="<LeanTarget>"` | *(internal `bs-lean-manual`; reflected via `data-lean-name`)* | `<dfn>`, `<div algorithm>`, `<p>`, `<table>`, `<dl>` | Binds this definition to a hand-written Lean definition, type, or stdlib primitive instead of generating its body from prose. Registers the symbol in the manifest and emits `data-lean-name="<LeanTarget>"` verbatim (never prepending `Lean-Namespace` to `lean-manual` targets such as `Bool`, `String`, or `Infra.Manual.foo`, omitting `data-lean-module`, and never emitting `data-lean-manual`). When paired with `lean-ctor` on a qualified target such as `Ns.Parent.ctor`, Bikeshed automatically derives `data-lean-member-of="Parent"`. |

Non-normative elements (`class=note`, `class=example`, `class=warning`, `class=XXX`, `class=non-normative`, `class=informative`, `class=domintro`, `<pre class=idl>`, `<pre class=metadata>`, `<pre class=anchors>`, `<hr>`, `<script>`, `<style>`) are ignored inside opted-in scopes, **except** `<p class="note">` whose visible text begins with `Termination:`, which is the sole mechanism supplying loop and state-machine termination measures (including state-machine ranks, resolving linked `<a ...>length</a>` functions in `<var>seq</var>'s <a>length</a> [+ N] − <var>i</var>`, and emitting `.toNat` for signed `Int` countdown variables).
Explanatory `<p>` elements that contain no `<dfn>` (and are not consumed by a grammar rule or lookup table) are skipped cleanly without requiring `lean-ignore`, while every opted-in `<dfn>`, algorithm `<ol>` step, `.invariant` block, and unhandled non-`<p>` container remains strictly fail-closed.

Multi-`<dfn>` paragraphs and anonymous algorithm containers:

- A single `<p>` may contain multiple `<dfn>` elements (for example, a primary type plus a property `<dfn>`, or an algorithm plus a named-parameter `<dfn>`).
  Both `bikeshed/lean.py` and `bikeshed2lean` process every `<dfn>` individually and never clobber a child `<dfn>`'s own `lean-manual`, `lean-kind`, `lean-name`, or `lean-ignore` with its enclosing `<p>`'s attributes.
- A `<div algorithm="..." lean-name="...">` without an inner `<dfn>` (such as an IDL attribute setter block) is a valid compilation unit.
  It emits applicable public `data-lean-*` attributes (including `data-lean-name`, `data-lean-kind`, and derived `data-lean-module`) on the `<div>` and registers in the manifest under its element `id` (or slugified `data-algorithm` name when no `id` is set).

### 3.2 Symbol Naming, Kinds, Signatures, and Effects

| Author Attribute | Reflected HTML Attribute | Valid Elements | Semantics |
| --- | --- | --- | --- |
| `lean-name="<Ident>"` | `data-lean-name` *(public on `<dfn>` / anon `<div algorithm>`)* | `<dfn>`, `<div algorithm>`, `<table>`, `<dl>`, `<p>`, `<tr>`, `<li>`, `<dt>` | Explicit Lean local or qualified name (e.g. `isASCIIDigit`, `URLRecord.shortenPath`). When omitted on an opted-in generated `<dfn>`, derived deterministically from primary `<dfn>` text (`is<PascalCase>` for `set`; `<PascalCase>` for `type`/`struct`/`enum`/`set-family`/`grammar`; `<camelCase>` otherwise). |
| `lean-kind="<kind>"` | `data-lean-kind` *(public)* | `<section>`, `<h2>`–`<h6>`, `<div>`, `<p>`, `<dfn>`, `<table>`, `<dl>`, `<ul>`, `<ol>` | Structural compilation kind (inheritable from section/heading/container to contained definitions unless overridden on the child). |
| `lean-type="<LeanType>"` | `data-lean-type` *(public on `<dfn>`)* | `<dfn>`, `<var>`, `<p>`, `<td>`, `<th>`, `<table>`, `<dl>`, `<div algorithm>`, `<section>`, `<h2>`–`<h6>` | Explicit Lean type annotation (element type `Char`, `UInt8`, or shorthand `CharLike` for `Bikeshed2Lean.CharLike` on `set` / `set-family`, field type override for `struct`, variable/parameter type such as `Int` on `<var>`, constant type for `const`). |
| `lean-value-type="<LeanType>"` | `data-lean-value-type` *(public)* | `<dfn>`, `<div algorithm>`, `<p>` | Lean representation type used when a `set` or `predicate` `<dfn>` is referenced in type position (for example, a subset predicate whose Lean value representation is `Char` or `String`), while keeping the compiled predicate signature intact. Recorded as `"value_type"` in the manifest. |
| `lean-refined-type="<Ident>"` | `data-lean-refined-type` *(public)* | `<dfn>` (`predicate` / `set`), `<div algorithm>`, `<p>` | Emits a proof-carrying refinement `structure <Ident>` alongside the compiled predicate (`val : <Base>`, `valid : <pred> val = true := by decide`, `@[ext]`, `DecidableEq`, `Repr`, `Coe <Ident> <Base>`, `<Ident>.of?`, and `@[simp] <Ident>.toList` when `<Base> == String`). Its base type is inferred from the predicate's parameter type (defaulting to `String` for `[StringLike S C]`). Manual wrapper types (`lean-kind="type"` with `lean-manual`) infer `"refined_base"` in the manifest from `is a(n) [non-empty] <refined-type-ref>` prose when the target type differs from `lean-manual`. |
| `lean-params="<sig>"` | `data-lean-params` *(public)* | `<dfn>`, `<div algorithm>`, `<p>`, `<section>`, `<h2>`–`<h6>` | Explicit Lean parameter binder list (e.g. `{α : Type} [BEq α] (list : List α)`, `{C : Type} [CharLike C] (c : C)`, `{S C : Type} [StringLike S C] [CharLike C] (s : S)`, or dependent proof preconditions). When placed on a heading or section with `lean-kind`, propagates to descendant non-manual `<dfn>`s of the same kind. |
| `lean-context-params="<sig>"` | `data-lean-context-params` *(public)* | `<dfn>`, `<div algorithm>`, `<p>`, `<section>`, `<h2>`–`<h6>` | Contextual/oracle parameters (e.g. `(uts : UTS46Oracle)`, `(base : Option URLRecord)`) automatically propagated through dependent grammar rules and algorithms. |
| `lean-ret="<LeanType>"` | `data-lean-ret` *(public)* | `<dfn>`, `<div algorithm>`, `<p>` | Explicit Lean return type (including dependent types such as `if flag then NonEmptyT else RefinedT`). For `option`, `parse`, and `state-machine` effects, specifies the success payload type `α`. For `except` (e.g. throwing setters), specifies `Except E α`. |
| `lean-effect="<eff>"` | `data-lean-effect` *(public)* | `<dfn>`, `<div algorithm>`, `<p>`, `<section>`, `<h2>`–`<h6>` | Execution convention: `pure` (default), `option` (`Option α`), `except` (`Except E α`, with `E` inferred from `throw <type-ref>`), `parse` (`ParseM Err α` / `ParseOutcome Err α`, with `Err` inferred from referenced error enum constructors or transitively from called parsers), `state-machine` (`StepM St Err Env`, with `Err` inferred from error enum constructors or callees), `mut-pos` (in-out `Nat` position returning `α × Nat`, or `Nat` for void), `mut-self` (mutates and returns first/receiver parameter), `mut-queue` (invokes a `QueueConsumer` returning `(out, err?, remQueue)` with progress proof). |
| `lean-deriving="<classes>"` | *(internal `bs-lean-deriving`)* | `<dfn>`, `<table>`, `<dl>` | Comma-separated Lean `deriving` list for generated `inductive` / `structure` declarations (default: `DecidableEq, Repr`, plus `Inhabited` when all struct fields have defaults). |

### 3.3 Structural Attributes for Enums, Tables, Structs, Grammars, Loops, and State Machines

| Author Attribute | Reflected HTML Attribute | Valid Elements | Semantics |
| --- | --- | --- | --- |
| `lean-ctor="<Ctor>"` | `data-lean-ctor` *(public)* | `<dfn>`, `<tr>`, `<dt>`, `<p>` | Explicit Lean constructor name inside an `enum`, `sum`, `set-family`, or state-machine state `<dfn>` (default: lowerCamelCase of `<dfn>` text, stripping trailing shared words for `sum` variants and trailing `state` for state-machine `<dt><dfn>`s). |
| `lean-spec-name-fn="<name>"` | *(internal `bs-lean-spec-name-fn`)* | `<table>`, `<dl>`, `<ul>`, `<dfn>` | When set on an `enum`, emits `<Enum>.<name> : <Enum> → String` returning each constructor's original `<dfn>` text. |
| `lean-elem-fn="<name>"` | `data-lean-elem-fn` *(public)* | `<dfn>`, `<p>`, `<div algorithm>` | On an elementwise sequence transform (e.g. char-wise mapping over a `String`), also emits the element-level helper `<name> : Elem → Elem` and records its qualified name (`<Namespace>.<name>`) in the manifest. |
| `lean-state-type="<Type>"` | *(internal `bs-lean-state-type`)* | `<div algorithm>`, `<dl>`, `<ol>`, `<li>`, `<hN>` | Declares a `state-machine`'s state enum name (propagated as derived `data-lean-member-of` to `<dt><dfn>` state definitions) or an associated handler state struct. A state machine's local-environment struct name is derived deterministically from `state_type` (`<Prefix>Env` when `state_type` ends with `State` and `len(state_type) > 5`, otherwise `<state_type>Env`), the state variable is inferred from `switching on <var>...</var>`, state constructor names from `<dt><dfn>` text, and state ranks from the visible `Termination:` note. |
| `lean-injectable="<#id:param:Type[:wrapperName]>"` | *(internal `bs-lean-injectable`)* | `<div algorithm>`, `<dfn>` | Emits a dependency-injected variant (`<wrapperName>` or `<name>With`) taking `(<param> : <Type>)` in place of calls to `<#id>`, plus the default `<name>` passing `<#id>`. |
| `lean-list-helper="<name>"` | `data-lean-list-helper` *(public)* | `<dfn>`, `<p>`, `<div algorithm>` | Emits both a `List Char` helper `<name>` and the `String` wrapper calling it on `s.toList`. |

### 3.4 Prose and DOM Inferences (Derived Automatically)

Instead of requiring redundant authoring attributes, Bikeshed and `bikeshed2lean` derive the following structural metadata directly from standard Bikeshed markup and prose:

- **Module (`data-lean-module`):** Derived as `<Lean-Namespace>.Generated` on generated definitions (omitted on `lean-manual`).
- **Struct fields (`data-lean-field`, `data-lean-member-of`):** Derived from `<dfn for="<struct>">` in possessive (`A <a>Struct</a>'s <dfn>field</dfn> ...`) or `has a/an [associated]` field paragraphs and `<dl lean-kind="struct">` `<dt><dfn>` entries; field defaults are inferred from `It is initially ...` / `, initially ...` prose (emitting `<RefinedType>.empty` for imported refined string types and `⟨"", by decide⟩` for local refined string types).
- **Set-family membership (`data-lean-member-of`):** Derived from `is a(n) <a>set-family</a>` prose referencing a local `lean-kind="set-family"` declaration.
- **Qualified manual constructors (`data-lean-member-of`):** Derived from the parent segment of `lean-manual="Ns.Parent.ctor"` whenever `lean-ctor` is present.
- **State-machine states (`data-lean-kind="enum"`, `data-lean-member-of`, `data-lean-ctor`) and environment struct:** Derived for `<dt><dfn>` elements inside a `state-machine` `<dl>` by stripping trailing `state` from `<dfn>` text; the environment struct name is derived from `state_type` (`<Prefix>Env` when `state_type` ends with `State` and has length `> 5`, else `<state_type>Env`), the switched state variable is inferred from `switching on <var>...</var>`, and state ranks come solely from the visible `Termination:` note.
- **Lookup tables:** Key/value columns and `<dfn>` anchors are inferred from `<th><a>...</a></th>` header links, key/value Lean types from the linked `<dfn>` sentences and cell literals, and non-`Option` fallbacks from `for any other ... is <val>` / `otherwise ... is <val>` prose.
- **Grammar piece-count measures:** Paragraphs matching `The <dfn>...</dfn> of a(n) <grammar-ref> is the number of <grammar-ref> ... [plus K]` are auto-detected, synthesizing `(measure : Nat)` on every subject grammar rule and recording additive `plus K` weights.
- **Aliases and argument order:** `lean-kind="alias"` resolves its target from `(and conversely, ...)` parentheticals (preceding `<dfn>`), negated sibling `Bool` predicates (preceding `<dfn>`), or the first non-type/non-field `<a>` in the sentence, and infers argument permutations from `<var>` ordering in `conversely` and `synonym for` clauses.
- **Error types:** `lean-effect="parse"` and `state-machine` algorithms infer their error enum type from referenced error enum constructors (excluding state-machine state enums) and propagate it transitively across parser calls (failing closed on conflicting error types); `lean-effect="except"` infers its error type from `throw <type-ref>`.
- **Refined bases and wrapper types:** `lean-refined-type` infers its base type from the predicate's parameter signature; manual `lean-kind="type"` wrappers infer `refined_base` from `is a(n) [non-empty] <refined-type-ref>` prose.
- **Tier 2 optional attribute inferences (all 19 input attributes remain optional overrides; explicit attributes always take precedence):**
  - **`lean-kind`:** Shared pure-DOM helpers (`inferContainerKind` and `inferDfnKind` in `bikeshed/lean.py`) infer `state-machine` vs `algorithm` on `<div algorithm>`, `lookup-table` vs `enum` on `<table>`, `struct` vs `enum` on `<dl>`, `enum` on `<ul>`, and `struct`, `sum`, `set-family`, `unit`, `lookup-table`, `alias`, `algorithm`, `const`, `set`, or `predicate` on non-manual, non-field `<dfn>`s (`lean-kind="grammar"` and `lean-manual` kinds remain explicit).
  - **`lean-value-type`:** Defaults to `<Lean-Namespace>.<RefinedType>` in Bikeshed whenever `lean-refined-type` is present without `lean-value-type`, and infers `Option <T>` in `bikeshed2lean` for `lean-ctor` constructors whose prose matches `optionally with a(n) <type-ref>`.
  - **`lean-state-type`:** For non-`state-machine` algorithms, inferred from a local `<dl>` struct following a heading-hosted `<hN dfn algorithm>` before its `<ol>`, or from bare (non-possessive) references to fields of a unique local struct inside the algorithm's `<ol>`.
  - **`lean-params`:** Inferred from `<type-ref> <var>`, `<Container> of <Elem> <var>` (refs or plain text via `by_text` with English singularization), plain-text type phrases, `<var>` nested inside `<dfn>`, `<var>`-name matching against concrete registered types (excluding struct fields), Web IDL setter slot references (`this`'s `<slot>` + `the given value`), and pre-/post-`<dfn>` or disjunctive subjects on `<var>`-less declarative predicates and algorithms.
    (Polymorphic `{...}` binders and deliberate type overrides remain explicit.)
  - **`lean-effect`:** Fixpoint inference over parsed algorithm statements (including single-sentence imperative wrappers): `except` (`throw`), `parse` (error-enum constructor or transitive `parse` callee), `option` (`return failure` or transitive `option` callee), `mut-pos` (advances last `Nat` parameter or calls `mut-pos` passing an unshadowed `Nat` parameter), `mut-self` (mutates first parameter without returning a separate value, or calls `mut-self` on it), else `pure`.
    (`mut-queue` remains explicit.)
  - **`lean-ret`:** Fixpoint inference from `predicate` (`Bool`), header prose (`They return [failure|null or] ...`, `a tuple of <T1> and <T2>`, disjunctive variants sharing a `sum` or dotted-`const` parent type, `if these steps return true`, `To check if ...`, `into a(n) <type>`, single-sentence callee delegation), state-machine callers (`<Struct> × List <Err>`), uniform `<ol>` `Return` statements, and `mut-self` / `mut-pos` / mutating-`except` defaults, guarded against unbound polymorphic type variables.
    (Refined return-type upgrades such as `ASCIIString` / `IsomorphicString` remain explicit.)
  - **`lean-context-params`:** Whole-spec fixpoint propagation across ALL algorithms, state machines, setters, and grammar rules from the origin declaration (e.g. a single manual oracle helper), plus automatic discovery of optional `Option <Struct>` context parameters on grammar rules from `requires a non-null <ref>`, `when a non-null <ref> is given`, `switching on <ref>`, and `if <ref> has ...`, ordered deterministically by declaration origin line.

### 3.5 Allowed `lean-kind` Values

1. `type` — Type declaration (typically paired with `lean-manual` for primitive types, non-empty wrappers, or custom sum types).
2. `const` — Named literal constant compiled from prose (`The <dfn>X</dfn> is "<code>...</code>".`).
3. `set` — Concrete (`Char` / `UInt8`) or polymorphic (`{C : Type} [CharLike C] (c : C)`) membership predicate compiled from `U+XXXX` / `0xHH` literals, inclusive ranges, `greater than`, `not`, `excluding`, and references to other `set` predicates.
   Polymorphic `CharLike` sets compare single code points via `CharLike.toNat c == 0xXXXX` so literals outside Lean `Char`'s scalar range never clamp via `Char.ofNat`.
4. `set-family` — Groups `set` definitions whose prose says `is a(n) <a>Family</a>` into `inductive <Family>` plus `<Family>.contains : <Family> → <ElemType> → Bool` (where `<ElemType>` defaults to `Char` or respects `lean-type`, e.g. `Char` or `UInt8`).
5. `predicate` — General boolean predicate on a value, string, list, or struct compiled from a single sentence, `<ul>` conjunction/disjunction, or `<ol>` steps.
6. `enum` — `inductive` enum generated from `<dfn>` entries in a `<dl>`, `<ul>`, `<table>`, or state-machine `<dl class=switch>`, optionally emitting `<Enum>.<specNameFn>`.
7. `sum` — Prose tagged-union definition (`A <dfn lean-kind="sum">S</dfn> is either an <dfn for="S">...</dfn> (...) or a list of ...`) compiled into `inductive <S>`, `Inhabited`, per-variant `<S>.is<Ctor> : <S> → Bool` discriminators, `@[simp]` constructor-specific lemmas (`<S>.is<Ctor>_<ctor2>`), and 2-variant complement simp lemmas.
   Sibling variant `<dfn for="...">` definitions are normalized automatically with `data-lean-kind="sum"`, `data-lean-member-of`, and `data-lean-ctor` (deriving constructor names by stripping redundant trailing words shared with the sum type).
8. `lookup-table` — Compiles a multi-column `<table>` into a key-membership predicate and/or key-to-value lookup function (supporting both plain and refined key types), inferring columns, symbols, types, and fallbacks from `<th><a>` links, prose, and cells.
9. `struct` — Compiles a struct `<dfn>` (or `<dl lean-kind="struct" lean-name="...">` container with shared or individual `<dd>` field descriptions) and its `<dfn for="<struct>">` fields into a Lean `structure` with field types and initial defaults parsed from prose.
   Opted-in `.invariant` blocks referencing a struct compile into `<Struct>.Invariant (u : <Struct>) : Prop`.
   Algorithms carrying `lean-state-type="<Struct>"` (or taking a local struct parameter) support bare field reads, multi-target `Set`, and `Increase`/`Decrease` on that state struct.
10. `unit` — Escaped/composite token definition (e.g. `<cp> followed by two <pred>` or `<set-pred> and <escaped-unit>`) compiled via generic `Bikeshed2Lean` token-sequence matchers.
11. `grammar` — Declarative writing-grammar rule (`<p>` + optional `<ul>` / `<dl class=switch>` / trailing `<p>`) compiled into a Lean `Prop`, ordered topologically with automatic `lean-context-params` propagation and auto-detected piece-count measure parameters.
12. `algorithm` — Imperative or declarative single-sentence algorithm compiled into a total Lean `def` (with loop termination proofs, Lean 4.36 reserved-keyword escaping on `<var>` binders, `Int`-typed subtraction when compared with `< 0` or annotated `lean-type="Int"`, reversed `Return <expr> if <cond>` conditionals, optional `Option` parameter `is given`/`is not given` tests, `new <struct>` record initialization, branch-refined `if h : ...` narrowing, flow-sensitive sum-type narrowing with `False.elim` on impossible arms, leading `Assert:` proof parameters with automatic `mut-self` preservation lemmas, and fail-closed mid-algorithm `Assert:` `have` proofs).
13. `state-machine` — Imperative algorithm containing a `<dl class=switch>` state machine (including multiple `<dt>`s sharing one `<dd>`) compiled into per-state `StepM` handlers, `StateStepProgress` / `StateStepProgressInv` lemmas via `spec_advances`, and either `Bikeshed2Lean.runStateMachine` or (when the primary struct carries `.Invariant` or the machine has `<ol>` / `<dd>` `Assert:` steps) state-indexed `StepM` handlers with SSA `env` tracking, `<driver>_stateAssert`, `<driver>_inv`, `<driver>_initPre`, `<driver>_InvBundle`, `<driver>With` via `Bikeshed2Lean.runStateMachineInv`, and `<fn>With` signatures on in-spec callers.
14. `alias` — Synonym, converse, or negation wrapper referencing another `<dfn>` inferred from prose.

Note on `return failure` vs enum constructors: in algorithms with `lean-effect="option"`, `return failure` compiles to `none`; in `lean-effect="parse"` or `state-machine`, it compiles to `MonadParse.fail`; in `lean-effect="pure"` returning a singleton enum type (such as `Singleton`), it resolves to the enum constructor (e.g. `Infra.Singleton.failure`).

---

## 4. Bikeshed Integration & `data-lean-*` HTML Emission

Changes to the patched Bikeshed fork stay minimal and modular:

1. **`bikeshed/h/parser/html.py` & `bikeshed/h/parser/blocks.py`**: Add all 19 `lean` / `lean-*` input shortcuts (plus `data-lean` and the 6 internal `data-lean-*` spellings) to `ATTR_SHORTCUTS` mapping them into internal `bs-lean` / `bs-lean-*` slots (`Element.rareBs`), and register the `Invariant:` markdown block shorthand (emitting `<p class="invariant">` / `<div class="invariant">` while leaving `<assert>` / `Assert:` untouched).
2. **`bikeshed/metadata/keys.py` & `bikeshed/metadata/manager.py`**: Register the 2 `Lean-*` metadata keys (`Lean-Namespace`, `Lean-Import`) plus `Invariant Class` (default `invariant`).
3. **`bikeshed/stylescript/invariant.css` & `bikeshed/stylescript/manager.py`**: Provide `JCManager.addInvariant()` and conditional `style-invariant` CSS emitted only when the document contains an `.invariant` block.
4. **`bikeshed/lean.py`** (new self-contained module — single source of truth for Lean metadata normalization):
   - Validates `Lean-*` metadata values, rejects unknown `lean-*` / `data-lean-*` / `bs-lean-*` attributes and author-written derived-only `data-lean-{module,member-of,field}` attributes with `m.die(..., el=el)`, and checks `lean-kind`, `lean-effect`, Lean identifier syntax, and conflicting `lean-manual` + `lean-ignore`.
   - Emits `<meta name="lean-module">` and `<meta name="lean-namespace">` into `<head>` when configured.
   - Walks the document in order, tracking both element-ancestor scopes (`<section lean>`, `<div lean>`, `<table lean-kind="enum">`, `<dl lean-kind="enum">`, `<ul lean-kind="enum">`, `<dl lean-kind="struct">`, etc.) and flat heading scopes (`<h2 lean>`–`<h6 lean>`, or any heading carrying another non-ignore `lean-*` attribute, respecting `<hN lean-ignore>` subsections), processing each `<dfn>` individually without clobbering child overrides, inferring `data-lean-kind` via shared `inferContainerKind` / `inferDfnKind` helpers and `data-lean-value-type` from `lean-refined-type` when omitted, auto-deriving `data-lean-field` and `data-lean-member-of` on paragraph-style and `<dl>` struct fields, `set-family` members, qualified `lean-manual` constructors, `lean-kind="sum"` sibling variant `<dfn for="...">` elements, and state-machine `<dt><dfn>` elements (`data-lean-kind="enum"` + `data-lean-member-of` + `data-lean-ctor` + `data-lean-name`), and supporting anonymous `<div algorithm lean-name="...">`.
   - Reflects **only `PUBLIC_DATA_LEAN_ATTRS`** (the 15 public `data-lean-*` attributes: 12 input + 3 derived-only) onto opted-in `<dfn>`s and anonymous `<div algorithm>`s (never emitting `data-lean=""`, `data-lean-ignore`, `data-lean-manual`, or any other internal attribute).
     For `lean-manual="<Target>"`, `data-lean-name` equals `<Target>` verbatim (never prefixed with `Lean-Namespace`) and `data-lean-module` is omitted.
   - Provides `extractDataLeanAttrs(el)` returning only `PUBLIC_DATA_LEAN_ATTRS` present in `el.attrs`, shared directly by `bikeshed2lean` so HTML `data-lean-*` attributes and JSON manifest `data_lean_attrs` cannot drift.
5. **`bikeshed/cleanup.py` & `bikeshed/Spec.py`**:
   - Call `lean.processLean(self)` inside `processDocument()` right after `dfns.annotateDfns(self)` and before `cleanup.cleanupHTML(self)`, and inject conditional `invariant.css` via `addInvariantStyles(self)` when `.invariant` elements are present.
   - In `cleanup.cleanupHTML(doc)`, strip any `data-lean*` attributes from non-`<dfn>` elements (other than anonymous opted-in `<div data-algorithm>` hosts) and strip any `data-lean*` attribute not in `PUBLIC_DATA_LEAN_ATTRS`, while keeping all `bs-lean*` attributes intact in `Element.rareBs` for in-memory consumers.

---

## 5. Cross-Spec Resolution & JSON Symbol Manifest Schema

Compiling a spec writes both `<output>.lean` and `<manifest-out>.json` (schema version `1`).
Downstream specs pass `--import-manifest <path>` (repeatable) to `bikeshed2lean.py`.

### 5.1 Canonical Anchor Key Resolution

Every Bikeshed `<dfn>` has a canonical key `(spec, id)` where `spec` is the lowercased `Shortname` and `id` is the final deduplicated HTML `id` attribute.
When resolving an `<a>` link in a downstream spec:

1. If `href` starts with `#`, resolve `(current_spec, href[1:])` against local symbols.
2. If `href` is an external URL `<base>#<frag>`, determine `spec` from `doc.extraJC` ref-hint map (`refsJSON[href].spec`, populated by `bikeshed/links.py` for every resolved autolink without modifying non-Lean HTML) or by matching `<base>` against any imported manifest's `base_urls` (`ED`, `TR`, `canonicalURL`, or `spec-data` `current_url`/`snapshot_url`), then resolve `(spec, frag)` against imported manifests (both generated and hand-authored `*.lean-manifest.json` files).
3. Both primary `id` and Bikeshed `oldids` are indexed in each manifest.
4. If an `<a>` inside an opted-in normative construct does not resolve to any local symbol or imported manifest symbol (and is not a bibliographic reference or ignored link), the compiler raises a fail-closed `CompileError` with file path and source line number.

### 5.2 Manifest JSON Format

```json
{
  "schema_version": 1,
  "spec": "infra",
  "base_urls": ["https://infra.spec.whatwg.org/"],
  "module": "Infra.Generated",
  "namespace": "Infra",
  "imports": ["Bikeshed2Lean", "Infra.Manual"],
  "symbols": {
    "ascii-digit": {
      "spec": "infra",
      "id": "ascii-digit",
      "old_ids": [],
      "link_texts": ["ASCII digit"],
      "dfn_type": "dfn",
      "dfn_for": [],
      "lean_name": "Infra.isASCIIDigit",
      "local_name": "isASCIIDigit",
      "module": "Infra.Generated",
      "kind": "set",
      "type": "Char → Bool",
      "params": [{"name": "c", "type": "Char"}],
      "return_type": "Bool",
      "effect": "pure",
      "error_type": null,
      "manual": null,
      "member_of": null,
      "ctor": null,
      "elem_fn": null,
      "list_helper": null,
      "fields": null,
      "ctors": null,
      "context_params": [],
      "data_lean_attrs": {
        "data-lean-kind": "set",
        "data-lean-module": "Infra.Generated",
        "data-lean-name": "Infra.isASCIIDigit"
      }
    }
  }
}
```

Key invariants:

- Every symbol's `data_lean_attrs` is produced by `bikeshed.lean.extractDataLeanAttrs(el)`, guaranteeing exact 1-to-1 parity with HTML output.
- Struct symbols populate `fields: [{spec_id, name, lean_name, type, default}]` and optional `invariant_fn` (`<Struct>.Invariant`) so downstream specs resolve `<a for=url>scheme</a>` to `.scheme` with its Lean type purely from the manifest.
- Enum, sum, and set-family symbols populate `ctors: [{spec_id, text, ctor, pred?, payload_type?, is_list?}]`, and each constructor's own `<dfn>` anchor is also recorded with `member_of` and `ctor`.
- Lookup-table symbols record both the membership predicate and the lookup function under their respective `<dfn>` anchor IDs.
- Hand-authored external `*.lean-manifest.json` files (for specs not compiled by `bikeshed2lean`) may omit per-symbol `"spec"` (defaults to top-level `"spec"`), omit per-symbol `"id"` (defaults to the symbol map key), and supply `"params"` as either a list of `ParamSpec` dicts or a Lean binder string (e.g. `"(input : String)"`).
- Polymorphic `[StringLike S C]` / `[CharLike C]` operations dispatch directly on refined string types (wrapping narrowed variables as `⟨x, h⟩`, unwrapping wrapper structs via `.val`, and adapting `Char` literals/variables to `(CharLike.ofChar ...)` for non-`String` targets), eliminating per-type overload tables.
- Top-level `"pred_deps"` maps compiled predicate qualified names to their direct predicate dependencies so downstream specs can unfold cross-spec predicates automatically in closed `set-family` inclusion and refinement proofs.
- Calling conventions (`params`, `return_type`, `value_type`, `refined_type`, `refined_base`, `effect`, `error_type`, `context_params`, qualified `elem_fn`, qualified `list_helper`) are recorded so callers in downstream specs automatically infer value types from refinement predicates, instantiate polymorphic `StringLike`/`CharLike` return types, pass context parameters, lift `ParseM` / `StepM` calls, invoke element-level helpers on single `Char`/`UInt8` values, or destructure `mut-pos` / `mut-self` / `mut-queue` returns.

---

## 6. `Bikeshed2Lean` Lake Package (`lean/`)

Toolchain: `leanprover/lean4:v4.36.0`.
Zero Infra or URL identifiers appear anywhere in `Bikeshed2Lean`.

### 6.1 Module Layout

- `Bikeshed2Lean.lean` — Top-level re-export of `Bikeshed2Lean.Loop`, `Bikeshed2Lean.Parse`, `Bikeshed2Lean.StateMachine`, and `Bikeshed2Lean.Text`.
- `Bikeshed2Lean/Text.lean` — Spec-agnostic polymorphic character and string sequence typeclasses:
  - `class CharLike (C : Type) extends BEq C, Inhabited C` (`toNat`, `ofNat`, `ofChar`)
  - `class StringLike (S : Type) (C : outParam Type) extends BEq S, Inhabited S` (`toChars`, `ofChars`, `empty`, `push`, `prepend`, `intercalate`)
  - Native instances `CharLike Char` and `StringLike String Char` with `@[simp]` projection lemmas (`CharLike.toNat_char`, `ofNat_char`, `ofChar_char`, `StringLike.toChars_string`, `ofChars_string`, `empty_string`, `push_string`, `prepend_string`, `intercalate_string`) and `UInt8`/`Char` bridge lemmas (`char_ofNat_uint8_toNat`, `uint8_le_iff_toNat`) so downstream proofs and generated refinement proofs simplify directly without wrapper overhead.
- `Bikeshed2Lean/Loop.lean` — Structured loop control flow, progress-carrying consumers, and generic sequence/radix helpers:
  - `LoopStep (σ ρ : Type)` (`next`, `stop`, `ret`), `forEachLoop`, `forEachSkipLoop`, and `forEachLoopM`
  - `QueueConsumer (α β γ : Type)` (`run : List α → List β × Option γ × List α` + `progress : ∀ xs, (run xs).2.2.length ≤ xs.length ∧ ((run xs).2.1.isSome → (run xs).2.2.length < xs.length)`)
  - `collectWhile {α : Type} (p : α → Bool) (xs : List α) (pos : Nat) : List α × Nat` with proven progress and stop lemmas (`collectWhile_ge`, `collectWhile_gt_of_pred`, `collectWhile_stop`, `collectWhile_le_len`) so splitter `while` loops discharge termination inline without fuel
  - `firstDiffIndex {α : Type} [BEq α] (a b : List α) : Nat`
  - Polymorphic sequence helpers (fully parameterized over triggers/predicates/replacements): `swapAt`, `replaceAt` (+ `mem_replaceAt`), `all_drop`, `splitFirst`, `splitLast`, `dropWhile`, `dropWhileEnd`, `trimList`, `hasLeadingOrTrailing`, `stripLeading`, `stripLeadingChar`, `collapseRuns`, `replacePair`, `startsWithTwo`, `appendOption` (polymorphic over `[Append α]`, with `appendOption_none`), `appendOptionStr`, `appendOptionChar`, `hasTwoFollowing`, `hasPairMatching`, `hasFollowingPairViolation`, `matchesEscapedUnits`
  - Generic base-`2..16` radix helpers: `decDigitVal`, `hexDigitVal`, `hexByteVal`, `upperHexDigitChar`, `lowerHexDigitChar`, `isRadixDigit`, `parseRadixNat`, `isShortestRadixInRange`, `isRadixInRange`, `natToDecList`, `natToLowerHex`, plus pure `Char.toNat ≤ 0x7F` digit/hex bounds (`upperHexDigitChar_toNat_le`, `lowerHexDigitChar_toNat_le`, `natToLowerHexAux_toNat_le`, `natToDecList_toNat_le`)
- `Bikeshed2Lean/Parse.lean` — Generic pointer-based parser monad parameterized by error type `Err`:
  - `ParseOutcome (Err α : Type)` (`value : Option α`, `errors : List Err`)
  - `ParseState (Err : Type)` (`input : List Char`, `pointer : Int := 0`, `errors : List Err := []`)
  - `class MonadParse (Err : outParam Type) (m : Type → Type)` (`recordError`, `fail`, `getParseState`, `modifyParseState`)
  - `ParseM (Err : Type) := ExceptT Unit (StateM (ParseState Err))` and `runParseM`
  - Polymorphic pointer operations: `currentChar`, `remaining`, `fromPointer`, `increasePointer`, `decreasePointer`, `startOver`, `recordErrors`, `warnIf`
- `Bikeshed2Lean/StateMachine.lean` — Generic well-founded state-machine execution and Hoare-logic termination tactics parameterized by `(St Err Env : Type)`:
  - `StepExit` (`done`, `fail`)
  - `StateMachineState (St Err Env : Type)` (`state : St`, `env : Env`, `input : List Char := []`, `pointer : Int := 0`, `errors : List Err := []`)
  - `StepM (St Err Env : Type) := ExceptT StepExit (StateM (StateMachineState St Err Env))` with `MonadParse Err (StepM St Err Env)`
  - `StateMachineResult (Err Env : Type)` (`succeeded : Bool`, `env : Env`, `errors : List Err`)
  - Primitives: `finish`, `getMachineState`, `getState`, `setState`, `getEnv`, `setEnv`, `modifyEnv`, `forEachStepM`
  - `StepProgress`, `StateStepProgress`, and `runStateMachine` (well-founded `Prod.Lex` recursion, zero fuel, zero fallback branch)
  - Invariant-carrying state-indexed driver: `StateStepProgressInv`, `StepProgressInv`, `InvWitness`, `runStateMachineInv`, and `runStateMachineInv_post`, plus `StepM.run_*` operational reduction lemmas (`run_pure`, `run_bind`, `run_dite`, `run_ite`, `run_setState`, `run_setEnv`, `run_currentChar`, `run_decreasePointer`, `run_recordError`, `run_finish`, etc.)
  - Compositional lemmas (`PreservesStatePtr`, `PreservesInputState`, `StrictlyBelow`, `AdvancesFrom`, `AdvancesAtMost`) for every primitive, `bind`, `ite`, `dite`, and `forEachStepM`
  - Tactics: `spec_preserves_ptr`, `spec_preserves_state`, `spec_strictly_below`, `spec_advances` (supporting `dite`, `have`/`let` join points, and `contradiction`)

---

## 7. Compiler Pipeline & Fail-Closed Diagnostics (`b2l` / `bikeshed2lean`)

### 7.1 Packaging & CLI Interface

`bikeshed2lean` is packaged via PEP 621 `pyproject.toml` (`setuptools`) exposing the `bikeshed2lean` console script (`b2l.cli:main`) alongside the thin executable wrapper `./bikeshed2lean.py`.
The standard development workflow installs both a Bikeshed checkout with the Lean patch applied and `bikeshed2lean` into a project virtual environment:

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install --config-settings editable_mode=compat -e /path/to/patched-bikeshed -e .
```

CLI invocation:

```text
bikeshed2lean
  --input <spec.bs>                          (required)
  --output <Generated.lean>                  (required)
  --manifest-out <spec.lean-manifest.json>   (optional; writes symbol manifest)
  --import-manifest <upstream.json>          (repeatable; loads upstream manifests)
  --check                                    (check mode: exit 1 with unified diff on drift of output or manifest)
  --bikeshed-dir <path>                      (optional; overrides active environment with a local patched Bikeshed checkout)
  --text-macro "KEY VALUE"                   (repeatable; passes extra Bikeshed Text Macro definitions)
```

Before importing `bikeshed`, `b2l/cli.py` resolves the patched Bikeshed package in three steps:

1. If `--bikeshed-dir` is explicitly provided, validate that `<dir>/bikeshed/lean.py` exists and prepend `<dir>` to `sys.path`.
2. Otherwise inspect `importlib.util.find_spec("bikeshed")`: if the active Python environment already provides patched `bikeshed` (containing `lean.py`), import it directly with zero `sys.path` mutation.
3. Else if `spec is None` and a sibling `../bikeshed/bikeshed/lean.py` checkout happens to exist relative to the package root, prepend it as an uninstalled-checkout fallback; otherwise print a clear diagnostic to `stderr` recommending `pip install -e /path/to/patched-bikeshed -e .` (or `--bikeshed-dir`) and exit `1`.

### 7.2 Compilation Pipeline

1. Load all `--import-manifest` JSON files into a `SymbolRegistry`.
2. Instantiate `bikeshed.Spec(...)`, run `assembleDocument()` + `processDocument()`, and fail closed if Bikeshed reports fatal errors.
3. Extract `Lean-*` metadata:
   `Lean-Namespace` (deriving default module `<Namespace>.Generated`) and explicit `Lean-Import`s (with implicit `Bikeshed2Lean` prepended, optional sibling `<Namespace>.Manual` auto-detected beside `--output`, and imports deduplicated).
   There is no global `error_type` metadata key; error types are inferred per algorithm from referenced error enum constructors, transitive parser calls, or `throw <type-ref>`.
4. Walk `<main>` (or `<body>`) tracking opted-in scopes (`<section lean>`, `<hN lean>`, individual opted-in elements, and `lean-ignore` overrides).
5. **Pass 1 (Discovery & Signatures):** Collect all opted-in definitions (`type`, `const`, `set`, `set-family`, `enum`, `lookup-table`, `struct`, `unit`, `predicate`, `grammar`, `algorithm`, `state-machine`, `alias`), build their canonical symbol signatures, and register them in `SymbolRegistry` so forward references within a spec resolve cleanly.
6. **Pass 2 (Compilation & Code Generation):**
   - Compile each construct in dependency/document order using Bikeshed's native `Element` DOM (`.children`, `.attrs`, `.rareBs`, `.classes`, `.lineNumber`, `h.*`).
   - When a call to a `lean-manual` combinator omits trailing defaulted non-proof explicit parameters whose defaults reference locally compiled (non-manual) symbols (and no earlier parameter names), emit those defaults at the call site so `Manual.lean` stays decoupled from `Generated.lean` and topological ordering places local hooks before their callers.
   - Escape Lean 4.36 reserved keywords (`from`, `end`, `match`, `where`, `in`, `do`, `let`, `if`, `then`, `else`, `return`, `type`, `structure`, `inductive`, `def`, `fun`, `by`, `with`, `open`, `namespace`, `import`, `section`, `variable`, `have`, `show`, `set`, `for`, `partial`, `private`, `protected`, `class`, `instance`, `abbrev`, `theorem`, `lemma`, `axiom`, `opaque`) automatically in generated binder/variable names (appending `_`).
   - Emit `Generated.lean` (header comment, `import Bikeshed2Lean` + explicit `Lean-Import`s + optional sibling `<Namespace>.Manual` import, `namespace`, implicit `open Bikeshed2Lean`, topologically ordered definitions + doc comments with source file and line numbers, `end <namespace>`).
   - Emit `<manifest-out>.json` if requested, reading `data_lean_attrs` via `bikeshed.lean.extractDataLeanAttrs`.
7. **Fail-Closed Rule:** Any unrecognized normative element, prose statement, expression, condition, grammar clause, unresolved `<a>` link, or missing loop termination measure inside an opted-in scope raises `CompileError` citing `<filename>:<line>: <diagnostic>`.
8. **`--check` Mode:** Compare generated Lean (and manifest JSON if `--manifest-out` is passed) against existing files on disk; print unified diffs and exit `1` on any mismatch without modifying disk.

---

## 8. Verification & Synthetic Test Plan

1. **Bikeshed Unit Tests (`tests/unit/test_lean.py` in the patched Bikeshed fork):**
   - `Lean-*` metadata parsing and `<meta>` emission
   - `lean` / `lean-*` shortcut canonicalization to `data-lean-*`
   - Section, heading, heading-hosted `<hN dfn>` / `<hN dfn algorithm>`, `<dl lean-kind="struct">` field normalization, multi-`<dfn>` `<p>`, anonymous `<div algorithm>`, optional bare `lean` (with `<table>`/`<dl>`/`<ul>` enum propagation), and `lean-ignore` inheritance onto `<dfn>` / `<div>`
   - `lean-manual` verbatim `data-lean-name` (no spurious namespace prefix)
   - Validation errors on unknown raw `lean-*` attributes (including all 19 removed Tier 1 + `lean-module` attributes, removed `lean-env-type` / `data-lean-env-type`, and previously removed `lean-pred` / `lean-ret-wrap` / `lean-termination`), author-written derived-only `data-lean-{module,member-of,field}` attributes, unknown `data-lean-*` attributes, invalid `lean-kind` / `lean-effect`, and malformed Lean identifiers
   - `lean-value-type` / `lean-refined-type` validation, heading-scoped `lean-params` inheritance, `lean-kind="sum"` sibling variant normalization, auto-derived `data-lean-{module,member-of,field}` on struct fields / `set-family` members / state-machine `<dt><dfn>`s / qualified `lean-manual` constructors, exact 15-public (12 input + 3 derived-only) vs 7-internal HTML reflection boundaries (preserving public attrs on `h2..h6[data-dfn-type]` while stripping non-dfn headings), and `.invariant` / `Invariant Class` / `Invariant:` conditional CSS emission (leaving `<assert>` / `Assert:` untouched)
2. **Compiler Synthetic & Golden Tests (`tests/`):**
   - Purely synthetic mini-specs (zero Infra/Encoding/URL terminology) exercising every `lean-kind`: `type` (including list-backed type aliases with `lean-type="List"` and manual wrappers inferring `refined_base`), `const`, `set`, `set-family` (both `Char` and `UInt8`, inferred via `is a(n) <set-family>`), `predicate` (including non-`Char` disjunctive predicates and mixed constant/predicate `is [not] A or B`), `enum` (`<dl>`, `<ul>`, and `<table>` + `lean-spec-name-fn`), `sum` (with sibling variant `<dfn for="...">`, `@[simp]` constructor lemmas, and flow-sensitive `match` narrowing), `lookup-table` (inferring columns, `<dfn>` links, plain/refined key types, `Option` nullability, and prose fallbacks), `struct` (`<p>` and `<dl lean-kind="struct">` + derived `data-lean-field` + `.invariant` + bare state-field reads/writes), `unit`, `grammar` (with context params, auto-detected piece-count measure `(measure : Nat)` + `plus K` weights, `<dl class=switch>`, negative lookaheads), `algorithm` (`pure`, `option`, `except`, `parse` with direct and transitive error-type inference, `mut-pos`, `mut-self` + auto preservation lemmas, `mut-queue`, heading-hosted `<hN dfn algorithm>`, bitwise/modulo ops `|`/`&`/`<<`/`>>`/`%`, dynamic inclusive ranges, consecutive byte literals, byte base-10 sequences, imperative & multi-var value-producing `<dl class=switch>`, `Option` `none` unwrapping, polymorphic inductive/variant `match`, tuple state threading & write-back, `(default « »)` + trailing local-default emission for `lean-manual` combinators, `String ↔ List Char` coercions across list-backed aliases, `while` loops with `Termination:` notes (decreasing `Nat`/`Int` variables, `N − v`, linked `<var>seq</var>'s <a>length</a> [+ N] − <var>i</var>`, remaining elements, and queue consumers) + reversed `Return ... if`, `for each`, `lean-elem-fn`, `lean-list-helper`, `lean-injectable`, anonymous `<div algorithm>`, keyword-escaped vars `from`/`end`, dependent return types, polymorphic `[StringLike S C]` / `[CharLike C]` dispatch over refined strings, non-empty wrappers, leading + mid-algorithm `Assert:` proofs), `state-machine` (shared `<dt>`s, lexicographic ranks from `Termination:` notes, inferred state variable & constructors, `spec_advances`, state-indexed `StepM` with SSA `env`, strongest-postcondition `if` joins, proven sorry-free `InvBundle`, `runStateMachineInv_post`, and `<fn>With` callers), `alias` (inferred converse parentheticals, negated sibling predicates, and `synonym for` argument permutations)
   - Cross-spec two-file compilation (`spec-a.bs` -> manifest -> `spec-b.bs` using `<pre class=anchors>` + `--import-manifest` calling `spec-a`'s sets, structs, element helpers, functions, `"pred_deps"`, and hand-authored external `*.lean-manifest.json` bindings)
   - Focused golden test suite under `tests/manual/` (`tests/test_manual.py` with `--rebase`, `--filter`, `--no-lean`, and `unittest` discovery) verifying byte-for-byte `.lean`, `.lean-manifest.json`, and `.error.txt` outputs plus Lean `-DwarningAsError=true` typechecking
   - HTML `data-lean-*` vs JSON manifest 1-to-1 parity check (with zero internal/non-definition leaks)
   - Fail-closed negative tests verifying `CompileError` with file + line number on unrecognized prose, unrecognized `Assert:` clauses, orphan `.invariant` blocks, unresolved links, and missing termination measures, plus `[lean-ignore]` opt-out on paragraphs and `<li>` steps
   - `--check` drift detection test, optional bare `lean` end-to-end tests, and `pyproject.toml` / `b2l.cli` Bikeshed resolution tests
   - End-to-end `lake env lean -DwarningAsError=true` typechecking of generated synthetic Lean against `Bikeshed2Lean`
   - Automated anti-hardcoding test asserting zero Infra/Encoding/URL-specific terms in `bikeshed2lean.py`, `pyproject.toml`, `b2l/`, `lean/`, `bikeshed/lean.py`, `tests/test_manual.py`, and `tests/manual/`
