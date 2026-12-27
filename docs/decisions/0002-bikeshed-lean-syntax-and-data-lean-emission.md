# 2. First-class Bikeshed `lean-*` syntax and `data-lean-*` HTML emission

Date: 2026-12-03
Updated: 2026-12-27

## Context

`bikeshed2lean` compiles opted-in parts of Bikeshed specifications without hardcoding specification-specific section IDs, definition names, or table schemas.
At the same time, Bikeshed generates published HTML specifications that must remain valid HTML5, avoid leaking compiler-internal authoring hints onto prose containers, and stay compatible with [`spec-dfn-contract`](https://github.com/speced/spec-dfn-contract), where downstream harvesters such as Reffy inspect `<dfn>` elements individually via `data-*` attributes.
Also, major WHATWG specifications (`infra.bs`, `url.bs`) structure sections with flat `<h2>`/`<h3>`/`<h4>` headings rather than `<section>` wrappers.

## Considered Options

- **HTML comments or custom non-Bikeshed pragmas (`<!-- lean: ... -->`)**: Requires no Bikeshed edits, but bypasses Bikeshed validation, cannot survive cleanly as `data-*` attributes in published HTML, and breaks `spec-dfn-contract` discoverability.
- **Reflect all `lean` / `lean-*` attributes onto every element in HTML**: Simple to implement, but leaks compiler-internal hints (`data-lean-ignore`, `data-lean-manual`, `data-lean-deriving`, `data-lean-signature`, bare `data-lean=""`, etc.) and container-scoping attributes onto headings, paragraphs, list items, and tables in published HTML.
- **Normalize the 22 `lean` / `lean-*` input attributes (plus `lean-invariant`) into Bikeshed's internal `bs-lean*` (`Element.rareBs`) slots and reflect only the 17 public `data-lean-*` attributes (14 input + 3 derived-only) onto `<dfn>` (and anonymous `<div algorithm>`)**: Extends `bikeshed/h/parser/shortcuts.py` (`ATTR_SHORTCUTS`), `bikeshed/metadata/keys.py`, `bikeshed/lean.py`, and `bikeshed/cleanup.py` so every internal authoring/compilation hint stays in-memory for `bikeshed2lean`, derived metadata (`data-lean-module`, `data-lean-member-of`, `data-lean-field`) is computed automatically from prose and DOM structure, and published HTML reflects only clean, consumer-relevant `data-lean-*` symbol metadata on definitions.
- **External sidecar YAML/JSON mapping file per spec**: Keeps `.bs` files untouched, but separates formal compilation metadata from normative prose so annotations drift silently whenever prose is edited.

## Decision

We add first-class `lean` / `lean-*` attributes and `Lean-*` metadata keys directly to Bikeshed, implemented cleanly in a dedicated `bikeshed/lean.py` module with minimal wiring hooks in `html.py`, `metadata/`, `cleanup.py`, and `Spec.py`.
All 22 `lean` / `lean-*` input shortcuts (and internal `data-lean*` spellings, plus the `lean-invariant` definition-type attribute) normalize into Bikeshed's internal `bs-lean` / `bs-lean-*` slots (`Element.rareBs`), matching existing Bikeshed conventions such as `bs-link-for` and `bs-ignore`.
The attribute budget stays flat at 22 input shortcuts: section-scopable `lean-needs-equality` and `lean-needs-inhabited` were added for local typeclass requirements on generic definitions, while `lean-list-helper` and `lean-injectable` were retired.
`bikeshed/lean.py` validates values (rejecting unknown attributes and author-written derived-only attributes), tracks both container (`<section>`, `<div>`, `<table>`, `<dl>`, `<ul>`) and flat heading (`<h2>`–`<h6>`) opt-in/opt-out scopes (with bare `lean` optional whenever any other non-ignore, non-`lean-aliasing-note` `lean-*` attribute is present), and reflects **only the 17 public `data-lean-*` attributes (`PUBLIC_DATA_LEAN_ATTRS`)** onto opted-in `<dfn>` elements and anonymous opted-in `<div algorithm>`s:
14 public input attributes (`data-lean-name`, `data-lean-kind`, `data-lean-params`, `data-lean-context-params`, `data-lean-ret`, `data-lean-effect`, `data-lean-aliasing`, `data-lean-type`, `data-lean-value-type`, `data-lean-refined-type`, `data-lean-ctor`, `data-lean-elem-fn`, `data-lean-needs-equality`, `data-lean-needs-inhabited`) plus 3 derived-only output attributes (`data-lean-module`, `data-lean-member-of`, `data-lean-field`).
`bikeshed/lean.py` also infers `lean-kind` on `lean-manual` definitions from target casing/shape and callable attributes (`inferManualKind`), applies scope-aware `for=` prefixing and `is<Name>` predicate naming, derives acronym- and suffix-aware constructors (including 3-segment manual constructors and `continue_` keyword escaping), and propagates `data-lean-member-of` / `data-lean-ctor` / `data-lean-field` automatically across `<dl>` structs, `<ul>` sum types, inline `<dfn lean-kind="enum">` definitions, `set-family` members, and state-machine `<dt><dfn>` states.
`bikeshed/cleanup.py` strips all `data-lean*` attributes from non-`<dfn>` elements (except anonymous `<div data-algorithm>` hosts) and strips any non-public `data-lean*` attribute, while keeping `bs-lean*` intact in `Element.rareBs` for in-memory compilers.

## Consequences

All existing Bikeshed specs without `lean-*` / `Lean-*` annotations produce byte-identical HTML output.
Specs that opt in gain clean, validated, HTML5-compliant `data-lean-*` metadata exclusively on `<dfn>`s (and anonymous `<div algorithm>`s) matching the emitted JSON symbol manifest one-to-one, with zero leaked internal attributes or container-level `data-lean*` clutter in published HTML.
