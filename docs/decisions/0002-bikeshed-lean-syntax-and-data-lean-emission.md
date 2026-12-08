# 2. First-class Bikeshed `lean-*` syntax and `data-lean-*` HTML emission

Date: 2026-12-03
Updated: 2026-12-07

## Context

`bikeshed2lean` compiles opted-in parts of Bikeshed specifications without hardcoding specification-specific section IDs, definition names, or table schemas.
At the same time, Bikeshed generates published HTML specifications that must remain valid HTML5, avoid leaking compiler-internal authoring hints onto prose containers, and stay compatible with [`spec-dfn-contract`](https://github.com/speced/spec-dfn-contract), where downstream harvesters such as Reffy inspect `<dfn>` elements individually via `data-*` attributes.
Also, major WHATWG specifications (`infra.bs`, `url.bs`) structure sections with flat `<h2>`/`<h3>`/`<h4>` headings rather than `<section>` wrappers.

## Considered Options

- **HTML comments or custom non-Bikeshed pragmas (`<!-- lean: ... -->`)**: Requires no Bikeshed edits, but bypasses Bikeshed validation, cannot survive cleanly as `data-*` attributes in published HTML, and breaks `spec-dfn-contract` discoverability.
- **Reflect all `lean` / `lean-*` attributes onto every element in HTML**: Simple to implement, but leaks compiler-internal hints (`data-lean-ignore`, `data-lean-manual`, `data-lean-deriving`, `data-lean-injectable`, bare `data-lean=""`, etc.) and container-scoping attributes onto headings, paragraphs, list items, and tables in published HTML.
- **Normalize the 22 `lean` / `lean-*` input attributes into Bikeshed's internal `bs-lean*` (`Element.rareBs`) slots and reflect only the 16 public `data-lean-*` attributes (13 input + 3 derived-only) onto `<dfn>` (and anonymous `<div algorithm>`)**: Extends `bikeshed/h/parser/html.py` (`ATTR_SHORTCUTS`), `bikeshed/metadata/keys.py`, `bikeshed/lean.py`, and `bikeshed/cleanup.py` so every internal authoring/compilation hint stays in-memory for `bikeshed2lean`, derived metadata (`data-lean-module`, `data-lean-member-of`, `data-lean-field`) is computed automatically from prose and DOM structure, and published HTML reflects only clean, consumer-relevant `data-lean-*` symbol metadata on definitions.
- **External sidecar YAML/JSON mapping file per spec**: Keeps `.bs` files untouched, but separates formal compilation metadata from normative prose so annotations drift silently whenever prose is edited.

## Decision

We add first-class `lean` / `lean-*` attributes and `Lean-*` metadata keys directly to Bikeshed, implemented cleanly in a dedicated `bikeshed/lean.py` module with minimal wiring hooks in `html.py`, `metadata/`, `cleanup.py`, and `Spec.py`.
All 22 `lean` / `lean-*` input shortcuts (and internal `data-lean*` spellings) normalize into Bikeshed's internal `bs-lean` / `bs-lean-*` slots (`Element.rareBs`), matching existing Bikeshed conventions such as `bs-link-for` and `bs-ignore`.
`bikeshed/lean.py` validates values (rejecting unknown attributes and author-written derived-only attributes), tracks both container (`<section>`, `<div>`, `<table>`, `<dl>`, `<ul>`) and flat heading (`<h2>`–`<h6>`) opt-in/opt-out scopes (with bare `lean` optional whenever any other non-ignore, non-`lean-aliasing-note` `lean-*` attribute is present), and reflects **only the 16 public `data-lean-*` attributes (`PUBLIC_DATA_LEAN_ATTRS`)** onto opted-in `<dfn>` elements and anonymous opted-in `<div algorithm>`s:
13 public input attributes (`data-lean-name`, `data-lean-kind`, `data-lean-params`, `data-lean-context-params`, `data-lean-ret`, `data-lean-effect`, `data-lean-aliasing`, `data-lean-type`, `data-lean-value-type`, `data-lean-refined-type`, `data-lean-ctor`, `data-lean-elem-fn`, `data-lean-list-helper`) plus 3 derived-only output attributes (`data-lean-module`, `data-lean-member-of`, `data-lean-field`).
State-machine `<dt><dfn>` definitions automatically reflect `data-lean-kind="enum"`, `data-lean-member-of`, `data-lean-ctor`, and `data-lean-name` without per-state attributes, while struct fields (`<dfn for="...">` and `<dl lean-kind="struct">`), `set-family` members, and qualified `lean-manual` constructors derive `data-lean-field` / `data-lean-member-of` automatically.
`bikeshed/cleanup.py` strips all `data-lean*` attributes from non-`<dfn>` elements (except anonymous `<div data-algorithm>` hosts) and strips any non-public `data-lean*` attribute, while keeping `bs-lean*` intact in `Element.rareBs` for in-memory compilers.

## Consequences

All existing Bikeshed specs without `lean-*` / `Lean-*` annotations produce byte-identical HTML output.
Specs that opt in gain clean, validated, HTML5-compliant `data-lean-*` metadata exclusively on `<dfn>`s (and anonymous `<div algorithm>`s) matching the emitted JSON symbol manifest one-to-one, with zero leaked internal attributes or container-level `data-lean*` clutter in published HTML.
