# 3. Per-spec JSON symbol manifests and cross-spec anchor resolution

Date: 2026-12-03
Updated: 2026-12-04

## Context

Downstream specifications such as `url.bs` autolink extensively to terms defined in upstream specifications (`infra.bs`, `encoding`, `uts46`, `webidl`).
`bikeshed2lean` must resolve these cross-spec links to concrete Lean definitions, types, struct fields, and calling conventions without hardcoding any upstream specification's symbol table inside the compiler.
At the same time, Bikeshed itself already resolves cross-spec HTML links via standard `spec-data` / `anchors.bsdata` and `<pre class=anchors>` datablocks, so keeping Bikeshed free of Lean-specific manifest loading avoids duplicating Bikeshed's anchor infrastructure.

## Considered Options

- **Hardcoded symbol tables inside `bikeshed2lean`**: Violates strict spec-agnosticism and fails for every new specification pair.
- **Scraping upstream HTML files directly at downstream compile time**: Couples compilation to rendered HTML output and lacks structured parameter, effect, and struct-field metadata unless encoded awkwardly in HTML attributes.
- **Inline `Lean-Bind` metadata plus a Bikeshed `--lean-manifest` flag**: Duplicates Bikeshed's existing `<pre class=anchors>` / `anchors.bsdata` mechanism inside Bikeshed and pollutes spec `<pre class=metadata>` headers with Lean-specific binding declarations.
- **Per-spec JSON symbol manifests (`--manifest-out` / `--import-manifest` in `bikeshed2lean` only), supporting both generated and hand-authored external manifests**: Compiling an upstream spec emits a JSON manifest keyed by canonical `(spec, fragment-id)` (plus `oldids` and spec `base_urls`), mirroring public HTML `data-lean-*` attributes and adding structured signatures, effects, struct fields, and enum constructors.
  External specifications that are not compiled by `bikeshed2lean` (such as Encoding, UTS #46, and WebIDL) use concise hand-authored `*.lean-manifest.json` files passed via `--import-manifest` (defaulting per-symbol `"spec"` to top-level `"spec"`, per-symbol `"id"` to the symbol map key, and accepting `"params"` as a Lean binder string or structured list).
  HTML autolinks inside Bikeshed rely solely on standard `spec-data` / `anchors.bsdata` / `<pre class=anchors>`.

## Decision

We adopt per-spec JSON symbol manifests emitted alongside generated Lean files and loaded via repeatable `--import-manifest` in `bikeshed2lean` for both compiled upstream specs and hand-authored external spec manifests, removing Bikeshed's `--lean-manifest` flag and `Lean-Bind` metadata key.
Every cross-spec `<a>` link in an opted-in construct resolves through Bikeshed's resolved `Ref` (`refsJSON[href].spec`) and manifest `base_urls` against the canonical `(spec, fragment-id)` registry and fails closed with a `CompileError` citing file and source line number if unresolved.
