# 7. Sum-type variant predicates and return wrappers

Date: 2026-12-04

## Context

Specifications occasionally model a conceptual union as a manual Lean sum type (for example, a host sum type carrying distinct domain and opaque `String` variants, or a path sum type carrying either an opaque `String` or a segment list).
Two prose patterns need disambiguation without adding spec-specific names or heuristics to `bikeshed2lean`:

1. Variant type tests (`if x is a <variant-type-dfn>`) where the prose links to a `<dfn lean-kind="type">` whose underlying Lean type is `String`, rather than directly to a sum-type discriminator.
2. Algorithms returning a specific variant of a sum type (`lean-ret="SumType"`) whose body returns a `String` expression when Lean's `Coe String SumType` selects a different constructor.

## Considered Options

- **Add `lean-pred="<LeanFn>"` and `lean-ret-wrap="<LeanFn>"` attributes**: Attach `lean-pred` to `lean-kind="type"` `<dfn>`s to name the sum-type discriminator (`SumType → Bool`), and `lean-ret-wrap` to `lean-kind="algorithm"` containers or `<dfn>`s to name the constructor wrapper applied to return expressions.
- **Keep affected predicates and parsers manual**: Mark the affected `<dfn>`s `lean-manual` and hand-write them in the spec's `Manual.lean` file instead of compiling them from prose.

## Decision

We added `lean-pred` and `lean-ret-wrap` as first-class Bikeshed attributes validated as Lean identifiers by `bikeshed/lean.py`, emitted as normalized `data-lean-pred` and `data-lean-ret-wrap` HTML attributes, recorded in the per-spec JSON symbol manifest, and consumed generically by `bikeshed2lean`.

## Consequences

Every variant-testing predicate and variant-returning parser compiles mechanically from specification prose while preserving strict spec-agnosticism across Bikeshed, `bikeshed2lean`, and `Bikeshed2Lean`.
If `bikeshed2lean` later generates Lean sum types directly from prose union definitions (`A <dfn>X</dfn> is either a <T1> or a <T2>`), the compiler can synthesize variant discriminators and return constructors automatically and deprecate explicit `lean-pred` and `lean-ret-wrap` annotations.
