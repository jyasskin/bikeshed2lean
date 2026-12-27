# 8. Proof-carrying refinement structures and Assert preconditions

Date: 2026-12-04
Updated: 2026-12-27

## Context

Specifications frequently define restricted subsets of a base type via boolean predicates—such as `#ascii-string` (`isASCIIString`) and `#isomorphic-string` (`isIsomorphicString`) in WHATWG Infra—and then state codec invariants and `Assert:` preconditions over those subsets (for example, `#isomorphic-decode` always produces an isomorphic string, `#isomorphic-encode` takes an isomorphic string, `#ascii-encode` takes an ASCII string, and `#ascii-decode` asserts that all input bytes are ASCII bytes).
Without proof-carrying types, callers and proofs must repeatedly re-establish or ignore those invariants.
At the same time, defining refinement structures by hand in `Infra/Prelude.lean` would either duplicate the range predicates (`0x7F`/`0xFF`) or create a circular module dependency between `Infra.Prelude` and `Infra.Generated`.
Downstream specs also invoke string operations (such as splitting or lowercasing) on refined strings and expect refined results without manual `.val` re-wrapping, and define non-empty refined wrapper types (such as non-empty domains over `ASCIIString`).

## Considered Options

- **Hand-write refinement structures in `Infra/Prelude.lean`**:
  Avoids compiler changes, but forces `Infra/Prelude.lean` to duplicate the predicate logic compiled from `infra.bs` (violating single source of truth) because `Infra.Generated` imports `Infra.Prelude`.
- **Keep codecs on plain `String` and prove invariants only externally**:
  Simpler signatures, but leaves `#isomorphic-encode` and `#ascii-encode` accepting arbitrary non-isomorphic or non-ASCII strings and silently drops `#ascii-decode`'s `Assert:` precondition.
- **Generate refinement structures mechanically via `lean-refined-type` (inferring base types automatically), polymorphic `[StringLike S C]` / `[CharLike C]` dispatch, and post-Generated `Infra/Spec.lean` + `Infra/Proofs/Refinements.lean` / `Infra/Solution.lean` modules**:
  `bikeshed2lean` emits `structure <R> where val : <Base>; valid : <pred> val = true := by decide` alongside the compiled predicate `<pred>` in `<Spec>/Generated.lean`, together with `@[ext]`, `DecidableEq` (providing `BEq` without diamonds), `Repr`, `Coe <R> <Base>`, `<R>.of?`, and `@[simp] <R>.toList` (when `<Base> == String`).
  Kahn topological sorting places `<pred>` and `structure <R>` before earlier definitions in the spec (such as `isomorphicDecode`).
  `bikeshed2lean` synthesizes spec-agnostic validity proofs for byte-to-string decoding, literal/append/drop/hex-byte construction, branch-refined `if h : <pred> x` narrowing, call-site widening between refinements over `String`, non-empty wrapper construction (inferring `refined_base` on manual wrapper structs from `is a(n) [non-empty] <refined-type-ref>` prose), and return-site refinement proofs discharged from compiled leading `Assert:` parameters.
  Rather than maintaining manual per-type overload wrappers and manifest `"overloads"` tables, `Infra/Spec.lean` provides lossless `CharLike` and `StringLike` instances for refined types (`StringLike ASCIIString ASCIICodePoint`, `StringLike IsomorphicString IsomorphicCodePoint`) so polymorphic compiled operations (such as `Infra.asciiLowercase` and `Infra.strictlySplit`) operate directly on refined strings, with `bikeshed2lean` automatically promoting narrowed `⟨x, h⟩` / unwrapped `.val` string arguments and adapting `Char` arguments via `CharLike.ofChar` at call sites (see also [ADR 0010](0010-lean-module-five-layer-package-layout.md) for the 5-layer `module` split).

## Decision

We add the spec-agnostic `lean-refined-type` attribute (inferring predicate base types from parameter signatures and wrapper `refined_base` from prose rather than a separate `lean-refined-base` attribute) and polymorphic `[StringLike S C]` / `[CharLike C]` call-site dispatch to Bikeshed and `bikeshed2lean`, generate `Infra.ASCIIString` and `Infra.IsomorphicString` directly in `Infra/Generated.lean`, compile `Infra.asciiDecode`'s leading `Assert:` directly into a Lean proof parameter without duplicating it in `lean-params`, expose `Infra.ASCIIString` as `#ascii-string`'s `lean-value-type`, place post-Generated `CharLike`/`StringLike` instances and definitional lemmas in `Infra/Spec.lean`, and place refinement/bijection proofs in `Infra/Proofs/Refinements.lean` re-exported via `Infra/Solution.lean`.

## Consequences

- `Infra/Prelude.lean` remains free of duplicated `.bs` predicates and algorithms, and `Infra/Generated.lean` is the single source of truth for `isASCIIString`, `isIsomorphicString`, `ASCIIString`, and `IsomorphicString`.
- Exposing `@[simp] def <R>.toList` on `String`-based refinement structures keeps existing downstream expressions such as `(Infra.isomorphicDecode [b1, b2]).toList` compiling cleanly.
- Call-site widening and refined append/drop/hex proofs in `Generated.lean` are checked mechanically by Lean's kernel and fail closed if a source refinement does not imply the target refinement.
- Downstream specs compile non-empty refined wrappers over refined strings through the same `predicate` + `lean-refined-type` generator (`emit_refinement_struct`), and use `lean-needs-equality` / `lean-needs-inhabited` alongside prose type variables for local typeclass bounds on generic definitions.
- Manual helpers that reference compiled `Generated` refined types (and are not called by `Generated.lean` itself) live in `<NS>/Spec.lean` rather than `<NS>/Prelude.lean` (see [ADR 0010](0010-lean-module-five-layer-package-layout.md)).
- Downstream specs use generated refinement types and non-empty wrapper structs directly in lookup tables, sum-type payloads, struct fields, and algorithms, calling polymorphic string operations directly without manual per-type wrapper functions or manifest overload tables.
