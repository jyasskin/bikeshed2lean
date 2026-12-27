# 12. Value identity (`ValueIdentity`), structural equality (`BEq`), and future `Store` monad

Date: 2026-12-06
Updated: 2026-12-27

## Context

Web specifications distinguish two fundamentally different comparison relations:

- **Identity (`is` / `identical to`)**:
  compares values directly for value types (booleans, integers, bytes, byte sequences, code points, strings, enums, singletons) and compares object references for mutable container and record types (lists, sets, maps, structs).
- **Equality (`equals` / `is equal to`, governed by a type's `equality` algorithm)**:
  compares two values according to the data type's defined equivalence relation, which may be itemwise (lists, structs with itemwise equality) or strictly coarser than Leibniz equality `=` (for example, URL equality compares serialized forms rather than raw struct fields).

Previously, `bikeshed2lean` translated both `is` and `equals` to Lean's `==` (`BEq`), derived `DecidableEq` on every generated `structure`, and represented `Infra.ByteSequence` and `Infra.JSString` as transparent `abbrev` aliases of `List`.
That created three soundness hazards:

1. Writing `is` on a list, map, or struct silently performed structural equality instead of flagging a reference-identity operation that a pure value model cannot faithfully represent.
2. Generating `DecidableEq` on every `structure` synthesized a default `BEq` even when the specification never defined an `equality` for that struct.
3. Because `abbrev` is transparent during Lean typeclass resolution, giving `ByteSequence` or `JSString` a value-identity instance leaked that instance onto every `List UInt8` / `List UInt16` across downstream specs.

## Considered Options

- **Keep compiling `is` and `equals` both to `==`, with `DecidableEq` on all structs**:
  Simplest to implement, but fails to distinguish value identity from structural equality and allows unmodeled reference-identity checks on mutable containers to pass typechecking silently.
- **Compile type `equality` definitions to `DecidableEq`**:
  Unsound in general.
  Lean's `DecidableEq α` decides propositional equality `a = b`, whereas a specification's `equality` algorithm can identify structurally distinct records (for example, two URL records whose non-serialized or normalized representations differ yet serialize identically).
- **Emit a heuristic compiler warning on mutated local aliases**:
  Rejected.
  Local alias analysis misses aliasing across algorithm boundaries (passing the same struct or list into a callee that mutates it) and would create false confidence rather than sound checking.
- **Pervasive global heap / `Store` monad for every compiled specification**:
  Would force every pure specification algorithm and proof (Infra, Encoding, URL) through monadic store-threading even though none of those specifications observe reference identity or cross-alias mutation.
- **`ValueIdentity` typeclass + nominal `SeqLike` wrapper `structure`s + `BEq` for `equality` + future opt-in per-algorithm-group `Store` monad (chosen)**:
  Separates value identity (`Bikeshed2Lean.isIdentical` guarded by `ValueIdentity`) from structural equality (`==` guarded by `BEq`), keeps pure specs clean and proof-friendly, and reserves heap modeling for specifications that genuinely require reference identity.

## Decision

1. **Spec-agnostic `ValueIdentity` typeclass (`Bikeshed2Lean/Identity.lean`)**:
   - Define `class ValueIdentity (α : Type) extends BEq α` and `@[simp] abbrev isIdentical {α : Type} [ValueIdentity α] (a b : α) : Bool := a == b`.
     Declaring `isIdentical` as an `abbrev` (`@[reducible]`) lets `simp` unfold it while keeping `dite` terms well-typed, and still requires `[ValueIdentity α]` at elaboration time.
   - Provide instances only for immutable value types:
     `Bool`, `Nat`, `Int`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `BitVec n`, `Char`, `String`, and `Option α` when `[ValueIdentity α]`.
   - Intentionally omit instances for `List α`, `Prod`, arbitrary `structure`s, and `sum` types.
   - Extend `ValueIdentity` in `CharLike` and `StringLike` (`Bikeshed2Lean/Text.lean`).
   - Emit `instance : Bikeshed2Lean.ValueIdentity <Name> where` for generated enums, set-family enums, state-machine state enums, and refinement structs over value-identity base types, and never for regular structs or sum types.
2. **Nominal `SeqLike` wrapper `structure`s (`Bikeshed2Lean/SeqLike.lean`)**:
   - Define `class SeqLike (S : Type) (α : outParam Type)` (intentionally NOT extending `ValueIdentity`) with `toList`, `ofList`, `empty`, `push`, `prepend`, `append`, and `map`, plus a `List α` instance with `@[simp]` reduction lemmas.
   - Specification sequence types that carry value identity (such as `Infra.ByteSequence` and `Infra.JSString`) are defined as nominal single-field `structure`s implementing `ValueIdentity` and `SeqLike`, with no `Coe` from `List`.
3. **Distinct prose compilation for `is` vs. `equals`**:
   - Identity verbs (`is`, `is not`, `is identical to`, `are [not] identical [to each other]`, and linked forms such as `<a for=/>is</a>` or `<a for=/>identical to</a>`) compile to `Bikeshed2Lean.isIdentical` (except structural checks such as `is null`, inequalities, ranges, set predicates, and sum-type variant discriminant checks).
   - Linked equality verbs (`<a for=/>equals</a>`, `does not <a for=/>equal</a>`, `is [not] equal to`, and type-specific `<a for=...>equals</a>`) compile to `==` / `!=` (`BEq`); unlinked bare `equals` / `does not equal` and symmetric plural `A and B are equal/identical` fail closed.
   - `Assert:` identity assertions emit `Bikeshed2Lean.isIdentical (a) (b) = true` (positive) or `Bikeshed2Lean.isIdentical (a) (b) = false` (negated) directly in function signatures, state-machine `stateAssert` predicates, and mid-body assertions,
     uniformly across value types and non-`LawfulBEq` types.
4. **Drop `DecidableEq` from default struct `deriving` and compile type `equality` to `BEq`**:
   - Generated `structure`s default to `deriving Repr, Inhabited` (when all fields have defaults) or `deriving Repr`, omitting `DecidableEq`, because a struct's value-vs-identity semantics is ambiguous.
   - Proof-side `DecidableEq` instances needed only for tactics or proofs live in proof files (derived from usage) rather than as proof-only annotations in `.bs` declarations; explicit `lean-deriving` remains supported only as a low-level override.
   - Opted-in type `equality` definitions (`<p>` itemwise equality, `<p>` declarative `returns true if ...; otherwise false`, or `<div algorithm>` imperative steps) compile to `instance : BEq <Type>` ordered topologically after referenced algorithms and before callers using `==` / `!=`.
   - Because Lean's `instBEqOfDecidableEq` has `low` priority, a compiled `instance : BEq <Type>` cleanly overrides `DecidableEq` when a struct also has a `DecidableEq` instance.
5. **Explicit aliasing contract (`Lean-Aliasing`, `lean-aliasing`, and `lean-aliasing-note`)**:
   - Every compiled specification must declare `Lean-Aliasing` metadata (emitted as `<meta name="lean-aliasing">` in HTML and top-level `"aliasing"` in `*.lean-manifest.json`), choosing one of three values:
     - `no-aliasing`: asserts that specification objects are not observably aliased across references.
       `bikeshed2lean` requires at least one non-empty, normative (non-ignored) element carrying the boolean `lean-aliasing-note` attribute (internal-only, stripped from published HTML, and excluded from Lean opt-in),
       and rejects imported manifests or symbols declaring `alias-via-store`.
     - `alias-via-store`: reserved for future `Store`-monad compilation and rejected fail-closed both at document level and on individual callables (`lean-aliasing="alias-via-store"`).
     - `explicit-in-place-algorithms`: intended for foundational data-structure specifications (such as Infra) shared by callers under different aliasing disciplines.
       Every `mut-self` algorithm must declare (or inherit from an enclosing scope) `lean-aliasing="both"`, which is rejected outside `explicit-in-place-algorithms`.
       Across all `Lean-Aliasing` modes, in-place mutation of a parameter fails closed unless explicitly declared via `lean-effect="mut-self"` or header prose (`in place` / `updating <var>`).
   - `lean-aliasing` is reflected publicly as `data-lean-aliasing` (and serialized as `"aliasing"` in manifests) on `algorithm`, `predicate`, `alias`, and `state-machine` definitions only—never on types, structs, or fields.
6. **`inout` value-threading and calling resolved container algorithms**:
   - Under value-threading, `mut-self` models an in-place first parameter by returning its updated value.
     Void `mut-self` algorithms continue to return `<SelfType>`,
     while value-returning `mut-self` algorithms return `<RetType> × <SelfType>`, wrapping each returned value `v` as `(v, self)` and recording the product type in the symbol manifest.
   - Across pure, `ParseM`, and `StepM` modes, when linked `append`, `prepend`, or `remove` steps target a `List` (not `String`, `StringLike`, refined `String`, or nominal `SeqLike`) and resolve to a matching specification container algorithm,
     `bikeshed2lean` emits a call to that resolved algorithm instead of hardcoding primitive `List` operators.
7. **No mutated-alias warning**:
   - Do not add a heuristic mutated-alias compiler warning.
8. **Future reference-identity modeling (opt-in per-algorithm-group `Store` monad)**:
   - When future specifications (such as DOM or Streams) genuinely depend on heap object identity or cross-alias mutation, model them via `Lean-Aliasing: alias-via-store` and an opt-in per-algorithm-group `Store` monad scoped only to the algorithms that touch shared mutable objects, leaving pure value-oriented specifications unchanged.

## Consequences

- Writing `is` on a `List`, `Prod`/map, plain `structure`, or mixed nominal-wrapper vs. `List` operand fails Lean typechecking immediately with a missing `ValueIdentity` instance or type mismatch.
- Writing `equals` on a plain `structure` without an opted-in `equality` definition fails Lean typechecking with a missing `BEq` instance.
- Existing proofs over value types keep full `simp` ergonomics because `isIdentical` is `@[simp]`-reducible to `==` and `SeqLike` operations on `List α` reduce by `@[simp]` to standard `List` operations.
- Downstream specifications using `ByteSequence` or `JSString` operate explicitly through `SeqLike` projections rather than transparent `List` unfolding.
