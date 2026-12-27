# 10. Lean `module` migration and 5-layer specification package layout

Date: 2026-12-05
Updated: 2026-12-27

## Context

Previously, `Bikeshed2Lean`, generated `<NS>/Generated.lean` files, and downstream specification packages (`Infra`, `Encoding`, `URL`) used legacy non-`module` Lean 4 files, mixed human specification definitions with proof helpers in the same files (e.g., `Infra/Refinements.lean`, `URL/Proofs/Invariants.lean`), used a pre-`Generated` `Manual.lean` file, and placed `URL`'s Lean package under `proofs/` rather than `lean/`.
Without Lean 4's `module` system, every internal helper lemma proved while establishing a theorem leaked into downstream namespaces, and there was no mechanical guarantee that a specification's human-written definitions could build independently of its proof suite.

## Considered Options

- **Keep non-`module` Lean files and a flat `Manual.lean` / `Generated.lean` / `Proofs/` layout**:
  Requires no changes to `Bikeshed2Lean` or `b2l`,
  but allows internal proof lemmas to leak across package boundaries,
  prevents `lake` from tracking minimal public module interfaces,
  and leaves specification definitions entangled with proof scripts.
- **Migrate to Lean v4.36.0 `module` with a uniform 5-layer package layout (`Prelude` → `Generated` → `Spec` → `Proofs/` + `Solution` → `<NS>`) under `lean/`**:
  Separates each specification package into five clear layers with explicit visibility boundaries:
  1. **`<NS>/Prelude.lean`** (`module`, `@[expose] public section`) — pre-`Generated` hand-written types, combinators, and oracle contracts referenced by `lean-manual` attributes (replacing `Manual.lean`).
  2. **`<NS>/Generated.lean`** (`module`, `@[expose] public section`) — mechanically generated from `.bs` by `bikeshed2lean`, emitting `module`, `public import Bikeshed2Lean`, `public import <UpSpec>` for each `Lean-Import`, and automatic `public import <NS>.Prelude` whenever a sibling `Prelude.lean` exists.
  3. **`<NS>/Spec.lean`** (`module`, `@[expose] public section`) — human-checked post-`Generated` specification definitions, typeclass instances, invariant predicates, and `lean-manual` helpers that reference compiled `Generated` types (such as generated refinement structures) without being called from `Generated.lean` itself.
     Deleting `<NS>/Proofs/` and `<NS>/Solution.lean` must still leave `<NS>.Spec` building cleanly, confirming that specification semantics never depend on proof internals.
  4. **`<NS>/Proofs/*.lean`** (`module`, importing `<NS>.Spec`) and **`<NS>/Solution.lean`** (`module`, `public import <NS>.{Prelude, Generated, Spec}`, **private** `import <NS>.Proofs.*`) — proof internals stay strictly private behind `Solution.lean`, which re-exports only curated `public theorem`s and verified executable wrappers under `namespace <NS>`.
  5. **`<NS>.lean`** (`module`, `public import <NS>.{Prelude, Generated, Spec, Solution}`) — single entry-point module imported by downstream specs (`Lean-Import: <NS>`).

## Decision

We migrate `Bikeshed2Lean`, `bikeshed2lean`'s generated output, and all specification Lean packages (`infra/lean/`, `encoding/lean/`, and `url/lean/`, renamed from `url/proofs/`) to Lean v4.36.0 `module` using the 5-layer layout above:

1. `Bikeshed2Lean` modules (`Bikeshed2Lean.lean`, `ExistsUnique.lean`, `Identity.lean`, `Loop.lean`, `Parse.lean`, `SeqLike.lean`, `StateMachine.lean`, `Text.lean`) declare `module`, use `public import` between submodules, wrap runtime definitions/instances/public lemmas in `@[expose] public section`, and isolate Lean tactic elaborators/macros in `StateMachine.lean` behind `public meta import` and `public meta section`.
   `Bikeshed2Lean.natToDecList` uses an exposed structural decimal helper (`decDigitChar` / `natToDecListLoop`) so downstream `module` files can reduce decimal formatting in the kernel without private `import all` on `Init.Data.Nat.ToString`.
2. `bikeshed2lean` emits `module`, `public import ...`, and `@[expose] public section` … `end` in `Generated.lean`, and auto-detects sibling `Prelude.lean` (replacing `Manual.lean`).
3. Every specification repository stores its Lake package under `lean/`, organizes modules as `Prelude` → `Generated` → `Spec` → `Proofs/` + `Solution` → `<NS>`, keeps `Proofs/` private behind `Solution.lean`, and exposes only curated public theorems and verified wrappers under `<NS>`.
4. Executable test/example files that use `#guard` or `#eval` (such as test consumers) import the compiled `module` libraries as non-`module` consumer files so runtime interpreter evaluation works cleanly without requiring `meta import` in specification modules.

## Consequences

- Downstream specifications see a clean, curated public API (`<NS>`) while intermediate lemmas inside `<NS>/Proofs/*` remain encapsulated.
- `<NS>.Spec` builds independently of `<NS>/Proofs/` and `<NS>/Solution.lean`, preparing the layout cleanly for future `Challenge.lean` and `lake comparator` verification workflows.
- `url/lean/` matches `infra/lean/` and `encoding/lean/`, unifying directory conventions across all specification repositories.
