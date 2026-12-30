# 9. Prose sum types, `.invariant` blocks, and fail-closed `Assert:` proofs

Date: 2026-12-04
Updated: 2026-12-27

## Context

Specifications define tagged unions directly in normative prose (`A <dfn>X</dfn> is either an <dfn for="X">opaque X</dfn> (a ...) or a list of ...`), state structural invariants in normative paragraphs, and annotate algorithms and state-machine states with `Assert:` preconditions.
In earlier passes, manual sum types required `lean-pred` and `lean-ret-wrap` annotations (now retired in [ADR 0007](obsolete/0007-sum-type-variant-predicates-and-return-wrappers.md)), `Assert:` steps outside explicit `lean-params` proof binders were silently skipped, and state-machine handlers received no invariant proof argument, forcing impossible branches to rely on dummy fallbacks.

## Considered Options

- **Keep sum types manual and ignore `Assert:` statements outside explicit `lean-params`**:
  Avoids Bikeshed and state-machine driver changes, but preserves `lean-pred`/`lean-ret-wrap` boilerplate, leaves `Assert:` prose unchecked, and forces generated code to emit dead fallback values in impossible sum-type arms.
- **Reuse Bikeshed's existing `<assert>` / `Assert:` markdown shorthand for struct invariants**:
  Avoids adding a Bikeshed block class, but `<assert>` in Bikeshed is an HTML element whose `Assert:` shorthand creates `<p class="assertion">` with `#id-assert` IDs inside algorithms.
  Repurposing it for type-level invariants would conflict with algorithm `Assert:` steps and alter existing Bikeshed behavior.
- **Introduce `.invariant` blocks, prose `lean-kind="sum"`, fail-closed 3-context `Assert:` compilation, and state-indexed `StepM` (`InvWitness`)**:
  - Bikeshed adds a dedicated `.invariant` block (`Invariant Class` metadata, `Invariant:` markdown shorthand, and conditional `stylescript/invariant.css` injected only when `.invariant` appears), leaving `<assert>` / `Assert:` untouched.
  - `lean-kind="sum"` compiles prose union definitions (including `<ul>` bullet-list union containers as well as single-`<p>` `is either ... or ...` definitions) into Lean `inductive` types with `Inhabited`, per-variant `is<Ctor>` discriminators, single-payload `Coe` instances where unambiguous, `@[simp]` constructor-specific lemmas (`S.is<Ctor>_<ctor2>`), and 2-variant complement lemmas, normalizing sibling variant `<dfn for="...">` elements automatically and retiring `lean-pred` and `lean-ret-wrap`.
    Payload-destructuring sum dispatches in algorithm bodies use `<dl class="switch">` (with omitted constructors defaulting to no-op).
  - `.invariant` paragraphs use explicit-`<var>` Design B' phrasing (`Given <var>x</var> (a <T>), ...` with `<ul class="brief">` bullets for multi-clause invariants) routed through `ExprCompiler` and compile into `<Struct>.Invariant (record : <Struct>) : Prop`.
    Named invariant groups use possessive `<dfn lean-invariant for="...">` headers whose `for=` target resolves directly to the local subject type, failing closed on missing `for=` or unclaimed opted-in `.invariant` blocks.
  - Normative `.theorem` blocks compile through a unified first-order-logic `PropCompiler` sharing its `Prop` combinator core with `.invariant` compilation (replacing the legacy Pattern 1–5 theorem templates), supporting `For any <var>x</var> (a <T>), ...`, `Whenever the preconditions of <algo> hold, ...`, tuple-out `(updating <var>p</var> to <var>p'</var> ...)`, `StateMachineResult.toParseOutcome`, and unique parse-tree statements (`there exists a unique <var>tree</var> (a parse tree of a <G>) such that <var>tree</var> renders to <var>input</var>` → `∃!` via `Bikeshed2Lean.ExistsUnique` + `*ParseTree.render`).
    For invariant-carrying state machines, `b2l` automatically emits the `Nonempty <driver>_Invariants` (`<driver>_state_assertions_hold`) challenge obligation without requiring a prose `.theorem` block.
  - Every `Assert:` inside an opted-in algorithm or state machine compiles fail-closed in all three contexts:
    1. Leading algorithm `Assert:` steps become Lean proof parameters (with automatic preservation lemmas on `mut-self` operations).
    2. Mid-algorithm `Assert:` steps become `have` proof obligations (including closed `set-family` inclusion over imported manifests; `"pred_deps"` in manifests was later replaced by scoped `@[b2l_*]` attributes in [ADR 0013](0013-lean-side-proof-discharge-and-autoparam.md)).
    3. State-machine `<ol>` leading and per-state `<dd>` leading `Assert:` steps become `<driver>_initPre`, `<driver>_stateAssert`, and `<driver>_inv`.
  - State machines carrying struct invariants or `Assert:` preconditions compile to state-indexed `StepM` handlers `(env : Env) (hinv : <driver>_inv .<state> env) : StepM ...`, using SSA `env` tracking with strongest-postcondition `if` joins and `False.elim` in impossible sum arms, driven by `Bikeshed2Lean.runStateMachineInv` parameterized over a proven `InvWitness` bundle (`<driver>_InvBundle`) whose postcondition theorem `runStateMachineInv_post` guarantees `<Struct>.Invariant` on every return.

## Decision

We adopt `.invariant` blocks in Bikeshed, prose `lean-kind="sum"` compilation (retiring `lean-pred` and `lean-ret-wrap`), fail-closed compilation of all three `Assert:` contexts, and state-indexed `StepM` execution with `Bikeshed2Lean.InvWitness` / `runStateMachineInv` / `runStateMachineInv_post`.
Every mechanism remains strictly spec-agnostic across Bikeshed, `bikeshed2lean`, and `Bikeshed2Lean`.

## Consequences

- `lean-pred` and `lean-ret-wrap` are completely removed from Bikeshed and `bikeshed2lean`; prose sum types synthesize their own discriminators, constructor expressions, and impossible-branch proofs automatically.
- `Assert:` statements inside opted-in specs are never silently dropped: unrecognized `Assert:` prose fails closed with a `CompileError` citing source file and line number.
- State machines with invariants expose a clean proof seam (`<driver>_InvBundle` + `StepM.run_*` operational lemmas) so spec-side proof modules can discharge state-transition invariant preservation once and obtain machine-checked `<Struct>.Invariant` postconditions for every execution without circular imports.
- All in-spec callers of an invariant-carrying state machine automatically receive a `<fn>With (w : <driver>_InvBundle) ...` signature threading the bundle and any required struct-invariant hypotheses.
