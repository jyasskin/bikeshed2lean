# 13. Lean-side proof discharge (`Bikeshed2Lean.Tactics`), `@[b2l_*]` attributes, and `autoParam` preconditions

Date: 2026-12-29

## Context

Previously, `bikeshed2lean` synthesized inline proof terms and tactic scripts in Python (`b2l/expr.py`, `b2l/codegen.py`, `b2l/theorems.py`, `b2l/compiler.py`) and tracked predicate dependency graphs (`pred_deps` and `inv_clause_deps`) across compiler passes and JSON symbol manifests (`b2l/symbols.py`, `b2l/sets.py`).
Generating fragile proof scripts from Python suffered from three structural drawbacks:

1. Emitted `.lean` files contained multi-line inline `first | (simp_all +zetaDelta [...]; done) | ...` chains and Python-assembled `argProof` bindings that obscured algorithm behavior and cluttered `Challenge.lean` theorem statements with positional `trivial` / `(Or.inl rfl)` / `(fun _ => rfl)` proof arguments.
2. Callers across `.lean` boundaries—such as `Challenge.lean`, `Solution.lean`, and cross-algorithm calls—had to repeat identical proof-synthesis logic in Python or spell out routine proof witnesses manually.
3. Tracking transitive `pred_deps` and `inv_clause_deps` in Python manifests duplicated information that Lean's elaborator already has in the environment, while tempting brittle heuristic proof builders whenever a new spec pattern appeared.

## Considered Options

- **Keep proof synthesis in Python and expand heuristic matchers per spec pattern**:
  Keeps tactic code out of `Bikeshed2Lean`, but continues growing complex Python string/AST proof builders, preserves noisy proof arguments in `Challenge.lean` and `Generated.lean`, and keeps manifest `pred_deps` coupling.
- **Tag predicates with Lean's global `@[simp]` attribute and discharge everything via unqualified `simp_all`**:
  Unsound for proof maintenance and downstream specs: polluting global `@[simp]` changes rewrite behavior in hand-written proofs across `Solution.lean` and `Proofs/*.lean` and destabilizes `simp`-based automation.
- **Lean-side domain-agnostic tactics (`Bikeshed2Lean.Tactics`), scoped `@[b2l_*]` simp attributes, and `:= by b2l_assert` `autoParam` binders (chosen)**:
  Moves routine proof discharge into a small metaprogramming module in `Bikeshed2Lean/Tactics.lean`, uses three dedicated scoped simp attributes (`b2l_pred`, `b2l_refine`, `b2l_inv`) without touching global `@[simp]`, removes `pred_deps` / `inv_clause_deps` tracking from Python and JSON manifests, and uses Lean `autoParam` defaults (`:= by b2l_assert` / `:= by b2l_bound`) so callers omit routine proof witnesses.

## Decision

1. **Dedicated tactic module (`Bikeshed2Lean/Tactics.lean`) with scoped `@[b2l_*]` attributes**:
   - Register three dedicated, isolated simp attributes—`b2l_pred`, `b2l_refine`, and `b2l_inv`—tagged on generated boolean predicates, refinement predicates, and struct/sum/type invariants in `Generated.lean` (never `@[simp]`).
   - Implement fast-path-first, fail-closed tactics exported in `public meta section`:
     - `b2l_assert` (preconditions, mid-algorithm `Assert:` steps, `Option.get`),
     - `b2l_refine` (refinement and non-empty wrapper construction, set-exclusion char appends, `.drop`, `replaceAt`, and widening),
     - `b2l_impossible` (unreachable sum-type match arms),
     - `b2l_decreases` and `b2l_bound` (`termination_by` and `ParseM` `boundProof` obligations),
     - `b2l_preserves` (auto-emitted `mut-self` predicate preservation lemmas),
     - `b2l_sm_init` (replacing `h_init` in `Bikeshed2Lean.runStateMachineInv`).
   - Keep tactic unfolding strictly bounded via transitive constant closure over the goal and local context (`collectScopedB2lDefs`) and backtracking candidate search (`b2l_try_cases_enum` capped at 32 constructors smallest-first, `b2l_try_cases_opt` prioritizing `Option <NullaryEnum>` and `Option.getD` scrutinees), wrapping user-facing tactics in `b2l_with_clean_error` so failures report the original goal.
2. **Uniform `autoParam` precondition defaults**:
   - Give generated algorithm preconditions (`precondition*`), invariant-bundle preconditions (`<param>Valid`, `entryStateValid`), and `lean-manual` `Assert:` proof binders `:= by b2l_assert` (and internal `ParseM` loop bounds `:= by b2l_bound`).
   - Omitted proof arguments at call sites and in `Challenge.lean` theorem statements are filled automatically by Lean's `autoParam` elaboration, while `theorems.py` only needs to match explicit hypotheses when an in-scope proof witness does not satisfy `b2l_assert` directly (or explicitly target binders without `autoParam`).
3. **Preserve flat early-return guards (`_consumed_branch_hyps` tracking)**:
   - Exclude `b2l_refine`, `decide`, and `rfl` from generic ambient-tactic detection when deciding whether an `if` needs `if branchCondition : (...)`, and instead track explicitly in `ExprCompiler._consumed_branch_hyps` (scoped per `if`) when a branch-local hypothesis is actually relied upon.
   - This prevents self-contained `by b2l_refine` calls (such as `.drop` or constant refinements) from indenting subsequent early-return statements under an `else` branch.
4. **Remove `pred_deps` / `inv_clause_deps` from Python and symbol manifests**:
   - Delete Python proof synthesis (`synthesize_call_proof_arg`, `impossible_sum_branch_proof`, `_refinement_simp_items`, `_project_invariant_hyp`, `h_init` builder) and manifest `pred_deps` serialization.

## Consequences

- `b2l/` loses roughly 1,100+ lines of brittle proof-string synthesis and manifest dependency plumbing while remaining strictly spec-agnostic.
- Generated Lean files (`Generated.lean`, `Challenge.lean`) become shorter, easier to audit alongside `.bs` prose, and free of positional `trivial` / `rfl` proof noise at call sites.
- Clean rebuild time of large downstream `Generated.lean` modules (`URL.Generated`) incurs a modest tactic-elaboration cost kept bounded by transitive constant scoping and fast-path arms.
- Hand-written `lean-manual` definitions whose `.bs` declarations start with `Assert:` steps (`Infra.asciiDecode`, etc.) should declare `:= by b2l_assert` on their trailing `Prop` parameters so callers and `Challenge.lean` omit proofs uniformly.
