# 4. Polymorphic parser and state-machine dialect in `Bikeshed2Lean`

Date: 2026-12-03
Updated: 2026-12-27

## Context

WHATWG parser algorithms (such as host parsing and the basic URL parser) share a pointer-based input model, non-fatal error recording, early failure/completion exits, and well-founded lexicographic state-machine termination proofs.
In the prior URL-only prototype (`ws-prose-to-lean-uniform/proofs/URL/Spec/Dialect.lean`), the parser and state-machine monads hardcoded `ValidationError`, `ParserState`, `URLRecord`, and URL-specific local fields (`buffer`, `atSignSeen`, `insideBrackets`, `passwordTokenSeen`), preventing reuse across other specifications.

## Considered Options

- **Generate a fresh dialect and tactic suite inside every spec's `Generated.lean`**: Avoids polymorphism, but duplicates hundreds of lines of Hoare-logic lemmas and termination tactics in every compiled spec.
- **Polymorphic `Bikeshed2Lean` Lake package parameterized by `(St Err Env : Type)`**: Factor `ParseOutcome Err α`, `ParseM Err`, `MonadParse Err`, `StepM St Err Env`, `runStateMachine`, compositional progress lemmas (`PreservesStatePtr`, `PreservesInputState`, `StrictlyBelow`, `AdvancesFrom`), and tactics (`spec_preserves_ptr`, `spec_preserves_state`, `spec_strictly_below`, `spec_advances`) into a single spec-agnostic Lean package imported by all compiled specs.
- **Fuel-bounded execution**: Eliminates termination tactics, but introduces non-spec fuel exhaustion branches that complicate equivalence proofs.

## Decision

We provide a polymorphic `Bikeshed2Lean` Lake package (`bikeshed2lean/lean/`) parameterized over state type `St`, error type `Err`, and local-environment struct `Env`.
Local state-machine variables are stored in a generated per-algorithm `Env` struct accessed via `getEnv` / `modifyEnv`, so a single set of `PreservesStatePtr` lemmas covers arbitrary spec-defined state machines with zero fuel and zero spec-specific identifiers in `Bikeshed2Lean`.
`StateMachineResult.toParseOutcome` projects a state-machine result and field extractor into `ParseOutcome Err α` so parser theorems can state success/error outcomes cleanly without repeating driver calls,
and `Bikeshed2Lean/ExistsUnique.lean` provides verbatim Mathlib4 `ExistsUnique` / `∃!` notation with zero Mathlib dependency for unique-parse-tree theorems.
Unused single-caller lookahead/skip-loop helpers (`hasTwoFollowing`, `forEachSkipLoop`) were removed from `Loop.lean` once indexed `While` loops with `Termination:` notes replaced them.
