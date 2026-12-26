module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Assert
public meta import Lean.Meta.Tactic.Cases
public meta import Lean.Meta.Tactic.Generalize
public meta import Lean.Meta.Tactic.Replace
public meta import Lean.Meta.Match.MatcherInfo
public meta import Lean.Meta.Reduce
public import Bikeshed2Lean.Loop
public import Bikeshed2Lean.Parse

/-!
# Polymorphic Well-Founded State-Machine Dialect (`StepM`)

Provides a spec-agnostic state-machine monad `StepM St Err Env`, well-founded driver
`runStateMachine`, compositional Hoare-logic progress lemmas (`PreservesStatePtr`,
`PreservesInputState`, `StrictlyBelow`, `AdvancesFrom`, `AdvancesAtMost`), invariant-carrying
driver (`InvWitness`, `runStateMachineInv`), and automated termination tactics
(`spec_preserves_ptr`, `spec_preserves_state`, `spec_strictly_below`, `spec_advances`)
parameterized over arbitrary state label type `St`, error type `Err`, and local environment
record `Env`.
-/

namespace Bikeshed2Lean

@[expose] public section

/-- Early-exit tag used by `StepM` to stop state-machine execution immediately. -/
inductive StepExit where
  /-- Normal early completion (specification prose `return` without failure). -/
  | done
  /-- Abnormal termination (specification prose `return failure`). -/
  | fail
  deriving DecidableEq, Repr

/-- Generic state carried by a pointer-driven state machine. -/
structure StateMachineState (St Err Env : Type) where
  /-- Current state-machine label. -/
  state : St
  /-- Algorithm-specific mutable local variables bundled into a record. -/
  env : Env
  /-- Input sequence of characters being scanned. -/
  input : List Char := []
  /-- Signed zero-based cursor index into `input` (`-1` means before the first character). -/
  pointer : Int := 0
  /-- Non-fatal errors recorded so far, in order. -/
  errors : List Err := []
  deriving Repr

/-- State-machine step monad parameterized by state label `St`, error type `Err`,
    and local environment record `Env`.
    Uses Lean's `ExceptT StepExit` for non-local jumps out of nested steps on both
    normal completion (`.done`) and failure (`.fail`). -/
abbrev StepM (St Err Env : Type) := ExceptT StepExit (StateM (StateMachineState St Err Env))

/-- `MonadParse` instance for `StepM`, delegating pointer/error fields to `StateMachineState`. -/
instance {St Err Env : Type} : MonadParse Err (StepM St Err Env) where
  recordError err := modify fun machineState =>
    { machineState with errors := machineState.errors ++ [err] }
  fail := throw .fail
  getParseState := do
    let machineState ← get
    pure {
      input := machineState.input,
      pointer := machineState.pointer,
      errors := machineState.errors,
    }
  modifyParseState update := modify fun machineState =>
    let updated := update {
      input := machineState.input,
      pointer := machineState.pointer,
      errors := machineState.errors,
    }
    {
      machineState with
      input := updated.input,
      pointer := updated.pointer,
      errors := updated.errors,
    }

/-- Outcome of running a state machine, retaining the final `env` even on failure. -/
structure StateMachineResult (Err Env : Type) where
  /-- `true` if the state machine completed normally, `false` if it returned failure. -/
  succeeded : Bool
  /-- Final local environment record at termination. -/
  env : Env
  /-- All non-fatal errors recorded during execution, in order. -/
  errors : List Err
  deriving Repr

/-- Convert a `StateMachineResult` into a `ParseOutcome` by extracting the output value on success. -/
def StateMachineResult.toParseOutcome {Error Env Value : Type} (extract : Env → Value)
    (result : StateMachineResult Error Env) : ParseOutcome Error Value :=
  ⟨if result.succeeded then some (extract result.env) else none, result.errors⟩

/-- Exit the state machine immediately with normal completion (`succeeded := true`).
    Uses `throw .done` on Lean's `ExceptT` as a non-local early-exit jump for normal
    completion—not an error. -/
def finish {St Err Env Result : Type} : StepM St Err Env Result := throw .done

/-- Read the full `StateMachineState` (`state`, `env`, `input`, `pointer`, `errors`). -/
def getMachineState {St Err Env : Type} : StepM St Err Env (StateMachineState St Err Env) := get

/-- Read the current state-machine label (`St`). -/
def getState {St Err Env : Type} : StepM St Err Env St := do pure (← get).state

/-- Transition the state machine to `nextState`. -/
def setState {St Err Env : Type} (nextState : St) : StepM St Err Env Unit :=
  modify fun machineState => { machineState with state := nextState }

/-- Read the current local environment record (`Env`). -/
def getEnv {St Err Env : Type} : StepM St Err Env Env := do pure (← get).env

/-- Replace the local environment record (`Env`) with `nextEnv`. -/
def setEnv {St Err Env : Type} (nextEnv : Env) : StepM St Err Env Unit :=
  modify fun machineState => { machineState with env := nextEnv }

/-- Update the local environment record (`Env`) using `update`. -/
def modifyEnv {St Err Env : Type} (update : Env → Env) : StepM St Err Env Unit :=
  modify fun machineState => { machineState with env := update machineState.env }

/-! ## Intrinsic Termination Infrastructure -/

/-- A `StepM` action satisfies `StepProgress rank` if every non-exiting execution preserves
    `input` and either strictly decreases `rank state` or preserves `rank state` without
    decreasing `pointer`. -/
def StepProgress {St Err Env : Type} (rank : St → Nat) (action : StepM St Err Env Unit) : Prop :=
  ∀ machineState nextState, action.run.run machineState = (.ok (), nextState) →
    nextState.input = machineState.input ∧
    (rank nextState.state < rank machineState.state ∨
      (rank nextState.state = rank machineState.state ∧ machineState.pointer ≤ nextState.pointer))

/-- State-indexed specialization of `StepProgress` for an individual state handler. -/
def StateStepProgress {St Err Env : Type} (rank : St → Nat) (state : St)
    (action : StepM St Err Env Unit) : Prop :=
  ∀ machineState nextState, machineState.state = state →
    action.run.run machineState = (.ok (), nextState) →
      nextState.input = machineState.input ∧
      (rank nextState.state < rank state ∨
        (rank nextState.state = rank state ∧ machineState.pointer ≤ nextState.pointer))

/-- Well-founded state-machine driver with an inline lexicographic step-progress termination
    proof (decreasing `(rank state, remaining input length)`) and no fallback branch. -/
def runStateMachine {St Err Env : Type} (rank : St → Nat) (step : StepM St Err Env Unit)
    (progressProof : StepProgress rank step) (machineState : StateMachineState St Err Env) :
    StateMachineResult Err Env :=
  match stepRun : step.run.run machineState with
  | (.error .done, nextState) =>
      { succeeded := true, env := nextState.env, errors := nextState.errors }
  | (.error .fail, nextState) =>
      { succeeded := false, env := nextState.env, errors := nextState.errors }
  | (.ok (), nextState) =>
      if atEnd : nextState.pointer ≥ (nextState.input.length : Int) then
        { succeeded := true, env := nextState.env, errors := nextState.errors }
      else
        have measureDecreases : Prod.Lex (· < ·) (· < ·)
            (rank nextState.state, (nextState.input.length - (nextState.pointer + 1)).toNat)
            (rank machineState.state, (machineState.input.length - machineState.pointer).toNat) := by
          have ⟨inputPreserved, stepOrder⟩ := progressProof machineState nextState stepRun
          rw [inputPreserved] at atEnd ⊢
          rcases stepOrder with rankDrops | ⟨rankSame, pointerLe⟩
          · exact Prod.Lex.left _ _ rankDrops
          · rw [rankSame]
            exact Prod.Lex.right _ (by omega)
        runStateMachine rank step progressProof { nextState with pointer := nextState.pointer + 1 }
termination_by (rank machineState.state, (machineState.input.length - machineState.pointer).toNat)
decreasing_by exact measureDecreases

/-! ## Compositional Hoare-Logic Progress Lemmas -/

/-- `action` preserves `input` and `state` and never decreases `pointer`. -/
def PreservesStatePtr {St Err Env Result : Type} (action : StepM St Err Env Result) : Prop :=
  ∀ machineState value nextState, action.run.run machineState = (.ok value, nextState) →
    nextState.input = machineState.input ∧
    nextState.state = machineState.state ∧
    machineState.pointer ≤ nextState.pointer

/-- `action` preserves `input` and `state` (`pointer` may change arbitrarily). -/
def PreservesInputState {St Err Env Result : Type} (action : StepM St Err Env Result) : Prop :=
  ∀ machineState value nextState, action.run.run machineState = (.ok value, nextState) →
    nextState.input = machineState.input ∧ nextState.state = machineState.state

/-- `action` preserves `input` and ensures `rank nextState.state < maxRank` whenever it returns `.ok`. -/
def StrictlyBelow {St Err Env Result : Type} (rank : St → Nat) (maxRank : Nat)
    (action : StepM St Err Env Result) : Prop :=
  ∀ machineState value nextState, action.run.run machineState = (.ok value, nextState) →
    nextState.input = machineState.input ∧ rank nextState.state < maxRank

/-- `action` preserves `input` and from any state with `rank machineState.state = maxRank`, either
    strictly decreases `rank` below `maxRank` or preserves `rank = maxRank` without decreasing `pointer`. -/
def AdvancesFrom {St Err Env Result : Type} (rank : St → Nat) (maxRank : Nat)
    (action : StepM St Err Env Result) : Prop :=
  ∀ machineState value nextState, rank machineState.state = maxRank →
    action.run.run machineState = (.ok value, nextState) →
      nextState.input = machineState.input ∧
      (rank nextState.state < maxRank ∨
        (rank nextState.state = maxRank ∧ machineState.pointer ≤ nextState.pointer))

/-- Derive `StateStepProgress` for `state` from `AdvancesFrom` at `rank state`. -/
theorem stateStepProgress_of_advancesFrom {St Err Env : Type} (rank : St → Nat) (state : St)
    (action : StepM St Err Env Unit) (advancesProof : AdvancesFrom rank (rank state) action) :
    StateStepProgress rank state action := by
  intro machineState nextState stateEq stepRun
  exact advancesProof machineState () nextState (by rw [stateEq]) stepRun

/-- Combine per-state `StateStepProgress` proofs into a whole-machine `StepProgress` proof. -/
theorem stepProgress_dispatch {St Err Env : Type} (rank : St → Nat)
    (dispatch : St → StepM St Err Env Unit)
    (handlerProof : ∀ state, StateStepProgress rank state (dispatch state)) :
    StepProgress rank (getState >>= dispatch) := by
  intro machineState nextState stepRun
  change (dispatch machineState.state).run.run machineState = (.ok (), nextState) at stepRun
  exact handlerProof machineState.state machineState nextState rfl stepRun

-- Atomic `PreservesStatePtr` lemmas

theorem preservesStatePtr_pure {St Err Env Result : Type} (value : Result) :
    PreservesStatePtr (pure value : StepM St Err Env Result) := by
  intro machineState outVal nextState stepRun
  change (Except.ok value, machineState) = (Except.ok outVal, nextState) at stepRun
  cases stepRun; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_recordError {St Err Env : Type} (err : Err) :
    PreservesStatePtr (MonadParse.recordError err : StepM St Err Env Unit) := by
  intro machineState _ nextState stepRun
  change (Except.ok (), { machineState with errors := machineState.errors ++ [err] }) =
    (Except.ok (), nextState) at stepRun
  cases stepRun; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_recordErrors {St Err Env : Type} (errors : List Err) :
    PreservesStatePtr (recordErrors errors : StepM St Err Env Unit) := by
  intro machineState _ nextState stepRun
  change (Except.ok (), { machineState with errors := machineState.errors ++ errors }) =
    (Except.ok (), nextState) at stepRun
  cases stepRun; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_warnIf {St Err Env : Type} (condition : Bool) (err : Err) :
    PreservesStatePtr (warnIf condition err : StepM St Err Env Unit) := by
  unfold warnIf
  split
  · exact preservesStatePtr_recordError err
  · exact preservesStatePtr_pure ()

theorem preservesStatePtr_getParseState {St Err Env : Type} :
    PreservesStatePtr (MonadParse.getParseState : StepM St Err Env (ParseState Err)) := by
  intro machineState outVal nextState stepRun
  change (Except.ok {
      input := machineState.input,
      pointer := machineState.pointer,
      errors := machineState.errors,
    }, machineState) = (Except.ok outVal, nextState) at stepRun
  cases stepRun; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_currentChar {St Err Env : Type} :
    PreservesStatePtr (currentChar : StepM St Err Env (Option Char)) := by
  intro machineState outVal nextState stepRun
  unfold currentChar at stepRun
  have ⟨parseState, midState, firstRun, secondRun⟩ : ∃ parseState midState,
      (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run machineState =
        (.ok parseState, midState) ∧
      ((if parseState.pointer < 0 then pure none else pure parseState.input[parseState.pointer.toNat]?) :
        StepM St Err Env (Option Char)).run.run midState = (.ok outVal, nextState) := by
    change (match (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run machineState with
            | (.ok parseState, midState) =>
                ((if parseState.pointer < 0 then pure none
                  else pure parseState.input[parseState.pointer.toNat]?) :
                  StepM St Err Env (Option Char)).run.run midState
            | (.error exitTag, midState) => (.error exitTag, midState)) = (.ok outVal, nextState) at stepRun
    cases getRun : (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run machineState with
    | mk outcome midState =>
        rw [getRun] at stepRun; cases outcome with
        | error _ => cases stepRun
        | ok parseState => exact ⟨parseState, midState, rfl, stepRun⟩
  have ⟨inputEq1, stateEq1, ptrLe1⟩ :=
    preservesStatePtr_getParseState machineState parseState midState firstRun
  split at secondRun
  · have ⟨inputEq2, stateEq2, ptrLe2⟩ :=
      preservesStatePtr_pure none midState outVal nextState secondRun
    exact ⟨inputEq2.trans inputEq1, stateEq2.trans stateEq1, Int.le_trans ptrLe1 ptrLe2⟩
  · have ⟨inputEq2, stateEq2, ptrLe2⟩ :=
      preservesStatePtr_pure parseState.input[parseState.pointer.toNat]? midState outVal nextState secondRun
    exact ⟨inputEq2.trans inputEq1, stateEq2.trans stateEq1, Int.le_trans ptrLe1 ptrLe2⟩

theorem preservesStatePtr_remaining {St Err Env : Type} :
    PreservesStatePtr (remaining : StepM St Err Env (List Char)) := by
  intro machineState outVal nextState stepRun
  unfold remaining at stepRun
  have ⟨parseState, midState, firstRun, secondRun⟩ : ∃ parseState midState,
      (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run machineState =
        (.ok parseState, midState) ∧
      ((if parseState.pointer < 0 then pure parseState.input
        else pure (parseState.input.drop (parseState.pointer.toNat + 1))) :
        StepM St Err Env (List Char)).run.run midState = (.ok outVal, nextState) := by
    change (match (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run machineState with
            | (.ok parseState, midState) =>
                ((if parseState.pointer < 0 then pure parseState.input
                  else pure (parseState.input.drop (parseState.pointer.toNat + 1))) :
                  StepM St Err Env (List Char)).run.run midState
            | (.error exitTag, midState) => (.error exitTag, midState)) = (.ok outVal, nextState) at stepRun
    cases getRun : (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run machineState with
    | mk outcome midState =>
        rw [getRun] at stepRun; cases outcome with
        | error _ => cases stepRun
        | ok parseState => exact ⟨parseState, midState, rfl, stepRun⟩
  have ⟨inputEq1, stateEq1, ptrLe1⟩ :=
    preservesStatePtr_getParseState machineState parseState midState firstRun
  split at secondRun
  · have ⟨inputEq2, stateEq2, ptrLe2⟩ :=
      preservesStatePtr_pure parseState.input midState outVal nextState secondRun
    exact ⟨inputEq2.trans inputEq1, stateEq2.trans stateEq1, Int.le_trans ptrLe1 ptrLe2⟩
  · have ⟨inputEq2, stateEq2, ptrLe2⟩ :=
      preservesStatePtr_pure (parseState.input.drop (parseState.pointer.toNat + 1))
        midState outVal nextState secondRun
    exact ⟨inputEq2.trans inputEq1, stateEq2.trans stateEq1, Int.le_trans ptrLe1 ptrLe2⟩

theorem preservesStatePtr_fromPointer {St Err Env : Type} :
    PreservesStatePtr (fromPointer : StepM St Err Env (List Char)) := by
  intro machineState outVal nextState stepRun
  unfold fromPointer at stepRun
  have ⟨parseState, midState, firstRun, secondRun⟩ : ∃ parseState midState,
      (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run machineState =
        (.ok parseState, midState) ∧
      ((if parseState.pointer < 0 then pure parseState.input
        else pure (parseState.input.drop parseState.pointer.toNat)) :
        StepM St Err Env (List Char)).run.run midState = (.ok outVal, nextState) := by
    change (match (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run machineState with
            | (.ok parseState, midState) =>
                ((if parseState.pointer < 0 then pure parseState.input
                  else pure (parseState.input.drop parseState.pointer.toNat)) :
                  StepM St Err Env (List Char)).run.run midState
            | (.error exitTag, midState) => (.error exitTag, midState)) = (.ok outVal, nextState) at stepRun
    cases getRun : (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run machineState with
    | mk outcome midState =>
        rw [getRun] at stepRun; cases outcome with
        | error _ => cases stepRun
        | ok parseState => exact ⟨parseState, midState, rfl, stepRun⟩
  have ⟨inputEq1, stateEq1, ptrLe1⟩ :=
    preservesStatePtr_getParseState machineState parseState midState firstRun
  split at secondRun
  · have ⟨inputEq2, stateEq2, ptrLe2⟩ :=
      preservesStatePtr_pure parseState.input midState outVal nextState secondRun
    exact ⟨inputEq2.trans inputEq1, stateEq2.trans stateEq1, Int.le_trans ptrLe1 ptrLe2⟩
  · have ⟨inputEq2, stateEq2, ptrLe2⟩ :=
      preservesStatePtr_pure (parseState.input.drop parseState.pointer.toNat)
        midState outVal nextState secondRun
    exact ⟨inputEq2.trans inputEq1, stateEq2.trans stateEq1, Int.le_trans ptrLe1 ptrLe2⟩

theorem preservesStatePtr_increasePointer {St Err Env : Type} (count : Nat) :
    PreservesStatePtr (increasePointer count : StepM St Err Env Unit) := by
  intro machineState _ nextState stepRun
  change (Except.ok (), { machineState with pointer := machineState.pointer + (count : Int) }) =
    (Except.ok (), nextState) at stepRun
  cases stepRun; exact ⟨rfl, rfl, by dsimp only; omega⟩

theorem preservesStatePtr_getMachineState {St Err Env : Type} :
    PreservesStatePtr (getMachineState : StepM St Err Env (StateMachineState St Err Env)) := by
  intro machineState outVal nextState stepRun
  change (Except.ok machineState, machineState) = (Except.ok outVal, nextState) at stepRun
  cases stepRun; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_get {St Err Env : Type} :
    PreservesStatePtr (get : StepM St Err Env (StateMachineState St Err Env)) := by
  intro machineState outVal nextState stepRun
  change (Except.ok machineState, machineState) = (Except.ok outVal, nextState) at stepRun
  cases stepRun; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_getState {St Err Env : Type} :
    PreservesStatePtr (getState : StepM St Err Env St) := by
  intro machineState _ nextState stepRun
  change (Except.ok machineState.state, machineState) = (Except.ok _, nextState) at stepRun
  cases stepRun; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_getEnv {St Err Env : Type} :
    PreservesStatePtr (getEnv : StepM St Err Env Env) := by
  intro machineState _ nextState stepRun
  change (Except.ok machineState.env, machineState) = (Except.ok _, nextState) at stepRun
  cases stepRun; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_setEnv {St Err Env : Type} (nextEnv : Env) :
    PreservesStatePtr (setEnv nextEnv : StepM St Err Env Unit) := by
  intro machineState _ nextState stepRun
  change (Except.ok (), { machineState with env := nextEnv }) = (Except.ok (), nextState) at stepRun
  cases stepRun; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_modifyEnv {St Err Env : Type} (update : Env → Env) :
    PreservesStatePtr (modifyEnv update : StepM St Err Env Unit) := by
  intro machineState _ nextState stepRun
  change (Except.ok (), { machineState with env := update machineState.env }) =
    (Except.ok (), nextState) at stepRun
  cases stepRun; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_fail {St Err Env Result : Type} :
    PreservesStatePtr (MonadParse.fail : StepM St Err Env Result) := by
  intro machineState outVal nextState stepRun
  change (Except.error StepExit.fail, machineState) = (Except.ok outVal, nextState) at stepRun
  cases stepRun

theorem preservesStatePtr_finish {St Err Env Result : Type} :
    PreservesStatePtr (finish : StepM St Err Env Result) := by
  intro machineState outVal nextState stepRun
  change (Except.error StepExit.done, machineState) = (Except.ok outVal, nextState) at stepRun
  cases stepRun

-- Atomic `PreservesInputState` lemmas

theorem preservesInputState_of_preservesStatePtr {St Err Env Result : Type}
    {action : StepM St Err Env Result} (statePtrProof : PreservesStatePtr action) :
    PreservesInputState action := by
  intro machineState value nextState stepRun
  have ⟨inputEq, stateEq, _⟩ := statePtrProof machineState value nextState stepRun
  exact ⟨inputEq, stateEq⟩

theorem preservesInputState_decreasePointer {St Err Env : Type} (count : Nat) :
    PreservesInputState (decreasePointer count : StepM St Err Env Unit) := by
  intro machineState _ nextState stepRun
  change (Except.ok (), { machineState with pointer := machineState.pointer - (count : Int) }) =
    (Except.ok (), nextState) at stepRun
  cases stepRun; exact ⟨rfl, rfl⟩

theorem preservesInputState_startOver {St Err Env : Type} :
    PreservesInputState (startOver : StepM St Err Env Unit) := by
  intro machineState _ nextState stepRun
  change (Except.ok (), { machineState with pointer := -1 }) = (Except.ok (), nextState) at stepRun
  cases stepRun; exact ⟨rfl, rfl⟩

-- Atomic `StrictlyBelow` lemmas

theorem strictlyBelow_fail {St Err Env Result : Type} (rank : St → Nat) (maxRank : Nat) :
    StrictlyBelow rank maxRank (MonadParse.fail : StepM St Err Env Result) := by
  intro machineState outVal nextState stepRun
  change (Except.error StepExit.fail, machineState) = (Except.ok outVal, nextState) at stepRun
  cases stepRun

theorem strictlyBelow_finish {St Err Env Result : Type} (rank : St → Nat) (maxRank : Nat) :
    StrictlyBelow rank maxRank (finish : StepM St Err Env Result) := by
  intro machineState outVal nextState stepRun
  change (Except.error StepExit.done, machineState) = (Except.ok outVal, nextState) at stepRun
  cases stepRun

theorem strictlyBelow_setState {St Err Env : Type} (rank : St → Nat) (maxRank : Nat) (nextLabel : St)
    (rankDrops : rank nextLabel < maxRank) :
    StrictlyBelow rank maxRank (setState nextLabel : StepM St Err Env Unit) := by
  intro machineState _ nextState stepRun
  change (Except.ok (), { machineState with state := nextLabel }) =
    (Except.ok (), nextState) at stepRun
  cases stepRun; exact ⟨rfl, rankDrops⟩

-- Compositional rules for `Bind`, `ite`, and `dite`

private theorem stepM_bind_ok {St Err Env Result Next : Type}
    {action : StepM St Err Env Result} {cont : Result → StepM St Err Env Next}
    {machineState finalState : StateMachineState St Err Env} {outVal : Next}
    (bindRun : (action >>= cont).run.run machineState = (.ok outVal, finalState)) :
    ∃ value midState, action.run.run machineState = (.ok value, midState) ∧
      (cont value).run.run midState = (.ok outVal, finalState) := by
  dsimp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
    StateT.bind, StateT.run, pure, StateT.pure] at bindRun
  cases firstRun : action.run.run machineState with
  | mk outcome midState =>
      dsimp only [ExceptT.run, StateT.run] at firstRun
      rw [firstRun] at bindRun
      cases outcome with
      | error _ => cases bindRun
      | ok value => exact ⟨value, midState, rfl, bindRun⟩

theorem advancesFrom_of_preservesStatePtr {St Err Env Result : Type}
    (rank : St → Nat) (maxRank : Nat)
    {action : StepM St Err Env Result} (statePtrProof : PreservesStatePtr action) :
    AdvancesFrom rank maxRank action := by
  intro machineState value nextState rankEq stepRun
  have ⟨inputEq, stateEq, ptrLe⟩ := statePtrProof machineState value nextState stepRun
  exact ⟨inputEq, Or.inr ⟨by rw [stateEq, rankEq], ptrLe⟩⟩

theorem advancesFrom_of_strictlyBelow {St Err Env Result : Type}
    (rank : St → Nat) (maxRank : Nat)
    {action : StepM St Err Env Result} (belowProof : StrictlyBelow rank maxRank action) :
    AdvancesFrom rank maxRank action := by
  intro machineState value nextState _ stepRun
  have ⟨inputEq, rankDrops⟩ := belowProof machineState value nextState stepRun
  exact ⟨inputEq, Or.inl rankDrops⟩

theorem advancesFrom_bind_preserves {St Err Env Result Next : Type}
    (rank : St → Nat) (maxRank : Nat)
    {action : StepM St Err Env Result} {cont : Result → StepM St Err Env Next}
    (actionProof : PreservesStatePtr action)
    (contProof : ∀ value, AdvancesFrom rank maxRank (cont value)) :
    AdvancesFrom rank maxRank (action >>= cont) := by
  intro machineState outVal finalState rankEq bindRun
  obtain ⟨value, midState, firstRun, secondRun⟩ := stepM_bind_ok bindRun
  have ⟨inputEq1, stateEq1, ptrLe1⟩ := actionProof machineState value midState firstRun
  have ⟨inputEq2, stepOrder2⟩ :=
    contProof value midState outVal finalState (by rw [stateEq1, rankEq]) secondRun
  refine ⟨inputEq2.trans inputEq1, ?_⟩
  rcases stepOrder2 with rankDrops | ⟨rankSame, ptrLe2⟩
  · exact Or.inl rankDrops
  · exact Or.inr ⟨rankSame, Int.le_trans ptrLe1 ptrLe2⟩

theorem advancesFrom_bind_advances_preserves {St Err Env Result Next : Type}
    (rank : St → Nat) (maxRank : Nat)
    {action : StepM St Err Env Result} {cont : Result → StepM St Err Env Next}
    (actionProof : AdvancesFrom rank maxRank action)
    (contProof : ∀ value, PreservesStatePtr (cont value)) :
    AdvancesFrom rank maxRank (action >>= cont) := by
  intro machineState outVal finalState rankEq bindRun
  obtain ⟨value, midState, firstRun, secondRun⟩ := stepM_bind_ok bindRun
  have ⟨inputEq1, stepOrder1⟩ := actionProof machineState value midState rankEq firstRun
  have ⟨inputEq2, stateEq2, ptrLe2⟩ := contProof value midState outVal finalState secondRun
  refine ⟨inputEq2.trans inputEq1, ?_⟩
  rcases stepOrder1 with rankDrops | ⟨rankSame, ptrLe1⟩
  · exact Or.inl (by rw [stateEq2]; exact rankDrops)
  · exact Or.inr ⟨by rw [stateEq2]; exact rankSame, Int.le_trans ptrLe1 ptrLe2⟩

theorem strictlyBelow_bind_left {St Err Env Result Next : Type}
    (rank : St → Nat) (maxRank : Nat)
    {action : StepM St Err Env Result} {cont : Result → StepM St Err Env Next}
    (actionProof : PreservesInputState action)
    (contProof : ∀ value, StrictlyBelow rank maxRank (cont value)) :
    StrictlyBelow rank maxRank (action >>= cont) := by
  intro machineState outVal finalState bindRun
  obtain ⟨value, midState, firstRun, secondRun⟩ := stepM_bind_ok bindRun
  have ⟨inputEq1, _⟩ := actionProof machineState value midState firstRun
  have ⟨inputEq2, rankDrops2⟩ := contProof value midState outVal finalState secondRun
  exact ⟨inputEq2.trans inputEq1, rankDrops2⟩

theorem strictlyBelow_bind_right {St Err Env Result Next : Type}
    (rank : St → Nat) (maxRank : Nat)
    {action : StepM St Err Env Result} {cont : Result → StepM St Err Env Next}
    (actionProof : StrictlyBelow rank maxRank action)
    (contProof : ∀ value, PreservesInputState (cont value)) :
    StrictlyBelow rank maxRank (action >>= cont) := by
  intro machineState outVal finalState bindRun
  obtain ⟨value, midState, firstRun, secondRun⟩ := stepM_bind_ok bindRun
  have ⟨inputEq1, rankDrops1⟩ := actionProof machineState value midState firstRun
  have ⟨inputEq2, stateEq2⟩ := contProof value midState outVal finalState secondRun
  exact ⟨inputEq2.trans inputEq1, by rw [stateEq2]; exact rankDrops1⟩

theorem strictlyBelow_bind_both {St Err Env Result Next : Type}
    (rank : St → Nat) (maxRank : Nat)
    {action : StepM St Err Env Result} {cont : Result → StepM St Err Env Next}
    (actionProof : StrictlyBelow rank maxRank action)
    (contProof : ∀ value, StrictlyBelow rank maxRank (cont value)) :
    StrictlyBelow rank maxRank (action >>= cont) := by
  intro machineState outVal finalState bindRun
  obtain ⟨value, midState, firstRun, secondRun⟩ := stepM_bind_ok bindRun
  have ⟨inputEq1, _⟩ := actionProof machineState value midState firstRun
  have ⟨inputEq2, rankDrops2⟩ := contProof value midState outVal finalState secondRun
  exact ⟨inputEq2.trans inputEq1, rankDrops2⟩

theorem preservesStatePtr_bind {St Err Env Result Next : Type}
    {action : StepM St Err Env Result} {cont : Result → StepM St Err Env Next}
    (actionProof : PreservesStatePtr action)
    (contProof : ∀ value, PreservesStatePtr (cont value)) :
    PreservesStatePtr (action >>= cont) := by
  intro machineState outVal finalState bindRun
  obtain ⟨value, midState, firstRun, secondRun⟩ := stepM_bind_ok bindRun
  have ⟨inputEq1, stateEq1, ptrLe1⟩ := actionProof machineState value midState firstRun
  have ⟨inputEq2, stateEq2, ptrLe2⟩ := contProof value midState outVal finalState secondRun
  exact ⟨inputEq2.trans inputEq1, stateEq2.trans stateEq1, Int.le_trans ptrLe1 ptrLe2⟩

theorem preservesInputState_bind {St Err Env Result Next : Type}
    {action : StepM St Err Env Result} {cont : Result → StepM St Err Env Next}
    (actionProof : PreservesInputState action)
    (contProof : ∀ value, PreservesInputState (cont value)) :
    PreservesInputState (action >>= cont) := by
  intro machineState outVal finalState bindRun
  obtain ⟨value, midState, firstRun, secondRun⟩ := stepM_bind_ok bindRun
  have ⟨inputEq1, stateEq1⟩ := actionProof machineState value midState firstRun
  have ⟨inputEq2, stateEq2⟩ := contProof value midState outVal finalState secondRun
  exact ⟨inputEq2.trans inputEq1, stateEq2.trans stateEq1⟩

theorem preservesStatePtr_ite {St Err Env Result : Type} {cond : Prop} [Decidable cond]
    {thenBranch elseBranch : StepM St Err Env Result}
    (thenProof : PreservesStatePtr thenBranch) (elseProof : PreservesStatePtr elseBranch) :
    PreservesStatePtr (if cond then thenBranch else elseBranch) := by
  split <;> assumption

theorem preservesStatePtr_dite {St Err Env Result : Type} {cond : Prop} [Decidable cond]
    {thenBranch : cond → StepM St Err Env Result}
    {elseBranch : ¬ cond → StepM St Err Env Result}
    (thenProof : ∀ condTrue, PreservesStatePtr (thenBranch condTrue))
    (elseProof : ∀ condFalse, PreservesStatePtr (elseBranch condFalse)) :
    PreservesStatePtr (if condProof : cond then thenBranch condProof else elseBranch condProof) := by
  split
  · exact thenProof _
  · exact elseProof _

theorem preservesInputState_ite {St Err Env Result : Type} {cond : Prop} [Decidable cond]
    {thenBranch elseBranch : StepM St Err Env Result}
    (thenProof : PreservesInputState thenBranch) (elseProof : PreservesInputState elseBranch) :
    PreservesInputState (if cond then thenBranch else elseBranch) := by
  split <;> assumption

theorem preservesInputState_dite {St Err Env Result : Type} {cond : Prop} [Decidable cond]
    {thenBranch : cond → StepM St Err Env Result}
    {elseBranch : ¬ cond → StepM St Err Env Result}
    (thenProof : ∀ condTrue, PreservesInputState (thenBranch condTrue))
    (elseProof : ∀ condFalse, PreservesInputState (elseBranch condFalse)) :
    PreservesInputState (if condProof : cond then thenBranch condProof else elseBranch condProof) := by
  split
  · exact thenProof _
  · exact elseProof _

theorem strictlyBelow_ite {St Err Env Result : Type} (rank : St → Nat) (maxRank : Nat)
    {cond : Prop} [Decidable cond] {thenBranch elseBranch : StepM St Err Env Result}
    (thenProof : StrictlyBelow rank maxRank thenBranch)
    (elseProof : StrictlyBelow rank maxRank elseBranch) :
    StrictlyBelow rank maxRank (if cond then thenBranch else elseBranch) := by
  split <;> assumption

theorem strictlyBelow_dite {St Err Env Result : Type} (rank : St → Nat) (maxRank : Nat)
    {cond : Prop} [Decidable cond]
    {thenBranch : cond → StepM St Err Env Result}
    {elseBranch : ¬ cond → StepM St Err Env Result}
    (thenProof : ∀ condTrue, StrictlyBelow rank maxRank (thenBranch condTrue))
    (elseProof : ∀ condFalse, StrictlyBelow rank maxRank (elseBranch condFalse)) :
    StrictlyBelow rank maxRank
      (if condProof : cond then thenBranch condProof else elseBranch condProof) := by
  split
  · exact thenProof _
  · exact elseProof _

theorem advancesFrom_ite {St Err Env Result : Type} (rank : St → Nat) (maxRank : Nat)
    {cond : Prop} [Decidable cond] {thenBranch elseBranch : StepM St Err Env Result}
    (thenProof : AdvancesFrom rank maxRank thenBranch)
    (elseProof : AdvancesFrom rank maxRank elseBranch) :
    AdvancesFrom rank maxRank (if cond then thenBranch else elseBranch) := by
  split <;> assumption

theorem advancesFrom_dite {St Err Env Result : Type} (rank : St → Nat) (maxRank : Nat)
    {cond : Prop} [Decidable cond]
    {thenBranch : cond → StepM St Err Env Result}
    {elseBranch : ¬ cond → StepM St Err Env Result}
    (thenProof : ∀ condTrue, AdvancesFrom rank maxRank (thenBranch condTrue))
    (elseProof : ∀ condFalse, AdvancesFrom rank maxRank (elseBranch condFalse)) :
    AdvancesFrom rank maxRank
      (if condProof : cond then thenBranch condProof else elseBranch condProof) := by
  split
  · exact thenProof _
  · exact elseProof _

/-- `action` preserves `input`, and from any state with `rank machineState.state ≤ maxRank`,
    either ends with `rank nextState.state < maxRank` or keeps
    `rank nextState.state = rank machineState.state = maxRank` without decreasing `pointer`.
    Unlike `AdvancesFrom`, `AdvancesAtMost` is directly closed under sequential `bind`. -/
def AdvancesAtMost {St Err Env Result : Type} (rank : St → Nat) (maxRank : Nat)
    (action : StepM St Err Env Result) : Prop :=
  ∀ machineState value nextState, rank machineState.state ≤ maxRank →
    action.run.run machineState = (.ok value, nextState) →
      nextState.input = machineState.input ∧
      (rank nextState.state < maxRank ∨
        (rank nextState.state = maxRank ∧
          rank machineState.state = maxRank ∧
          machineState.pointer ≤ nextState.pointer))

/-- Derive `StateStepProgress` for `state` from `AdvancesAtMost` at `rank state`. -/
theorem stateStepProgress_of_advancesAtMost {St Err Env : Type} (rank : St → Nat) (state : St)
    (action : StepM St Err Env Unit) (advancesProof : AdvancesAtMost rank (rank state) action) :
    StateStepProgress rank state action := by
  intro machineState nextState stateEq stepRun
  have ⟨inputEq, stepOrder⟩ :=
    advancesProof machineState () nextState (by rw [stateEq]; exact Nat.le_refl _) stepRun
  refine ⟨inputEq, ?_⟩
  rcases stepOrder with rankDrops | ⟨rankSame, _, ptrLe⟩
  · exact Or.inl rankDrops
  · exact Or.inr ⟨rankSame, ptrLe⟩

theorem advancesAtMost_of_preservesStatePtr {St Err Env Result : Type}
    (rank : St → Nat) (maxRank : Nat)
    {action : StepM St Err Env Result} (statePtrProof : PreservesStatePtr action) :
    AdvancesAtMost rank maxRank action := by
  intro machineState value nextState rankLe stepRun
  have ⟨inputEq, stateEq, ptrLe⟩ := statePtrProof machineState value nextState stepRun
  refine ⟨inputEq, ?_⟩
  by_cases rankLt : rank machineState.state < maxRank
  · exact Or.inl (by rw [stateEq]; exact rankLt)
  · have rankEq : rank machineState.state = maxRank := Nat.le_antisymm rankLe (Nat.not_lt.mp rankLt)
    exact Or.inr ⟨by rw [stateEq, rankEq], rankEq, ptrLe⟩

theorem advancesAtMost_of_strictlyBelow {St Err Env Result : Type}
    (rank : St → Nat) (maxRank : Nat)
    {action : StepM St Err Env Result} (belowProof : StrictlyBelow rank maxRank action) :
    AdvancesAtMost rank maxRank action := by
  intro machineState value nextState _ stepRun
  have ⟨inputEq, rankDrops⟩ := belowProof machineState value nextState stepRun
  exact ⟨inputEq, Or.inl rankDrops⟩

theorem advancesAtMost_ite {St Err Env Result : Type} (rank : St → Nat) (maxRank : Nat)
    {cond : Prop} [Decidable cond] {thenBranch elseBranch : StepM St Err Env Result}
    (thenProof : AdvancesAtMost rank maxRank thenBranch)
    (elseProof : AdvancesAtMost rank maxRank elseBranch) :
    AdvancesAtMost rank maxRank (if cond then thenBranch else elseBranch) := by
  split <;> assumption

theorem advancesAtMost_dite {St Err Env Result : Type} (rank : St → Nat) (maxRank : Nat)
    {cond : Prop} [Decidable cond]
    {thenBranch : cond → StepM St Err Env Result}
    {elseBranch : ¬ cond → StepM St Err Env Result}
    (thenProof : ∀ condTrue, AdvancesAtMost rank maxRank (thenBranch condTrue))
    (elseProof : ∀ condFalse, AdvancesAtMost rank maxRank (elseBranch condFalse)) :
    AdvancesAtMost rank maxRank
      (if condProof : cond then thenBranch condProof else elseBranch condProof) := by
  split
  · exact thenProof _
  · exact elseProof _

theorem advancesAtMost_bind {St Err Env Result Next : Type}
    (rank : St → Nat) (maxRank : Nat)
    {action : StepM St Err Env Result} {cont : Result → StepM St Err Env Next}
    (actionProof : AdvancesAtMost rank maxRank action)
    (contProof : ∀ value, AdvancesAtMost rank maxRank (cont value)) :
    AdvancesAtMost rank maxRank (action >>= cont) := by
  intro machineState outVal finalState rankLe bindRun
  obtain ⟨value, midState, firstRun, secondRun⟩ := stepM_bind_ok bindRun
  have ⟨inputEq1, stepOrder1⟩ := actionProof machineState value midState rankLe firstRun
  rcases stepOrder1 with rankDrops1 | ⟨rankEq1, rankEq0, ptrLe1⟩
  · have ⟨inputEq2, stepOrder2⟩ :=
      contProof value midState outVal finalState (Nat.le_of_lt rankDrops1) secondRun
    refine ⟨inputEq2.trans inputEq1, ?_⟩
    rcases stepOrder2 with rankDrops2 | ⟨_, midRankEq, _⟩
    · exact Or.inl rankDrops2
    · exact absurd midRankEq (Nat.ne_of_lt rankDrops1)
  · have ⟨inputEq2, stepOrder2⟩ :=
      contProof value midState outVal finalState (by omega) secondRun
    refine ⟨inputEq2.trans inputEq1, ?_⟩
    rcases stepOrder2 with rankDrops2 | ⟨rankEq2, _, ptrLe2⟩
    · exact Or.inl rankDrops2
    · exact Or.inr ⟨rankEq2, rankEq0, Int.le_trans ptrLe1 ptrLe2⟩

/-- Total structural `for each` loop inside `StepM` supporting `continue` (`continue_`) and `break` (`stop`).
`LoopStep.ret ()` and `LoopStep.stop ()` behave identically here: both exit *only this inner
`forEachStepM` loop*, not the enclosing state machine (which exits early via `finish` or aborts via `fail`). -/
def forEachStepM {St Err Env Elem : Type} (items : List Elem)
    (body : Elem → StepM St Err Env (LoopStep Unit Unit)) : StepM St Err Env Unit :=
  match items with
  | [] => pure ()
  | item :: rest => do
      match ← body item with
      | .continue_ () => forEachStepM rest body
      | .stop () => pure ()
      | .ret () => pure ()

/-- A `forEachStepM` loop preserves `input`, `state`, and pointer monotonicity when each iteration does. -/
theorem preservesStatePtr_forEachStepM {St Err Env Elem : Type} (items : List Elem)
    (body : Elem → StepM St Err Env (LoopStep Unit Unit))
    (bodyProof : ∀ item, PreservesStatePtr (body item)) :
    PreservesStatePtr (forEachStepM items body) := by
  induction items with
  | nil => exact preservesStatePtr_pure ()
  | cons item rest restProof =>
      dsimp only [forEachStepM]
      apply preservesStatePtr_bind (bodyProof item)
      intro step
      cases step with
      | continue_ _ => exact restProof
      | stop _ => exact preservesStatePtr_pure ()
      | ret _ => exact preservesStatePtr_pure ()

theorem advancesAtMost_bind_preserves {St Err Env Result Next : Type}
    (rank : St → Nat) (maxRank : Nat)
    {action : StepM St Err Env Result} {cont : Result → StepM St Err Env Next}
    (actionProof : PreservesStatePtr action)
    (contProof : ∀ value, AdvancesAtMost rank maxRank (cont value)) :
    AdvancesAtMost rank maxRank (action >>= cont) :=
  advancesAtMost_bind rank maxRank (advancesAtMost_of_preservesStatePtr rank maxRank actionProof) contProof

end

/-!
## Internal Proof-Automation Tactics (Proof Engineers Only)

Everything below this line (`meta section`) is internal Lean tactic automation used to discharge
state-machine termination (`*_progress` / `*_advances`) proofs automatically.
Web spec editors auditing runtime behavior can safely skip the rest of this file.
-/

public meta section

/-- Automated tactic to discharge `PreservesStatePtr` goals on `StepM` terms. -/
syntax "spec_preserves_ptr" : tactic
/-- Automated tactic to discharge `PreservesInputState` goals on `StepM` terms. -/
syntax "spec_preserves_state" : tactic
/-- Automated tactic to discharge `StrictlyBelow` goals on `StepM` terms. -/
syntax "spec_strictly_below" : tactic
/-- Automated tactic to discharge `AdvancesFrom` / `AdvancesAtMost` / `StateStepProgress` goals on `StepM` terms. -/
syntax "spec_advances" : tactic

section ProgressTactics

open Lean Meta Elab Tactic

/-- Unfold a head local `let`-bound join point once (used inside `step_peel_let` when caching `_joinPointHyp_*`). -/
elab "step_unfold_jp_once" : tactic => withMainContext do
  let tgt ← getMainTarget
  let some action := tgt.getAppArgs.back? | failure
  let fn := action.getAppFn
  let .fvar fid := fn | failure
  let some ldecl := (← getLCtx).find? fid | failure
  let some val := ldecl.value? | failure
  let action' := val.beta action.getAppArgs
  let args := tgt.getAppArgs
  let tgt' := mkAppN tgt.getAppFn (args.set! (args.size - 1) action')
  replaceMainGoal [← (← getMainGoal).change tgt']

/-- Unfold a head local `let`-bound join point ONLY if it was not already cached. -/
elab "step_unfold_jp" : tactic => withMainContext do
  let tgt ← getMainTarget
  let some action := tgt.getAppArgs.back? | failure
  let fn := action.getAppFn
  let .fvar fid := fn | failure
  let lctx ← getLCtx
  if lctx.findFromUserName? (Name.mkSimple s!"_joinPointHyp_{fid.name}") |>.isSome then failure
  let some ldecl := lctx.find? fid | failure
  let some val := ldecl.value? | failure
  let action' := val.beta action.getAppArgs
  let args := tgt.getAppArgs
  let tgt' := mkAppN tgt.getAppFn (args.set! (args.size - 1) action')
  replaceMainGoal [← (← getMainGoal).change tgt']

/-- Apply a cached `∀ x, Pred (jp x)` join-point hypothesis in O(1) via name lookup. -/
elab "step_use_jp_cache" : tactic => withMainContext do
  let tgt ← getMainTarget
  let some action := tgt.getAppArgs.back? | failure
  let fn := action.getAppFn
  let .fvar fid := fn | failure
  let args := action.getAppArgs
  if args.isEmpty then failure
  let hypName := Name.mkSimple s!"_joinPointHyp_{fid.name}"
  let some ldecl := (← getLCtx).findFromUserName? hypName | failure
  let pf := mkAppN ldecl.toExpr args
  let pfTy ← inferType pf
  if ← withReducible (isDefEq pfTy tgt) then
    (← getMainGoal).assign pf
    replaceMainGoal []
    return
  failure

/-- Duplicate every `Prop` hypothesis in the local context as a fresh non-dependent hypothesis,
    allowing `simp` / `simp_all` to simplify hypotheses that later `let`s or proofs depend on. -/
elab "dup_prop_hyps" : tactic => do
  let hyps ← withMainContext do
    let mut arr : Array (Name × Expr × Expr) := #[]
    let mut idx : Nat := 0
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail || ldecl.isAuxDecl then continue
      if ldecl.userName.toString.startsWith "_dup_" then continue
      if ← isProp ldecl.type then
        idx := idx + 1
        arr := arr.push (Name.mkSimple s!"_dup_{idx}", ldecl.type, ldecl.toExpr)
    return arr
  for (nm, ty, val) in hyps do
    let goal ← getMainGoal
    let goal1 ← goal.assert nm ty val
    let (_, goal2) ← goal1.intro1P
    replaceMainGoal [goal2]

/-- Split ONLY a head `match` / `casesOn` on the `StepM` argument via `cases` and reduce the head matcher in O(1). -/
elab "step_cases_head" : tactic => withMainContext do
  let tgt ← getMainTarget
  let some action := tgt.getAppArgs.back? | failure
  let fn := action.getAppFn
  let some cName := fn.constName? | failure
  let env ← Lean.getEnv
  let discrOpt : Option Expr ←
    if let some info ← getMatcherInfo? cName then
      let idx := info.getFirstDiscrPos
      pure action.getAppArgs[idx]?
    else if isCasesOnRecursor env cName then
      let args := action.getAppArgs
      pure args[args.size - 2]?
    else
      pure none
  let some discr := discrOpt | failure
  let rawGoals ←
    if let .fvar fid := discr then
      let gs ← (← getMainGoal).cases fid
      pure (gs.map (·.mvarId)).toList
    else
      let goal ← getMainGoal
      let (fids, g1) ← goal.generalize #[{ expr := discr }]
      let some fid := fids[0]? | failure
      let gs ← g1.cases fid
      pure (gs.map (·.mvarId)).toList
  let mut reducedGoals : List MVarId := []
  for goal in rawGoals do
    let goal' ← goal.withContext do
      let goalType ← goal.getType
      let tArgs := goalType.getAppArgs
      if let some branchAction := tArgs.back? then
        match ← withReducible (reduceMatcher? branchAction) with
        | .reduced branchAction' =>
          let goalType' := mkAppN goalType.getAppFn (tArgs.set! (tArgs.size - 1) branchAction')
          goal.change goalType'
        | _ =>
          let branchAction' ← withReducible (whnfCore branchAction)
          if branchAction' != branchAction then
            let goalType' := mkAppN goalType.getAppFn (tArgs.set! (tArgs.size - 1) branchAction')
            goal.change goalType'
          else
            pure goal
      else
        pure goal
    reducedGoals := reducedGoals ++ [goal']
  replaceMainGoal reducedGoals

/-- Peel a single head `let`/`have` from the `StepM` argument into the local context without zeta-expanding;
    if it is a `do`-elaborator join point (`__do_jp*`), prove and cache the current progress predicate for it once. -/
elab "step_peel_let" : tactic => do
  let (peeledFid, fnName, tgtArgs) ← withMainContext do
    let tgt ← getMainTarget
    let args := tgt.getAppArgs
    let some action := args.back? | failure
    let .letE letName ty val body _ := action | failure
    let goal ← getMainGoal
    let origGoals ← getGoals
    let (newGoal, fid) ← withLetDecl letName ty val fun fvar => do
      let action' := body.instantiate1 fvar
      let tgt' := mkAppN tgt.getAppFn (args.set! (args.size - 1) action')
      let mvar ← mkFreshExprSyntheticOpaqueMVar tgt'
      let pf ← mkLetFVars #[fvar] mvar
      goal.assign pf
      return (mvar.mvarId!, fvar.fvarId!)
    setGoals (newGoal :: origGoals.tail!)
    return (fid, tgt.getAppFn.constName?, args)
  withMainContext do
    let some jp := (← getLCtx).find? peeledFid | return
    if !jp.userName.toString.startsWith "__do_jp" then return
    let jpTy ← withReducible (whnf jp.type)
    let .forallE xName xDom body _ := jpTy | return
    if !body.isAppOf ``StepM then return
    let goal ← getMainGoal
    let hypName := Name.mkSimple s!"_joinPointHyp_{peeledFid.name}"
    let (propBuilder, tac) : (Expr → MetaM Expr) × TSyntax `tactic ←
      if fnName == some ``PreservesStatePtr then
        pure ((fun app => mkAppM ``PreservesStatePtr #[app]), ← `(tactic| spec_preserves_ptr))
      else if fnName == some ``PreservesInputState then
        pure ((fun app => mkAppM ``PreservesInputState #[app]), ← `(tactic| spec_preserves_state))
      else if fnName == some ``StrictlyBelow then
        let rank := tgtArgs[4]!; let maxRank := tgtArgs[5]!
        pure ((fun app => mkAppM ``StrictlyBelow #[rank, maxRank, app]), ← `(tactic| spec_strictly_below))
      else if fnName == some ``AdvancesAtMost then
        let rank := tgtArgs[4]!; let maxRank := tgtArgs[5]!
        pure ((fun app => mkAppM ``AdvancesAtMost #[rank, maxRank, app]), ← `(tactic| spec_advances))
      else if fnName == some ``AdvancesFrom then
        let rank := tgtArgs[4]!; let maxRank := tgtArgs[5]!
        pure ((fun app => mkAppM ``AdvancesFrom #[rank, maxRank, app]), ← `(tactic| spec_advances))
      else
        return
    let saved ← saveState
    try
      let hypType ← withLocalDeclD xName xDom fun arg => do
        let app := mkApp jp.toExpr arg
        let prop ← propBuilder app
        mkForallFVars #[arg] prop
      let hypMVar ← mkFreshExprSyntheticOpaqueMVar hypType
      let origGoals ← getGoals
      setGoals [hypMVar.mvarId!]
      evalTactic (← `(tactic| (intro _binderVar; step_unfold_jp_once; $tac; done)))
      if (← getGoals).isEmpty then
        let pf ← instantiateMVars hypMVar
        let (_, newGoal) ← goal.note hypName pf hypType
        setGoals (newGoal :: origGoals.tail!)
      else
        restoreState saved
    catch _ =>
      restoreState saved

end ProgressTactics

macro_rules
  | `(tactic| spec_preserves_ptr) =>
    `(tactic|
      repeat (first
        | (focus step_peel_let)
        | step_use_jp_cache
        | with_reducible exact preservesStatePtr_pure _
        | with_reducible exact preservesStatePtr_recordError _
        | with_reducible exact preservesStatePtr_recordErrors _
        | with_reducible exact preservesStatePtr_warnIf _ _
        | with_reducible exact preservesStatePtr_currentChar
        | with_reducible exact preservesStatePtr_remaining
        | with_reducible exact preservesStatePtr_fromPointer
        | with_reducible exact preservesStatePtr_increasePointer _
        | with_reducible exact preservesStatePtr_getMachineState
        | with_reducible exact preservesStatePtr_get
        | with_reducible exact preservesStatePtr_getState
        | with_reducible exact preservesStatePtr_getEnv
        | with_reducible exact preservesStatePtr_setEnv _
        | with_reducible exact preservesStatePtr_modifyEnv _
        | with_reducible exact preservesStatePtr_fail
        | with_reducible exact preservesStatePtr_finish
        | (focus (with_reducible apply preservesStatePtr_forEachStepM; intro _))
        | (focus (with_reducible apply preservesStatePtr_ite))
        | (focus (with_reducible apply preservesStatePtr_dite <;> intro _))
        | (focus (with_reducible apply preservesStatePtr_bind; (case actionProof => (spec_preserves_ptr; done)); intro _))
        | (focus step_unfold_jp)
        | (focus step_cases_head)
        | (with_reducible contradiction)))

macro_rules
  | `(tactic| spec_preserves_state) =>
    `(tactic|
      repeat (first
        | (focus step_peel_let)
        | step_use_jp_cache
        | with_reducible exact preservesInputState_decreasePointer _
        | with_reducible exact preservesInputState_startOver
        | (focus (with_reducible apply preservesInputState_ite))
        | (focus (with_reducible apply preservesInputState_dite <;> intro _))
        | (focus (with_reducible apply preservesInputState_bind; (case actionProof => (spec_preserves_state; done)); intro _))
        | (focus (with_reducible apply preservesInputState_of_preservesStatePtr; spec_preserves_ptr; done))
        | (focus step_unfold_jp)
        | (focus step_cases_head)
        | (with_reducible contradiction)))

macro_rules
  | `(tactic| spec_strictly_below) =>
    `(tactic|
      repeat (first
        | (focus step_peel_let)
        | step_use_jp_cache
        | with_reducible exact strictlyBelow_fail _ _
        | with_reducible exact strictlyBelow_finish _ _
        | (focus (with_reducible apply strictlyBelow_setState; decide))
        | (focus (with_reducible apply strictlyBelow_ite))
        | (focus (with_reducible apply strictlyBelow_dite <;> intro _))
        | (focus (with_reducible apply strictlyBelow_bind_left; (case actionProof => (spec_preserves_state; done)); intro _))
        | (focus (with_reducible apply strictlyBelow_bind_right; (case actionProof => (spec_strictly_below; done)); intro _; spec_preserves_state; done))
        | (focus (with_reducible apply strictlyBelow_bind_both; (case actionProof => (spec_strictly_below; done)); intro _))
        | (focus step_unfold_jp)
        | (focus step_cases_head)
        | (with_reducible contradiction)))

macro_rules
  | `(tactic| spec_advances) =>
    `(tactic|
      repeat (first
        | (focus (with_reducible apply stateStepProgress_of_advancesAtMost))
        | (focus step_peel_let)
        | step_use_jp_cache
        | (focus (with_reducible apply advancesAtMost_ite))
        | (focus (with_reducible apply advancesAtMost_dite <;> intro _))
        | (focus (with_reducible apply advancesAtMost_bind_preserves; (case actionProof => (spec_preserves_ptr; done)); intro _))
        | (focus (with_reducible apply advancesAtMost_of_preservesStatePtr; spec_preserves_ptr; done))
        | (focus (with_reducible apply advancesAtMost_of_strictlyBelow; spec_strictly_below; done))
        | (focus (with_reducible apply advancesAtMost_bind; (case actionProof => (spec_advances; done)); intro _))
        | (focus (with_reducible apply advancesFrom_ite))
        | (focus (with_reducible apply advancesFrom_dite <;> intro _))
        | (focus (with_reducible apply advancesFrom_bind_preserves; (case actionProof => (spec_preserves_ptr; done)); intro _))
        | (focus (with_reducible apply advancesFrom_of_preservesStatePtr; spec_preserves_ptr; done))
        | (focus (with_reducible apply advancesFrom_of_strictlyBelow; spec_strictly_below; done))
        | (focus step_unfold_jp)
        | (focus step_cases_head)
        | (with_reducible contradiction)))

end

/-! ## State-Indexed Invariant Progress & Driver (`InvWitness` / `runStateMachineInv`) -/

@[expose] public section

/-- State-indexed specialization of progress for a handler that assumes `StepInv state env`. -/
def StateStepProgressInv {St Err Env : Type} (rank : St → Nat)
    (StepInv : St → Env → Prop) (state : St)
    (stepHandler : (env : Env) → StepInv state env → StepM St Err Env Unit) : Prop :=
  ∀ machineState (stateValid : StepInv state machineState.env) nextState,
    machineState.state = state →
    (stepHandler machineState.env stateValid).run.run machineState = (.ok (), nextState) →
      nextState.input = machineState.input ∧
      (rank nextState.state < rank state ∨
        (rank nextState.state = rank state ∧ machineState.pointer ≤ nextState.pointer))

/-- Whole-machine progress for a state-indexed dispatcher that assumes `StepInv state env`. -/
def StepProgressInv {St Err Env : Type} (rank : St → Nat)
    (StepInv : St → Env → Prop)
    (dispatch : (state : St) → (env : Env) → StepInv state env → StepM St Err Env Unit) : Prop :=
  ∀ machineState (stateValid : StepInv machineState.state machineState.env) nextState,
    (dispatch machineState.state machineState.env stateValid).run.run machineState = (.ok (), nextState) →
      nextState.input = machineState.input ∧
      (rank nextState.state < rank machineState.state ∨
        (rank nextState.state = rank machineState.state ∧ machineState.pointer ≤ nextState.pointer))

/-- Derive `StateStepProgressInv` for `state` from `AdvancesAtMost` on every valid environment. -/
theorem stateStepProgressInv_of_advancesAtMost {St Err Env : Type} (rank : St → Nat)
    (StepInv : St → Env → Prop) (state : St)
    (stepHandler : (env : Env) → StepInv state env → StepM St Err Env Unit)
    (advancesProof : ∀ env (stateValid : StepInv state env),
      AdvancesAtMost rank (rank state) (stepHandler env stateValid)) :
    StateStepProgressInv rank StepInv state stepHandler := by
  intro machineState stateValid nextState stateEq stepRun
  have ⟨inputEq, stepOrder⟩ :=
    advancesProof machineState.env stateValid machineState () nextState
      (by rw [stateEq]; exact Nat.le_refl _) stepRun
  refine ⟨inputEq, ?_⟩
  rcases stepOrder with rankDrops | ⟨rankSame, _, ptrLe⟩
  · exact Or.inl rankDrops
  · exact Or.inr ⟨rankSame, ptrLe⟩

/-- Combine per-state `StateStepProgressInv` proofs into a whole-machine `StepProgressInv` proof. -/
theorem stepProgressInv_dispatch {St Err Env : Type} (rank : St → Nat)
    (StepInv : St → Env → Prop)
    (dispatch : (state : St) → (env : Env) → StepInv state env → StepM St Err Env Unit)
    (handlerProof : ∀ state, StateStepProgressInv rank StepInv state (dispatch state)) :
    StepProgressInv rank StepInv dispatch := by
  intro machineState stateValid nextState stepRun
  exact handlerProof machineState.state machineState stateValid nextState rfl stepRun

/-- Spec-agnostic preservation witness connecting an initial precondition `InitPre`,
    an internal inductive invariant `StrongInv` (chosen by the manual proof), the spec-derived
    step invariant `StepInv`, and a postcondition `PostInv` on final environments. -/
structure InvWitness {St Err Env : Type}
    (InitPre : St → Env → Prop)
    (StepInv : St → Env → Prop)
    (PostInv : Env → Prop)
    (dispatch : (state : St) → (env : Env) → StepInv state env → StepM St Err Env Unit) where
  /-- Inductive invariant preserved across every step of the state machine. -/
  StrongInv : St → Env → Prop
  /-- Initial states satisfying `InitPre` also satisfy `StrongInv`. -/
  init : ∀ state env, InitPre state env → StrongInv state env
  /-- `StrongInv` implies the per-state `StepInv` required by each step handler. -/
  weaken : ∀ state env, StrongInv state env → StepInv state env
  /-- `StrongInv` implies the final postcondition `PostInv`. -/
  post : ∀ state env, StrongInv state env → PostInv env
  /-- Every non-exiting step preserves `StrongInv`. -/
  preserve_ok : ∀ machineState (invariantHolds : StrongInv machineState.state machineState.env) nextState,
    (dispatch machineState.state machineState.env
      (weaken machineState.state machineState.env invariantHolds)).run.run machineState = (.ok (), nextState) →
      StrongInv nextState.state nextState.env
  /-- Every normal early exit (`.done`) satisfies `PostInv` on the final environment. -/
  preserve_done : ∀ machineState (invariantHolds : StrongInv machineState.state machineState.env) nextState,
    (dispatch machineState.state machineState.env
      (weaken machineState.state machineState.env invariantHolds)).run.run machineState = (.error .done, nextState) →
      PostInv nextState.env
  /-- Every failure exit (`.fail`) satisfies `PostInv` on the final environment. -/
  preserve_fail : ∀ machineState (invariantHolds : StrongInv machineState.state machineState.env) nextState,
    (dispatch machineState.state machineState.env
      (weaken machineState.state machineState.env invariantHolds)).run.run machineState = (.error .fail, nextState) →
      PostInv nextState.env

/-- Recursive well-founded driver carrying a proof of `StrongInv` across state-machine steps,
    terminating by lexicographic decrease of `(rank state, remaining input length)`. -/
def runStateMachineInvLoop {St Err Env : Type} (rank : St → Nat)
    {StepInv : St → Env → Prop}
    (dispatch : (state : St) → (env : Env) → StepInv state env → StepM St Err Env Unit)
    (progressProof : StepProgressInv rank StepInv dispatch)
    (StrongInv : St → Env → Prop)
    (weaken : ∀ state env, StrongInv state env → StepInv state env)
    (preserve_ok : ∀ machineState (invariantHolds : StrongInv machineState.state machineState.env) nextState,
      (dispatch machineState.state machineState.env
        (weaken machineState.state machineState.env invariantHolds)).run.run machineState = (.ok (), nextState) →
        StrongInv nextState.state nextState.env)
    (machineState : StateMachineState St Err Env)
    (invariantHolds : StrongInv machineState.state machineState.env) :
    StateMachineResult Err Env :=
  match stepRun : (dispatch machineState.state machineState.env
      (weaken machineState.state machineState.env invariantHolds)).run.run machineState with
  | (.error .done, nextState) =>
      { succeeded := true, env := nextState.env, errors := nextState.errors }
  | (.error .fail, nextState) =>
      { succeeded := false, env := nextState.env, errors := nextState.errors }
  | (.ok (), nextState) =>
      if atEnd : nextState.pointer ≥ (nextState.input.length : Int) then
        { succeeded := true, env := nextState.env, errors := nextState.errors }
      else
        have measureDecreases : Prod.Lex (· < ·) (· < ·)
            (rank nextState.state, (nextState.input.length - (nextState.pointer + 1)).toNat)
            (rank machineState.state, (machineState.input.length - machineState.pointer).toNat) := by
          have ⟨inputPreserved, stepOrder⟩ :=
            progressProof machineState
              (weaken machineState.state machineState.env invariantHolds) nextState stepRun
          rw [inputPreserved] at atEnd ⊢
          rcases stepOrder with rankDrops | ⟨rankSame, pointerLe⟩
          · exact Prod.Lex.left _ _ rankDrops
          · rw [rankSame]
            exact Prod.Lex.right _ (by omega)
        have nextInvariantHolds : StrongInv nextState.state nextState.env :=
          preserve_ok machineState invariantHolds nextState stepRun
        runStateMachineInvLoop rank dispatch progressProof StrongInv weaken preserve_ok
          { nextState with pointer := nextState.pointer + 1 } nextInvariantHolds
termination_by (rank machineState.state, (machineState.input.length - machineState.pointer).toNat)
decreasing_by exact measureDecreases

/-- Well-founded state-machine driver taking a manual `InvWitness` and initial precondition proof. -/
def runStateMachineInv {St Err Env : Type} (rank : St → Nat)
    {InitPre StepInv : St → Env → Prop} {PostInv : Env → Prop}
    {dispatch : (state : St) → (env : Env) → StepInv state env → StepM St Err Env Unit}
    (progressProof : StepProgressInv rank StepInv dispatch)
    (witness : InvWitness InitPre StepInv PostInv dispatch)
    (machineState : StateMachineState St Err Env)
    (initProof : InitPre machineState.state machineState.env) :
    StateMachineResult Err Env :=
  runStateMachineInvLoop rank dispatch progressProof witness.StrongInv witness.weaken
    witness.preserve_ok machineState (witness.init machineState.state machineState.env initProof)

private theorem runStateMachineInvLoop_post {St Err Env : Type} (rank : St → Nat)
    {StepInv : St → Env → Prop} {PostInv : Env → Prop}
    (dispatch : (state : St) → (env : Env) → StepInv state env → StepM St Err Env Unit)
    (progressProof : StepProgressInv rank StepInv dispatch)
    (StrongInv : St → Env → Prop)
    (weaken : ∀ state env, StrongInv state env → StepInv state env)
    (post : ∀ state env, StrongInv state env → PostInv env)
    (preserve_ok : ∀ machineState (invariantHolds : StrongInv machineState.state machineState.env) nextState,
      (dispatch machineState.state machineState.env
        (weaken machineState.state machineState.env invariantHolds)).run.run machineState = (.ok (), nextState) →
        StrongInv nextState.state nextState.env)
    (preserve_done : ∀ machineState (invariantHolds : StrongInv machineState.state machineState.env) nextState,
      (dispatch machineState.state machineState.env
        (weaken machineState.state machineState.env invariantHolds)).run.run machineState = (.error .done, nextState) →
        PostInv nextState.env)
    (preserve_fail : ∀ machineState (invariantHolds : StrongInv machineState.state machineState.env) nextState,
      (dispatch machineState.state machineState.env
        (weaken machineState.state machineState.env invariantHolds)).run.run machineState = (.error .fail, nextState) →
        PostInv nextState.env)
    (machineState : StateMachineState St Err Env)
    (invariantHolds : StrongInv machineState.state machineState.env) :
    PostInv (runStateMachineInvLoop rank dispatch progressProof StrongInv weaken preserve_ok
      machineState invariantHolds).env := by
  unfold runStateMachineInvLoop
  split
  · rename_i nextState doneRun
    exact preserve_done machineState invariantHolds nextState doneRun
  · rename_i nextState failRun
    exact preserve_fail machineState invariantHolds nextState failRun
  · rename_i nextState okRun
    split
    · exact post nextState.state nextState.env
        (preserve_ok machineState invariantHolds nextState okRun)
    · rename_i notAtEnd
      have measureDecreases : Prod.Lex (· < ·) (· < ·)
          (rank nextState.state, (nextState.input.length - (nextState.pointer + 1)).toNat)
          (rank machineState.state, (machineState.input.length - machineState.pointer).toNat) := by
        have ⟨inputPreserved, stepOrder⟩ :=
          progressProof machineState
            (weaken machineState.state machineState.env invariantHolds) nextState okRun
        rw [inputPreserved] at notAtEnd ⊢
        rcases stepOrder with rankDrops | ⟨rankSame, pointerLe⟩
        · exact Prod.Lex.left _ _ rankDrops
        · rw [rankSame]
          exact Prod.Lex.right _ (by omega)
      exact runStateMachineInvLoop_post rank dispatch progressProof StrongInv weaken post
        preserve_ok preserve_done preserve_fail
        { nextState with pointer := nextState.pointer + 1 }
        (preserve_ok machineState invariantHolds nextState okRun)
termination_by (rank machineState.state, (machineState.input.length - machineState.pointer).toNat)
decreasing_by exact measureDecreases

/-- Every execution of `runStateMachineInv` satisfies `PostInv` on its resulting `env`. -/
theorem runStateMachineInv_post {St Err Env : Type} (rank : St → Nat)
    {InitPre StepInv : St → Env → Prop} {PostInv : Env → Prop}
    {dispatch : (state : St) → (env : Env) → StepInv state env → StepM St Err Env Unit}
    (progressProof : StepProgressInv rank StepInv dispatch)
    (witness : InvWitness InitPre StepInv PostInv dispatch)
    (machineState : StateMachineState St Err Env)
    (initProof : InitPre machineState.state machineState.env) :
    PostInv (runStateMachineInv rank progressProof witness machineState initProof).env :=
  runStateMachineInvLoop_post rank dispatch progressProof witness.StrongInv witness.weaken witness.post
    witness.preserve_ok witness.preserve_done witness.preserve_fail machineState
    (witness.init machineState.state machineState.env initProof)

/-! ## `StepM` Operational Reduction Lemmas -/

namespace StepM

/-- Running `pure value` returns `.ok value` without modifying the machine state. -/
theorem run_pure {St Err Env Result : Type} (value : Result)
    (machineState : StateMachineState St Err Env) :
    (pure value : StepM St Err Env Result).run.run machineState = (.ok value, machineState) := rfl

/-- Running a dependent `if` pushes `.run.run` into both branches. -/
theorem run_dite {St Err Env Result : Type} (cond : Prop) [Decidable cond]
    (thenBranch : cond → StepM St Err Env Result)
    (elseBranch : ¬cond → StepM St Err Env Result)
    (machineState : StateMachineState St Err Env) :
    (if condProof : cond then thenBranch condProof else elseBranch condProof).run.run machineState =
      if condProof : cond then (thenBranch condProof).run.run machineState
      else (elseBranch condProof).run.run machineState := by
  split <;> rfl

/-- Running an `if` pushes `.run.run` into both branches. -/
theorem run_ite {St Err Env Result : Type} (cond : Prop) [Decidable cond]
    (thenBranch elseBranch : StepM St Err Env Result)
    (machineState : StateMachineState St Err Env) :
    (if cond then thenBranch else elseBranch).run.run machineState =
      if cond then thenBranch.run.run machineState else elseBranch.run.run machineState := by
  split <;> rfl

/-- Running a sequential bind runs `action`, then feeds `.ok value` into `cont` or propagates early exit. -/
theorem run_bind {St Err Env Result Next : Type}
    (action : StepM St Err Env Result) (cont : Result → StepM St Err Env Next)
    (machineState : StateMachineState St Err Env) :
    (action >>= cont).run.run machineState =
      match action.run.run machineState with
      | (.ok value, midState) => (cont value).run.run midState
      | (.error exitTag, midState) => (.error exitTag, midState) := by
  change (ExceptT.bind action cont).run.run machineState = _
  simp only [ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.run, bind, StateT.bind]
  cases action machineState with
  | mk outcome midState => cases outcome <;> rfl

/-- Running `setState nextLabel` updates only `machineState.state`. -/
theorem run_setState {St Err Env : Type} (nextLabel : St)
    (machineState : StateMachineState St Err Env) :
    (setState (Err := Err) (Env := Env) nextLabel).run.run machineState =
      (.ok (), { machineState with state := nextLabel }) := rfl

/-- Running `setEnv nextEnv` updates only `machineState.env`. -/
theorem run_setEnv {St Err Env : Type} (nextEnv : Env)
    (machineState : StateMachineState St Err Env) :
    (setEnv (St := St) (Err := Err) nextEnv).run.run machineState =
      (.ok (), { machineState with env := nextEnv }) := rfl

/-- Running `modifyEnv update` applies `update` to `machineState.env`. -/
theorem run_modifyEnv {St Err Env : Type} (update : Env → Env)
    (machineState : StateMachineState St Err Env) :
    (modifyEnv (St := St) (Err := Err) update).run.run machineState =
      (.ok (), { machineState with env := update machineState.env }) := rfl

/-- Running `getEnv` returns `machineState.env` unchanged. -/
theorem run_getEnv {St Err Env : Type} (machineState : StateMachineState St Err Env) :
    (getEnv (St := St) (Err := Err) (Env := Env)).run.run machineState =
      (.ok machineState.env, machineState) := rfl

/-- Running `getState` returns `machineState.state` unchanged. -/
theorem run_getState {St Err Env : Type} (machineState : StateMachineState St Err Env) :
    (getState (St := St) (Err := Err) (Env := Env)).run.run machineState =
      (.ok machineState.state, machineState) := rfl

/-- Running `getMachineState` returns `machineState` unchanged. -/
theorem run_getMachineState {St Err Env : Type} (machineState : StateMachineState St Err Env) :
    (getMachineState (St := St) (Err := Err) (Env := Env)).run.run machineState =
      (.ok machineState, machineState) := rfl

/-- Running `finish` exits with `.error .done` (normal completion) without altering state. -/
theorem run_finish {St Err Env Result : Type} (machineState : StateMachineState St Err Env) :
    (finish (St := St) (Err := Err) (Env := Env) (Result := Result)).run.run machineState =
      (.error .done, machineState) := rfl

/-- Running `MonadParse.fail` exits with `.error .fail` without altering state. -/
theorem run_fail {St Err Env Result : Type} (machineState : StateMachineState St Err Env) :
    (MonadParse.fail (Err := Err) (m := StepM St Err Env) (Result := Result)).run.run machineState =
      (.error .fail, machineState) := rfl

/-- Running `MonadParse.recordError err` appends `err` to `machineState.errors`. -/
theorem run_recordError {St Err Env : Type} (err : Err)
    (machineState : StateMachineState St Err Env) :
    (MonadParse.recordError (m := StepM St Err Env) err).run.run machineState =
      (.ok (), { machineState with errors := machineState.errors ++ [err] }) := rfl

/-- Running `recordErrors errors` appends `errors` to `machineState.errors`. -/
theorem run_recordErrors {St Err Env : Type} (errors : List Err)
    (machineState : StateMachineState St Err Env) :
    (recordErrors (m := StepM St Err Env) errors).run.run machineState =
      (.ok (), { machineState with errors := machineState.errors ++ errors }) := rfl

/-- Running `MonadParse.getParseState` returns the pointer/input/errors projection of `machineState`. -/
theorem run_getParseState {St Err Env : Type} (machineState : StateMachineState St Err Env) :
    (MonadParse.getParseState (Err := Err) (m := StepM St Err Env)).run.run machineState =
      (.ok {
        input := machineState.input,
        pointer := machineState.pointer,
        errors := machineState.errors,
      }, machineState) := rfl

/-- Running `currentChar` returns the character at `pointer`, or `none` if before start or at EOF. -/
theorem run_currentChar {St Err Env : Type} (machineState : StateMachineState St Err Env) :
    (currentChar (Err := Err) (m := StepM St Err Env)).run.run machineState =
      (.ok (if machineState.pointer < 0 then none else machineState.input[machineState.pointer.toNat]?),
        machineState) := by
  unfold currentChar
  rw [run_bind, run_getParseState]
  dsimp only
  split <;> rfl

/-- Running `remaining` returns all characters strictly after `pointer`. -/
theorem run_remaining {St Err Env : Type} (machineState : StateMachineState St Err Env) :
    (remaining (Err := Err) (m := StepM St Err Env)).run.run machineState =
      (.ok (if machineState.pointer < 0 then machineState.input
        else machineState.input.drop (machineState.pointer.toNat + 1)),
        machineState) := by
  unfold remaining
  rw [run_bind, run_getParseState]
  dsimp only
  split <;> rfl

/-- Running `decreasePointer count` subtracts `count` from `machineState.pointer`. -/
theorem run_decreasePointer {St Err Env : Type} (count : Nat)
    (machineState : StateMachineState St Err Env) :
    (decreasePointer (Err := Err) (m := StepM St Err Env) count).run.run machineState =
      (.ok (), { machineState with pointer := machineState.pointer - (count : Int) }) := rfl

/-- Running `increasePointer count` adds `count` to `machineState.pointer`. -/
theorem run_increasePointer {St Err Env : Type} (count : Nat)
    (machineState : StateMachineState St Err Env) :
    (increasePointer (Err := Err) (m := StepM St Err Env) count).run.run machineState =
      (.ok (), { machineState with pointer := machineState.pointer + (count : Int) }) := rfl

/-- Running `startOver` sets `machineState.pointer` to `-1`. -/
theorem run_startOver {St Err Env : Type} (machineState : StateMachineState St Err Env) :
    (startOver (Err := Err) (m := StepM St Err Env)).run.run machineState =
      (.ok (), { machineState with pointer := -1 }) := rfl

end StepM

end

end Bikeshed2Lean
