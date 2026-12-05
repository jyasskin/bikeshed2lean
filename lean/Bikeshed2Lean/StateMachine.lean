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
`PreservesInputState`, `StrictlyBelow`, `AdvancesFrom`), and automated termination tactics
(`spec_preserves_ptr`, `spec_preserves_state`, `spec_strictly_below`, `spec_advances`)
parameterized over arbitrary state label type `St`, error type `Err`, and local environment
record `Env`.
-/

namespace Bikeshed2Lean

@[expose] public section

/-- Early-exit tag for state-machine execution. -/
inductive StepExit where
  | done
  | fail
  deriving DecidableEq, Repr

/-- Generic state carried by a pointer-driven state machine. -/
structure StateMachineState (St Err Env : Type) where
  state : St
  env : Env
  input : List Char := []
  pointer : Int := 0
  errors : List Err := []
  deriving Repr

/-- State-machine step monad parameterized by `(St Err Env : Type)`. -/
abbrev StepM (St Err Env : Type) := ExceptT StepExit (StateM (StateMachineState St Err Env))

instance {St Err Env : Type} : MonadParse Err (StepM St Err Env) where
  recordError e := modify fun s => { s with errors := s.errors ++ [e] }
  fail := throw .fail
  getParseState := do
    let s ← get
    pure { input := s.input, pointer := s.pointer, errors := s.errors }
  modifyParseState f := modify fun s =>
    let ps := f { input := s.input, pointer := s.pointer, errors := s.errors }
    { s with input := ps.input, pointer := ps.pointer, errors := ps.errors }

/-- Outcome of running a state machine, retaining the final `env` even on failure. -/
structure StateMachineResult (Err Env : Type) where
  succeeded : Bool
  env : Env
  errors : List Err
  deriving Repr

def finish {St Err Env α : Type} : StepM St Err Env α := throw .done
def getMachineState {St Err Env : Type} : StepM St Err Env (StateMachineState St Err Env) := get
def getState {St Err Env : Type} : StepM St Err Env St := do pure (← get).state
def setState {St Err Env : Type} (st : St) : StepM St Err Env Unit :=
  modify fun s => { s with state := st }
def getEnv {St Err Env : Type} : StepM St Err Env Env := do pure (← get).env
def setEnv {St Err Env : Type} (e : Env) : StepM St Err Env Unit :=
  modify fun s => { s with env := e }
def modifyEnv {St Err Env : Type} (f : Env → Env) : StepM St Err Env Unit :=
  modify fun s => { s with env := f s.env }

/-! ## Intrinsic Termination Infrastructure -/

/-- A `StepM` action satisfies `StepProgress rank` if every non-exiting execution preserves
    `input` and either strictly decreases `rank state` or preserves `rank state` without
    decreasing `pointer`. -/
def StepProgress {St Err Env : Type} (rank : St → Nat) (m : StepM St Err Env Unit) : Prop :=
  ∀ s s', m.run.run s = (.ok (), s') →
    s'.input = s.input ∧
    (rank s'.state < rank s.state ∨
      (rank s'.state = rank s.state ∧ s.pointer ≤ s'.pointer))

/-- State-indexed specialization of `StepProgress` for an individual state handler. -/
def StateStepProgress {St Err Env : Type} (rank : St → Nat) (st : St)
    (m : StepM St Err Env Unit) : Prop :=
  ∀ s s', s.state = st → m.run.run s = (.ok (), s') →
    s'.input = s.input ∧
    (rank s'.state < rank st ∨
      (rank s'.state = rank st ∧ s.pointer ≤ s'.pointer))

/-- Well-founded state-machine driver with inline lexicographic termination proof
    and zero fuel or fallback branch. -/
def runStateMachine {St Err Env : Type} (rank : St → Nat) (step : StepM St Err Env Unit)
    (hprog : StepProgress rank step) (s : StateMachineState St Err Env) :
    StateMachineResult Err Env :=
  match h : step.run.run s with
  | (.error .done, s') => { succeeded := true, env := s'.env, errors := s'.errors }
  | (.error .fail, s') => { succeeded := false, env := s'.env, errors := s'.errors }
  | (.ok (), s') =>
      if heof : s'.pointer ≥ (s'.input.length : Int) then
        { succeeded := true, env := s'.env, errors := s'.errors }
      else
        have hdec : Prod.Lex (· < ·) (· < ·)
            (rank s'.state, (s'.input.length - (s'.pointer + 1)).toNat)
            (rank s.state, (s.input.length - s.pointer).toNat) := by
          have ⟨hin, hord⟩ := hprog s s' h
          rw [hin] at heof ⊢
          rcases hord with hlt | ⟨heq, hptr⟩
          · exact Prod.Lex.left _ _ hlt
          · rw [heq]
            exact Prod.Lex.right _ (by omega)
        runStateMachine rank step hprog { s' with pointer := s'.pointer + 1 }
termination_by (rank s.state, (s.input.length - s.pointer).toNat)
decreasing_by exact hdec

/-! ## Compositional Hoare-Logic Progress Lemmas -/

/-- `m` preserves `input` and `state` and never decreases `pointer`. -/
def PreservesStatePtr {St Err Env α : Type} (m : StepM St Err Env α) : Prop :=
  ∀ s a s', m.run.run s = (.ok a, s') →
    s'.input = s.input ∧ s'.state = s.state ∧ s.pointer ≤ s'.pointer

/-- `m` preserves `input` and `state` (`pointer` may change arbitrarily). -/
def PreservesInputState {St Err Env α : Type} (m : StepM St Err Env α) : Prop :=
  ∀ s a s', m.run.run s = (.ok a, s') →
    s'.input = s.input ∧ s'.state = s.state

/-- `m` preserves `input` and ensures `rank s'.state < r0` whenever it returns `.ok`. -/
def StrictlyBelow {St Err Env α : Type} (rank : St → Nat) (r0 : Nat)
    (m : StepM St Err Env α) : Prop :=
  ∀ s a s', m.run.run s = (.ok a, s') →
    s'.input = s.input ∧ rank s'.state < r0

/-- `m` preserves `input` and from any state with `rank s.state = r0`, either strictly
    decreases `rank` below `r0` or preserves `rank = r0` without decreasing `pointer`. -/
def AdvancesFrom {St Err Env α : Type} (rank : St → Nat) (r0 : Nat)
    (m : StepM St Err Env α) : Prop :=
  ∀ s a s', rank s.state = r0 → m.run.run s = (.ok a, s') →
    s'.input = s.input ∧
    (rank s'.state < r0 ∨ (rank s'.state = r0 ∧ s.pointer ≤ s'.pointer))

theorem stateStepProgress_of_advancesFrom {St Err Env : Type} (rank : St → Nat) (st : St)
    (m : StepM St Err Env Unit) (h : AdvancesFrom rank (rank st) m) :
    StateStepProgress rank st m := by
  intro s s' hst hrun
  exact h s () s' (by rw [hst]) hrun

theorem stepProgress_dispatch {St Err Env : Type} (rank : St → Nat)
    (f : St → StepM St Err Env Unit) (hf : ∀ st, StateStepProgress rank st (f st)) :
    StepProgress rank (getState >>= f) := by
  intro s s' h
  change (f s.state).run.run s = (.ok (), s') at h
  exact hf s.state s s' rfl h

-- Atomic `PreservesStatePtr` lemmas

theorem preservesStatePtr_pure {St Err Env α : Type} (a : α) :
    PreservesStatePtr (pure a : StepM St Err Env α) := by
  intro s b s' h
  change (Except.ok a, s) = (Except.ok b, s') at h
  cases h; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_recordError {St Err Env : Type} (e : Err) :
    PreservesStatePtr (MonadParse.recordError e : StepM St Err Env Unit) := by
  intro s _ s' h
  change (Except.ok (), { s with errors := s.errors ++ [e] }) = (Except.ok (), s') at h
  cases h; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_recordErrors {St Err Env : Type} (es : List Err) :
    PreservesStatePtr (recordErrors es : StepM St Err Env Unit) := by
  intro s _ s' h
  change (Except.ok (), { s with errors := s.errors ++ es }) = (Except.ok (), s') at h
  cases h; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_warnIf {St Err Env : Type} (c : Bool) (e : Err) :
    PreservesStatePtr (warnIf c e : StepM St Err Env Unit) := by
  unfold warnIf
  split
  · exact preservesStatePtr_recordError e
  · exact preservesStatePtr_pure ()

theorem preservesStatePtr_getParseState {St Err Env : Type} :
    PreservesStatePtr (MonadParse.getParseState : StepM St Err Env (ParseState Err)) := by
  intro s a s' h
  change (Except.ok { input := s.input, pointer := s.pointer, errors := s.errors }, s) =
    (Except.ok a, s') at h
  cases h; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_currentChar {St Err Env : Type} :
    PreservesStatePtr (currentChar : StepM St Err Env (Option Char)) := by
  intro s a s' h
  unfold currentChar at h
  have ⟨p, s1, h1, h2⟩ : ∃ p s1,
      (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run s = (.ok p, s1) ∧
      ((if p.pointer < 0 then pure none else pure p.input[p.pointer.toNat]?) :
        StepM St Err Env (Option Char)).run.run s1 = (.ok a, s') := by
    change (match (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run s with
            | (.ok p, s1) =>
                ((if p.pointer < 0 then pure none else pure p.input[p.pointer.toNat]?) :
                  StepM St Err Env (Option Char)).run.run s1
            | (.error e, s1) => (.error e, s1)) = (.ok a, s') at h
    cases hm : (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run s with
    | mk res s1 =>
        rw [hm] at h; cases res with
        | error _ => cases h
        | ok p => exact ⟨p, s1, rfl, h⟩
  have ⟨hin, hst, hptr⟩ := preservesStatePtr_getParseState s p s1 h1
  split at h2
  · have ⟨hin2, hst2, hptr2⟩ := preservesStatePtr_pure none s1 a s' h2
    exact ⟨hin2.trans hin, hst2.trans hst, Int.le_trans hptr hptr2⟩
  · have ⟨hin2, hst2, hptr2⟩ := preservesStatePtr_pure p.input[p.pointer.toNat]? s1 a s' h2
    exact ⟨hin2.trans hin, hst2.trans hst, Int.le_trans hptr hptr2⟩

theorem preservesStatePtr_remaining {St Err Env : Type} :
    PreservesStatePtr (remaining : StepM St Err Env (List Char)) := by
  intro s a s' h
  unfold remaining at h
  have ⟨p, s1, h1, h2⟩ : ∃ p s1,
      (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run s = (.ok p, s1) ∧
      ((if p.pointer < 0 then pure p.input else pure (p.input.drop (p.pointer.toNat + 1))) :
        StepM St Err Env (List Char)).run.run s1 = (.ok a, s') := by
    change (match (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run s with
            | (.ok p, s1) =>
                ((if p.pointer < 0 then pure p.input
                  else pure (p.input.drop (p.pointer.toNat + 1))) :
                  StepM St Err Env (List Char)).run.run s1
            | (.error e, s1) => (.error e, s1)) = (.ok a, s') at h
    cases hm : (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run s with
    | mk res s1 =>
        rw [hm] at h; cases res with
        | error _ => cases h
        | ok p => exact ⟨p, s1, rfl, h⟩
  have ⟨hin, hst, hptr⟩ := preservesStatePtr_getParseState s p s1 h1
  split at h2
  · have ⟨hin2, hst2, hptr2⟩ := preservesStatePtr_pure p.input s1 a s' h2
    exact ⟨hin2.trans hin, hst2.trans hst, Int.le_trans hptr hptr2⟩
  · have ⟨hin2, hst2, hptr2⟩ := preservesStatePtr_pure (p.input.drop (p.pointer.toNat + 1)) s1 a s' h2
    exact ⟨hin2.trans hin, hst2.trans hst, Int.le_trans hptr hptr2⟩

theorem preservesStatePtr_fromPointer {St Err Env : Type} :
    PreservesStatePtr (fromPointer : StepM St Err Env (List Char)) := by
  intro s a s' h
  unfold fromPointer at h
  have ⟨p, s1, h1, h2⟩ : ∃ p s1,
      (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run s = (.ok p, s1) ∧
      ((if p.pointer < 0 then pure p.input else pure (p.input.drop p.pointer.toNat)) :
        StepM St Err Env (List Char)).run.run s1 = (.ok a, s') := by
    change (match (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run s with
            | (.ok p, s1) =>
                ((if p.pointer < 0 then pure p.input else pure (p.input.drop p.pointer.toNat)) :
                  StepM St Err Env (List Char)).run.run s1
            | (.error e, s1) => (.error e, s1)) = (.ok a, s') at h
    cases hm : (MonadParse.getParseState : StepM St Err Env (ParseState Err)).run.run s with
    | mk res s1 =>
        rw [hm] at h; cases res with
        | error _ => cases h
        | ok p => exact ⟨p, s1, rfl, h⟩
  have ⟨hin, hst, hptr⟩ := preservesStatePtr_getParseState s p s1 h1
  split at h2
  · have ⟨hin2, hst2, hptr2⟩ := preservesStatePtr_pure p.input s1 a s' h2
    exact ⟨hin2.trans hin, hst2.trans hst, Int.le_trans hptr hptr2⟩
  · have ⟨hin2, hst2, hptr2⟩ := preservesStatePtr_pure (p.input.drop p.pointer.toNat) s1 a s' h2
    exact ⟨hin2.trans hin, hst2.trans hst, Int.le_trans hptr hptr2⟩

theorem preservesStatePtr_increasePointer {St Err Env : Type} (n : Nat) :
    PreservesStatePtr (increasePointer n : StepM St Err Env Unit) := by
  intro s _ s' h
  change (Except.ok (), { s with pointer := s.pointer + (n : Int) }) = (Except.ok (), s') at h
  cases h; exact ⟨rfl, rfl, by dsimp only; omega⟩

theorem preservesStatePtr_getMachineState {St Err Env : Type} :
    PreservesStatePtr (getMachineState : StepM St Err Env (StateMachineState St Err Env)) := by
  intro s a s' h
  change (Except.ok s, s) = (Except.ok a, s') at h
  cases h; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_get {St Err Env : Type} :
    PreservesStatePtr (get : StepM St Err Env (StateMachineState St Err Env)) := by
  intro s a s' h
  change (Except.ok s, s) = (Except.ok a, s') at h
  cases h; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_getState {St Err Env : Type} :
    PreservesStatePtr (getState : StepM St Err Env St) := by
  intro s _ s' h
  change (Except.ok s.state, s) = (Except.ok _, s') at h
  cases h; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_getEnv {St Err Env : Type} :
    PreservesStatePtr (getEnv : StepM St Err Env Env) := by
  intro s _ s' h
  change (Except.ok s.env, s) = (Except.ok _, s') at h
  cases h; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_setEnv {St Err Env : Type} (e : Env) :
    PreservesStatePtr (setEnv e : StepM St Err Env Unit) := by
  intro s _ s' h
  change (Except.ok (), { s with env := e }) = (Except.ok (), s') at h
  cases h; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_modifyEnv {St Err Env : Type} (f : Env → Env) :
    PreservesStatePtr (modifyEnv f : StepM St Err Env Unit) := by
  intro s _ s' h
  change (Except.ok (), { s with env := f s.env }) = (Except.ok (), s') at h
  cases h; exact ⟨rfl, rfl, Int.le_refl _⟩

theorem preservesStatePtr_fail {St Err Env α : Type} :
    PreservesStatePtr (MonadParse.fail : StepM St Err Env α) := by
  intro s a s' h
  change (Except.error StepExit.fail, s) = (Except.ok a, s') at h
  cases h

theorem preservesStatePtr_finish {St Err Env α : Type} :
    PreservesStatePtr (finish : StepM St Err Env α) := by
  intro s a s' h
  change (Except.error StepExit.done, s) = (Except.ok a, s') at h
  cases h

-- Atomic `PreservesInputState` lemmas

theorem preservesInputState_of_preservesStatePtr {St Err Env α : Type} {m : StepM St Err Env α}
    (h : PreservesStatePtr m) : PreservesInputState m := by
  intro s a s' hrun
  have ⟨hin, hst, _⟩ := h s a s' hrun
  exact ⟨hin, hst⟩

theorem preservesInputState_decreasePointer {St Err Env : Type} (n : Nat) :
    PreservesInputState (decreasePointer n : StepM St Err Env Unit) := by
  intro s _ s' h
  change (Except.ok (), { s with pointer := s.pointer - (n : Int) }) = (Except.ok (), s') at h
  cases h; exact ⟨rfl, rfl⟩

theorem preservesInputState_startOver {St Err Env : Type} :
    PreservesInputState (startOver : StepM St Err Env Unit) := by
  intro s _ s' h
  change (Except.ok (), { s with pointer := -1 }) = (Except.ok (), s') at h
  cases h; exact ⟨rfl, rfl⟩

-- Atomic `StrictlyBelow` lemmas

theorem strictlyBelow_fail {St Err Env α : Type} (rank : St → Nat) (r0 : Nat) :
    StrictlyBelow rank r0 (MonadParse.fail : StepM St Err Env α) := by
  intro s a s' h
  change (Except.error StepExit.fail, s) = (Except.ok a, s') at h
  cases h

theorem strictlyBelow_finish {St Err Env α : Type} (rank : St → Nat) (r0 : Nat) :
    StrictlyBelow rank r0 (finish : StepM St Err Env α) := by
  intro s a s' h
  change (Except.error StepExit.done, s) = (Except.ok a, s') at h
  cases h

theorem strictlyBelow_setState {St Err Env : Type} (rank : St → Nat) (r0 : Nat) (st : St)
    (hlt : rank st < r0) : StrictlyBelow rank r0 (setState st : StepM St Err Env Unit) := by
  intro s _ s' h
  change (Except.ok (), { s with state := st }) = (Except.ok (), s') at h
  cases h; exact ⟨rfl, hlt⟩

-- Compositional rules for `Bind` and `ite`

private theorem stepM_bind_ok {St Err Env α β : Type} {m : StepM St Err Env α}
    {f : α → StepM St Err Env β} {s s'' : StateMachineState St Err Env} {b : β}
    (h : (m >>= f).run.run s = (.ok b, s'')) :
    ∃ a s', m.run.run s = (.ok a, s') ∧ (f a).run.run s' = (.ok b, s'') := by
  dsimp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
    StateT.bind, StateT.run, pure, StateT.pure] at h
  cases hm : m.run.run s with
  | mk res s' =>
      dsimp only [ExceptT.run, StateT.run] at hm
      rw [hm] at h
      cases res with
      | error _ => cases h
      | ok a => exact ⟨a, s', rfl, h⟩

theorem advancesFrom_of_preservesStatePtr {St Err Env α : Type} (rank : St → Nat) (r0 : Nat)
    {m : StepM St Err Env α} (h : PreservesStatePtr m) : AdvancesFrom rank r0 m := by
  intro s a s' hr hrun
  have ⟨hin, hst, hptr⟩ := h s a s' hrun
  exact ⟨hin, Or.inr ⟨by rw [hst, hr], hptr⟩⟩

theorem advancesFrom_of_strictlyBelow {St Err Env α : Type} (rank : St → Nat) (r0 : Nat)
    {m : StepM St Err Env α} (h : StrictlyBelow rank r0 m) : AdvancesFrom rank r0 m := by
  intro s a s' _ hrun
  have ⟨hin, hlt⟩ := h s a s' hrun
  exact ⟨hin, Or.inl hlt⟩

theorem advancesFrom_bind_preserves {St Err Env α β : Type} (rank : St → Nat) (r0 : Nat)
    {m : StepM St Err Env α} {f : α → StepM St Err Env β}
    (hm : PreservesStatePtr m) (hf : ∀ a, AdvancesFrom rank r0 (f a)) :
    AdvancesFrom rank r0 (m >>= f) := by
  intro s b s'' hr hrun
  obtain ⟨a, s', h1, h2⟩ := stepM_bind_ok hrun
  have ⟨hin1, hst1, hptr1⟩ := hm s a s' h1
  have ⟨hin2, hord2⟩ := hf a s' b s'' (by rw [hst1, hr]) h2
  refine ⟨hin2.trans hin1, ?_⟩
  rcases hord2 with hlt | ⟨heq, hptr2⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Int.le_trans hptr1 hptr2⟩

theorem advancesFrom_bind_advances_preserves {St Err Env α β : Type} (rank : St → Nat) (r0 : Nat)
    {m : StepM St Err Env α} {f : α → StepM St Err Env β}
    (hm : AdvancesFrom rank r0 m) (hf : ∀ a, PreservesStatePtr (f a)) :
    AdvancesFrom rank r0 (m >>= f) := by
  intro s b s'' hr hrun
  obtain ⟨a, s', h1, h2⟩ := stepM_bind_ok hrun
  have ⟨hin1, hord1⟩ := hm s a s' hr h1
  have ⟨hin2, hst2, hptr2⟩ := hf a s' b s'' h2
  refine ⟨hin2.trans hin1, ?_⟩
  rcases hord1 with hlt | ⟨heq, hptr1⟩
  · exact Or.inl (by rw [hst2]; exact hlt)
  · exact Or.inr ⟨by rw [hst2]; exact heq, Int.le_trans hptr1 hptr2⟩

theorem strictlyBelow_bind_left {St Err Env α β : Type} (rank : St → Nat) (r0 : Nat)
    {m : StepM St Err Env α} {f : α → StepM St Err Env β}
    (hm : PreservesInputState m) (hf : ∀ a, StrictlyBelow rank r0 (f a)) :
    StrictlyBelow rank r0 (m >>= f) := by
  intro s b s'' hrun
  obtain ⟨a, s', h1, h2⟩ := stepM_bind_ok hrun
  have ⟨hin1, _⟩ := hm s a s' h1
  have ⟨hin2, hlt2⟩ := hf a s' b s'' h2
  exact ⟨hin2.trans hin1, hlt2⟩

theorem strictlyBelow_bind_right {St Err Env α β : Type} (rank : St → Nat) (r0 : Nat)
    {m : StepM St Err Env α} {f : α → StepM St Err Env β}
    (hm : StrictlyBelow rank r0 m) (hf : ∀ a, PreservesInputState (f a)) :
    StrictlyBelow rank r0 (m >>= f) := by
  intro s b s'' hrun
  obtain ⟨a, s', h1, h2⟩ := stepM_bind_ok hrun
  have ⟨hin1, hlt1⟩ := hm s a s' h1
  have ⟨hin2, hst2⟩ := hf a s' b s'' h2
  exact ⟨hin2.trans hin1, by rw [hst2]; exact hlt1⟩

theorem strictlyBelow_bind_both {St Err Env α β : Type} (rank : St → Nat) (r0 : Nat)
    {m : StepM St Err Env α} {f : α → StepM St Err Env β}
    (hm : StrictlyBelow rank r0 m) (hf : ∀ a, StrictlyBelow rank r0 (f a)) :
    StrictlyBelow rank r0 (m >>= f) := by
  intro s b s'' hrun
  obtain ⟨a, s', h1, h2⟩ := stepM_bind_ok hrun
  have ⟨hin1, _⟩ := hm s a s' h1
  have ⟨hin2, hlt2⟩ := hf a s' b s'' h2
  exact ⟨hin2.trans hin1, hlt2⟩

theorem preservesStatePtr_bind {St Err Env α β : Type} {m : StepM St Err Env α}
    {f : α → StepM St Err Env β}
    (hm : PreservesStatePtr m) (hf : ∀ a, PreservesStatePtr (f a)) :
    PreservesStatePtr (m >>= f) := by
  intro s b s'' hrun
  obtain ⟨a, s', h1, h2⟩ := stepM_bind_ok hrun
  have ⟨hin1, hst1, hptr1⟩ := hm s a s' h1
  have ⟨hin2, hst2, hptr2⟩ := hf a s' b s'' h2
  exact ⟨hin2.trans hin1, hst2.trans hst1, Int.le_trans hptr1 hptr2⟩

theorem preservesInputState_bind {St Err Env α β : Type} {m : StepM St Err Env α}
    {f : α → StepM St Err Env β}
    (hm : PreservesInputState m) (hf : ∀ a, PreservesInputState (f a)) :
    PreservesInputState (m >>= f) := by
  intro s b s'' hrun
  obtain ⟨a, s', h1, h2⟩ := stepM_bind_ok hrun
  have ⟨hin1, hst1⟩ := hm s a s' h1
  have ⟨hin2, hst2⟩ := hf a s' b s'' h2
  exact ⟨hin2.trans hin1, hst2.trans hst1⟩

theorem preservesStatePtr_ite {St Err Env α : Type} {c : Prop} [Decidable c]
    {t e : StepM St Err Env α} (ht : PreservesStatePtr t) (he : PreservesStatePtr e) :
    PreservesStatePtr (if c then t else e) := by
  split <;> assumption

theorem preservesStatePtr_dite {St Err Env α : Type} {c : Prop} [Decidable c]
    {t : c → StepM St Err Env α} {e : ¬ c → StepM St Err Env α}
    (ht : ∀ h, PreservesStatePtr (t h)) (he : ∀ h, PreservesStatePtr (e h)) :
    PreservesStatePtr (if h : c then t h else e h) := by
  split
  · exact ht _
  · exact he _

theorem preservesInputState_ite {St Err Env α : Type} {c : Prop} [Decidable c]
    {t e : StepM St Err Env α} (ht : PreservesInputState t) (he : PreservesInputState e) :
    PreservesInputState (if c then t else e) := by
  split <;> assumption

theorem preservesInputState_dite {St Err Env α : Type} {c : Prop} [Decidable c]
    {t : c → StepM St Err Env α} {e : ¬ c → StepM St Err Env α}
    (ht : ∀ h, PreservesInputState (t h)) (he : ∀ h, PreservesInputState (e h)) :
    PreservesInputState (if h : c then t h else e h) := by
  split
  · exact ht _
  · exact he _

theorem strictlyBelow_ite {St Err Env α : Type} (rank : St → Nat) (r0 : Nat)
    {c : Prop} [Decidable c] {t e : StepM St Err Env α}
    (ht : StrictlyBelow rank r0 t) (he : StrictlyBelow rank r0 e) :
    StrictlyBelow rank r0 (if c then t else e) := by
  split <;> assumption

theorem strictlyBelow_dite {St Err Env α : Type} (rank : St → Nat) (r0 : Nat)
    {c : Prop} [Decidable c] {t : c → StepM St Err Env α} {e : ¬ c → StepM St Err Env α}
    (ht : ∀ h, StrictlyBelow rank r0 (t h)) (he : ∀ h, StrictlyBelow rank r0 (e h)) :
    StrictlyBelow rank r0 (if h : c then t h else e h) := by
  split
  · exact ht _
  · exact he _

theorem advancesFrom_ite {St Err Env α : Type} (rank : St → Nat) (r0 : Nat)
    {c : Prop} [Decidable c] {t e : StepM St Err Env α}
    (ht : AdvancesFrom rank r0 t) (he : AdvancesFrom rank r0 e) :
    AdvancesFrom rank r0 (if c then t else e) := by
  split <;> assumption

theorem advancesFrom_dite {St Err Env α : Type} (rank : St → Nat) (r0 : Nat)
    {c : Prop} [Decidable c] {t : c → StepM St Err Env α} {e : ¬ c → StepM St Err Env α}
    (ht : ∀ h, AdvancesFrom rank r0 (t h)) (he : ∀ h, AdvancesFrom rank r0 (e h)) :
    AdvancesFrom rank r0 (if h : c then t h else e h) := by
  split
  · exact ht _
  · exact he _

/-- `m` preserves `input`, and from any state with `rank s.state ≤ r0`, either ends with
    `rank s'.state < r0` or keeps `rank s'.state = rank s.state = r0` without decreasing `pointer`.
    Unlike `AdvancesFrom`, `AdvancesAtMost` is directly closed under sequential `bind`. -/
def AdvancesAtMost {St Err Env α : Type} (rank : St → Nat) (r0 : Nat)
    (m : StepM St Err Env α) : Prop :=
  ∀ s a s', rank s.state ≤ r0 → m.run.run s = (.ok a, s') →
    s'.input = s.input ∧
    (rank s'.state < r0 ∨ (rank s'.state = r0 ∧ rank s.state = r0 ∧ s.pointer ≤ s'.pointer))

theorem stateStepProgress_of_advancesAtMost {St Err Env : Type} (rank : St → Nat) (st : St)
    (m : StepM St Err Env Unit) (h : AdvancesAtMost rank (rank st) m) :
    StateStepProgress rank st m := by
  intro s s' hst hrun
  have ⟨hin, hord⟩ := h s () s' (by rw [hst]; exact Nat.le_refl _) hrun
  refine ⟨hin, ?_⟩
  rcases hord with hlt | ⟨heq, _, hptr⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, hptr⟩

theorem advancesAtMost_of_preservesStatePtr {St Err Env α : Type} (rank : St → Nat) (r0 : Nat)
    {m : StepM St Err Env α} (h : PreservesStatePtr m) : AdvancesAtMost rank r0 m := by
  intro s a s' hle hrun
  have ⟨hin, hst, hptr⟩ := h s a s' hrun
  refine ⟨hin, ?_⟩
  by_cases hlt : rank s.state < r0
  · exact Or.inl (by rw [hst]; exact hlt)
  · have heq : rank s.state = r0 := Nat.le_antisymm hle (Nat.not_lt.mp hlt)
    exact Or.inr ⟨by rw [hst, heq], heq, hptr⟩

theorem advancesAtMost_of_strictlyBelow {St Err Env α : Type} (rank : St → Nat) (r0 : Nat)
    {m : StepM St Err Env α} (h : StrictlyBelow rank r0 m) : AdvancesAtMost rank r0 m := by
  intro s a s' _ hrun
  have ⟨hin, hlt⟩ := h s a s' hrun
  exact ⟨hin, Or.inl hlt⟩

theorem advancesAtMost_ite {St Err Env α : Type} (rank : St → Nat) (r0 : Nat)
    {c : Prop} [Decidable c] {t e : StepM St Err Env α}
    (ht : AdvancesAtMost rank r0 t) (he : AdvancesAtMost rank r0 e) :
    AdvancesAtMost rank r0 (if c then t else e) := by
  split <;> assumption

theorem advancesAtMost_dite {St Err Env α : Type} (rank : St → Nat) (r0 : Nat)
    {c : Prop} [Decidable c] {t : c → StepM St Err Env α} {e : ¬ c → StepM St Err Env α}
    (ht : ∀ h, AdvancesAtMost rank r0 (t h)) (he : ∀ h, AdvancesAtMost rank r0 (e h)) :
    AdvancesAtMost rank r0 (if h : c then t h else e h) := by
  split
  · exact ht _
  · exact he _

theorem advancesAtMost_bind {St Err Env α β : Type} (rank : St → Nat) (r0 : Nat)
    {m : StepM St Err Env α} {f : α → StepM St Err Env β}
    (hm : AdvancesAtMost rank r0 m) (hf : ∀ a, AdvancesAtMost rank r0 (f a)) :
    AdvancesAtMost rank r0 (m >>= f) := by
  intro s b s'' hle hrun
  obtain ⟨a, s', h1, h2⟩ := stepM_bind_ok hrun
  have ⟨hin1, hord1⟩ := hm s a s' hle h1
  rcases hord1 with hlt1 | ⟨heq1, heq0, hptr1⟩
  · have ⟨hin2, hord2⟩ := hf a s' b s'' (Nat.le_of_lt hlt1) h2
    refine ⟨hin2.trans hin1, ?_⟩
    rcases hord2 with hlt2 | ⟨_, heq1', _⟩
    · exact Or.inl hlt2
    · exact absurd heq1' (Nat.ne_of_lt hlt1)
  · have ⟨hin2, hord2⟩ := hf a s' b s'' (by omega) h2
    refine ⟨hin2.trans hin1, ?_⟩
    rcases hord2 with hlt2 | ⟨heq2, _, hptr2⟩
    · exact Or.inl hlt2
    · exact Or.inr ⟨heq2, heq0, Int.le_trans hptr1 hptr2⟩

/-- Total structural `for each` loop inside `StepM` supporting `continue` (`next`) and `break` (`stop`). -/
def forEachStepM {St Err Env α : Type} (xs : List α)
    (body : α → StepM St Err Env (LoopStep Unit Unit)) : StepM St Err Env Unit :=
  match xs with
  | [] => pure ()
  | x :: rest => do
      match ← body x with
      | .next () => forEachStepM rest body
      | .stop () => pure ()
      | .ret () => pure ()

theorem preservesStatePtr_forEachStepM {St Err Env α : Type} (xs : List α)
    (body : α → StepM St Err Env (LoopStep Unit Unit))
    (hb : ∀ x, PreservesStatePtr (body x)) :
    PreservesStatePtr (forEachStepM xs body) := by
  induction xs with
  | nil => exact preservesStatePtr_pure ()
  | cons x rest ih =>
      dsimp only [forEachStepM]
      apply preservesStatePtr_bind (hb x)
      intro step
      cases step with
      | next _ => exact ih
      | stop _ => exact preservesStatePtr_pure ()
      | ret _ => exact preservesStatePtr_pure ()

theorem advancesAtMost_bind_preserves {St Err Env α β : Type} (rank : St → Nat) (r0 : Nat)
    {m : StepM St Err Env α} {f : α → StepM St Err Env β}
    (hm : PreservesStatePtr m) (hf : ∀ a, AdvancesAtMost rank r0 (f a)) :
    AdvancesAtMost rank r0 (m >>= f) :=
  advancesAtMost_bind rank r0 (advancesAtMost_of_preservesStatePtr rank r0 hm) hf

end

/-! ## Automated Progress Tactics -/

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

/-- Unfold a head local `let`-bound join point once (used inside `step_peel_let` when caching `_hjp_*`). -/
elab "step_unfold_jp_once" : tactic => withMainContext do
  let tgt ← getMainTarget
  let some m := tgt.getAppArgs.back? | failure
  let fn := m.getAppFn
  let .fvar fid := fn | failure
  let some ldecl := (← getLCtx).find? fid | failure
  let some val := ldecl.value? | failure
  let m' := val.beta m.getAppArgs
  let args := tgt.getAppArgs
  let tgt' := mkAppN tgt.getAppFn (args.set! (args.size - 1) m')
  replaceMainGoal [← (← getMainGoal).change tgt']

/-- Unfold a head local `let`-bound join point ONLY if it was not already cached. -/
elab "step_unfold_jp" : tactic => withMainContext do
  let tgt ← getMainTarget
  let some m := tgt.getAppArgs.back? | failure
  let fn := m.getAppFn
  let .fvar fid := fn | failure
  let lctx ← getLCtx
  if lctx.findFromUserName? (Name.mkSimple s!"_hjp_{fid.name}") |>.isSome then failure
  let some ldecl := lctx.find? fid | failure
  let some val := ldecl.value? | failure
  let m' := val.beta m.getAppArgs
  let args := tgt.getAppArgs
  let tgt' := mkAppN tgt.getAppFn (args.set! (args.size - 1) m')
  replaceMainGoal [← (← getMainGoal).change tgt']

/-- Apply a cached `∀ x, Pred (jp x)` join-point hypothesis in O(1) via name lookup. -/
elab "step_use_jp_cache" : tactic => withMainContext do
  let tgt ← getMainTarget
  let some m := tgt.getAppArgs.back? | failure
  let fn := m.getAppFn
  let .fvar fid := fn | failure
  let args := m.getAppArgs
  if args.isEmpty then failure
  let hypName := Name.mkSimple s!"_hjp_{fid.name}"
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
    let g ← getMainGoal
    let g1 ← g.assert nm ty val
    let (_, g2) ← g1.intro1P
    replaceMainGoal [g2]

/-- Split ONLY a head `match` / `casesOn` on the `StepM` argument via `cases` and reduce the head matcher in O(1). -/
elab "step_cases_head" : tactic => withMainContext do
  let tgt ← getMainTarget
  let some m := tgt.getAppArgs.back? | failure
  let fn := m.getAppFn
  let some cName := fn.constName? | failure
  let env ← Lean.getEnv
  let discrOpt : Option Expr ←
    if let some info ← getMatcherInfo? cName then
      let idx := info.getFirstDiscrPos
      pure m.getAppArgs[idx]?
    else if isCasesOnRecursor env cName then
      let args := m.getAppArgs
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
  for g in rawGoals do
    let g' ← g.withContext do
      let t ← g.getType
      let tArgs := t.getAppArgs
      if let some bm := tArgs.back? then
        match ← withReducible (reduceMatcher? bm) with
        | .reduced bm' =>
          let t' := mkAppN t.getAppFn (tArgs.set! (tArgs.size - 1) bm')
          g.change t'
        | _ =>
          let bm' ← withReducible (whnfCore bm)
          if bm' != bm then
            let t' := mkAppN t.getAppFn (tArgs.set! (tArgs.size - 1) bm')
            g.change t'
          else
            pure g
      else
        pure g
    reducedGoals := reducedGoals ++ [g']
  replaceMainGoal reducedGoals

/-- Peel a single head `let`/`have` from the `StepM` argument into the local context without zeta-expanding;
    if it is a `do`-elaborator join point (`__do_jp*`), prove and cache the current progress predicate for it once. -/
elab "step_peel_let" : tactic => do
  let (peeledFid, fnName, tgtArgs) ← withMainContext do
    let tgt ← getMainTarget
    let args := tgt.getAppArgs
    let some m := args.back? | failure
    let .letE n ty val body _ := m | failure
    let goal ← getMainGoal
    let origGoals ← getGoals
    let (newGoal, fid) ← withLetDecl n ty val fun x => do
      let m' := body.instantiate1 x
      let tgt' := mkAppN tgt.getAppFn (args.set! (args.size - 1) m')
      let mvar ← mkFreshExprSyntheticOpaqueMVar tgt'
      let pf ← mkLetFVars #[x] mvar
      goal.assign pf
      return (mvar.mvarId!, x.fvarId!)
    setGoals (newGoal :: origGoals.tail!)
    return (fid, tgt.getAppFn.constName?, args)
  withMainContext do
    let some jp := (← getLCtx).find? peeledFid | return
    if !jp.userName.toString.startsWith "__do_jp" then return
    let jpTy ← withReducible (whnf jp.type)
    let .forallE xName xDom body _ := jpTy | return
    if !body.isAppOf ``StepM then return
    let goal ← getMainGoal
    let hypName := Name.mkSimple s!"_hjp_{peeledFid.name}"
    let (propBuilder, tac) : (Expr → MetaM Expr) × TSyntax `tactic ←
      if fnName == some ``PreservesStatePtr then
        pure ((fun app => mkAppM ``PreservesStatePtr #[app]), ← `(tactic| spec_preserves_ptr))
      else if fnName == some ``PreservesInputState then
        pure ((fun app => mkAppM ``PreservesInputState #[app]), ← `(tactic| spec_preserves_state))
      else if fnName == some ``StrictlyBelow then
        let rank := tgtArgs[4]!; let r0 := tgtArgs[5]!
        pure ((fun app => mkAppM ``StrictlyBelow #[rank, r0, app]), ← `(tactic| spec_strictly_below))
      else if fnName == some ``AdvancesAtMost then
        let rank := tgtArgs[4]!; let r0 := tgtArgs[5]!
        pure ((fun app => mkAppM ``AdvancesAtMost #[rank, r0, app]), ← `(tactic| spec_advances))
      else if fnName == some ``AdvancesFrom then
        let rank := tgtArgs[4]!; let r0 := tgtArgs[5]!
        pure ((fun app => mkAppM ``AdvancesFrom #[rank, r0, app]), ← `(tactic| spec_advances))
      else
        return
    let s ← saveState
    try
      let hType ← withLocalDeclD xName xDom fun x => do
        let app := mkApp jp.toExpr x
        let p ← propBuilder app
        mkForallFVars #[x] p
      let hMvar ← mkFreshExprSyntheticOpaqueMVar hType
      let origGoals ← getGoals
      setGoals [hMvar.mvarId!]
      evalTactic (← `(tactic| (intro _x; step_unfold_jp_once; $tac; done)))
      if (← getGoals).isEmpty then
        let pf ← instantiateMVars hMvar
        let (_, newGoal) ← goal.note hypName pf hType
        setGoals (newGoal :: origGoals.tail!)
      else
        restoreState s
    catch _ =>
      restoreState s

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
        | (focus (with_reducible apply preservesStatePtr_bind; (case hm => (spec_preserves_ptr; done)); intro _))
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
        | (focus (with_reducible apply preservesInputState_bind; (case hm => (spec_preserves_state; done)); intro _))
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
        | (focus (with_reducible apply strictlyBelow_bind_left; (case hm => (spec_preserves_state; done)); intro _))
        | (focus (with_reducible apply strictlyBelow_bind_right; (case hm => (spec_strictly_below; done)); intro _; spec_preserves_state; done))
        | (focus (with_reducible apply strictlyBelow_bind_both; (case hm => (spec_strictly_below; done)); intro _))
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
        | (focus (with_reducible apply advancesAtMost_bind_preserves; (case hm => (spec_preserves_ptr; done)); intro _))
        | (focus (with_reducible apply advancesAtMost_of_preservesStatePtr; spec_preserves_ptr; done))
        | (focus (with_reducible apply advancesAtMost_of_strictlyBelow; spec_strictly_below; done))
        | (focus (with_reducible apply advancesAtMost_bind; (case hm => (spec_advances; done)); intro _))
        | (focus (with_reducible apply advancesFrom_ite))
        | (focus (with_reducible apply advancesFrom_dite <;> intro _))
        | (focus (with_reducible apply advancesFrom_bind_preserves; (case hm => (spec_preserves_ptr; done)); intro _))
        | (focus (with_reducible apply advancesFrom_of_preservesStatePtr; spec_preserves_ptr; done))
        | (focus (with_reducible apply advancesFrom_of_strictlyBelow; spec_strictly_below; done))
        | (focus step_unfold_jp)
        | (focus step_cases_head)
        | (with_reducible contradiction)))

end

/-! ## State-Indexed Invariant Progress & Driver (`InvWitness` / `runStateMachineInv`) -/

@[expose] public section

/-- State-indexed specialization of progress for a handler assuming `StepInv st env`. -/
def StateStepProgressInv {St Err Env : Type} (rank : St → Nat)
    (StepInv : St → Env → Prop) (st : St)
    (f : (env : Env) → StepInv st env → StepM St Err Env Unit) : Prop :=
  ∀ s (hinv : StepInv st s.env) s',
    s.state = st → (f s.env hinv).run.run s = (.ok (), s') →
      s'.input = s.input ∧
      (rank s'.state < rank st ∨
        (rank s'.state = rank st ∧ s.pointer ≤ s'.pointer))

/-- Whole-machine progress for a state-indexed dispatcher assuming `StepInv st env`. -/
def StepProgressInv {St Err Env : Type} (rank : St → Nat)
    (StepInv : St → Env → Prop)
    (dispatch : (st : St) → (env : Env) → StepInv st env → StepM St Err Env Unit) : Prop :=
  ∀ s (hinv : StepInv s.state s.env) s',
    (dispatch s.state s.env hinv).run.run s = (.ok (), s') →
      s'.input = s.input ∧
      (rank s'.state < rank s.state ∨
        (rank s'.state = rank s.state ∧ s.pointer ≤ s'.pointer))

theorem stateStepProgressInv_of_advancesAtMost {St Err Env : Type} (rank : St → Nat)
    (StepInv : St → Env → Prop) (st : St)
    (f : (env : Env) → StepInv st env → StepM St Err Env Unit)
    (h : ∀ env (hinv : StepInv st env), AdvancesAtMost rank (rank st) (f env hinv)) :
    StateStepProgressInv rank StepInv st f := by
  intro s hinv s' hst hrun
  have ⟨hin, hord⟩ := h s.env hinv s () s' (by rw [hst]; exact Nat.le_refl _) hrun
  refine ⟨hin, ?_⟩
  rcases hord with hlt | ⟨heq, _, hptr⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, hptr⟩

theorem stepProgressInv_dispatch {St Err Env : Type} (rank : St → Nat)
    (StepInv : St → Env → Prop)
    (dispatch : (st : St) → (env : Env) → StepInv st env → StepM St Err Env Unit)
    (hf : ∀ st, StateStepProgressInv rank StepInv st (dispatch st)) :
    StepProgressInv rank StepInv dispatch := by
  intro s hinv s' hrun
  exact hf s.state s hinv s' rfl hrun

/-- Spec-agnostic preservation witness connecting an initial precondition `InitPre`,
    an internal inductive invariant `StrongInv` (chosen by the manual proof), the spec-derived
    step invariant `StepInv`, and a postcondition `PostInv` on final environments. -/
structure InvWitness {St Err Env : Type}
    (InitPre : St → Env → Prop)
    (StepInv : St → Env → Prop)
    (PostInv : Env → Prop)
    (dispatch : (st : St) → (env : Env) → StepInv st env → StepM St Err Env Unit) where
  StrongInv : St → Env → Prop
  init : ∀ st env, InitPre st env → StrongInv st env
  weaken : ∀ st env, StrongInv st env → StepInv st env
  post : ∀ st env, StrongInv st env → PostInv env
  preserve_ok : ∀ s (hs : StrongInv s.state s.env) s',
    (dispatch s.state s.env (weaken s.state s.env hs)).run.run s = (.ok (), s') →
      StrongInv s'.state s'.env
  preserve_done : ∀ s (hs : StrongInv s.state s.env) s',
    (dispatch s.state s.env (weaken s.state s.env hs)).run.run s = (.error .done, s') →
      PostInv s'.env
  preserve_fail : ∀ s (hs : StrongInv s.state s.env) s',
    (dispatch s.state s.env (weaken s.state s.env hs)).run.run s = (.error .fail, s') →
      PostInv s'.env

/-- Auxiliary well-founded driver carrying a proof of `StrongInv s.state s.env` across steps. -/
def runStateMachineInvAux {St Err Env : Type} (rank : St → Nat)
    {StepInv : St → Env → Prop}
    (dispatch : (st : St) → (env : Env) → StepInv st env → StepM St Err Env Unit)
    (hprog : StepProgressInv rank StepInv dispatch)
    (StrongInv : St → Env → Prop)
    (weaken : ∀ st env, StrongInv st env → StepInv st env)
    (preserve_ok : ∀ s (hs : StrongInv s.state s.env) s',
      (dispatch s.state s.env (weaken s.state s.env hs)).run.run s = (.ok (), s') →
        StrongInv s'.state s'.env)
    (s : StateMachineState St Err Env) (hs : StrongInv s.state s.env) :
    StateMachineResult Err Env :=
  match h : (dispatch s.state s.env (weaken s.state s.env hs)).run.run s with
  | (.error .done, s') => { succeeded := true, env := s'.env, errors := s'.errors }
  | (.error .fail, s') => { succeeded := false, env := s'.env, errors := s'.errors }
  | (.ok (), s') =>
      if heof : s'.pointer ≥ (s'.input.length : Int) then
        { succeeded := true, env := s'.env, errors := s'.errors }
      else
        have hdec : Prod.Lex (· < ·) (· < ·)
            (rank s'.state, (s'.input.length - (s'.pointer + 1)).toNat)
            (rank s.state, (s.input.length - s.pointer).toNat) := by
          have ⟨hin, hord⟩ := hprog s (weaken s.state s.env hs) s' h
          rw [hin] at heof ⊢
          rcases hord with hlt | ⟨heq, hptr⟩
          · exact Prod.Lex.left _ _ hlt
          · rw [heq]
            exact Prod.Lex.right _ (by omega)
        have hs' : StrongInv s'.state s'.env := preserve_ok s hs s' h
        runStateMachineInvAux rank dispatch hprog StrongInv weaken preserve_ok
          { s' with pointer := s'.pointer + 1 } hs'
termination_by (rank s.state, (s.input.length - s.pointer).toNat)
decreasing_by exact hdec

/-- Well-founded state-machine driver taking a manual `InvWitness` and initial precondition. -/
def runStateMachineInv {St Err Env : Type} (rank : St → Nat)
    {InitPre StepInv : St → Env → Prop} {PostInv : Env → Prop}
    {dispatch : (st : St) → (env : Env) → StepInv st env → StepM St Err Env Unit}
    (hprog : StepProgressInv rank StepInv dispatch)
    (w : InvWitness InitPre StepInv PostInv dispatch)
    (s : StateMachineState St Err Env) (hinit : InitPre s.state s.env) :
    StateMachineResult Err Env :=
  runStateMachineInvAux rank dispatch hprog w.StrongInv w.weaken w.preserve_ok s
    (w.init s.state s.env hinit)

private theorem runStateMachineInvAux_post {St Err Env : Type} (rank : St → Nat)
    {StepInv : St → Env → Prop} {PostInv : Env → Prop}
    (dispatch : (st : St) → (env : Env) → StepInv st env → StepM St Err Env Unit)
    (hprog : StepProgressInv rank StepInv dispatch)
    (StrongInv : St → Env → Prop)
    (weaken : ∀ st env, StrongInv st env → StepInv st env)
    (post : ∀ st env, StrongInv st env → PostInv env)
    (preserve_ok : ∀ s (hs : StrongInv s.state s.env) s',
      (dispatch s.state s.env (weaken s.state s.env hs)).run.run s = (.ok (), s') →
        StrongInv s'.state s'.env)
    (preserve_done : ∀ s (hs : StrongInv s.state s.env) s',
      (dispatch s.state s.env (weaken s.state s.env hs)).run.run s = (.error .done, s') →
        PostInv s'.env)
    (preserve_fail : ∀ s (hs : StrongInv s.state s.env) s',
      (dispatch s.state s.env (weaken s.state s.env hs)).run.run s = (.error .fail, s') →
        PostInv s'.env)
    (s : StateMachineState St Err Env) (hs : StrongInv s.state s.env) :
    PostInv (runStateMachineInvAux rank dispatch hprog StrongInv weaken preserve_ok s hs).env := by
  unfold runStateMachineInvAux
  split
  · rename_i s' hdone
    exact preserve_done s hs s' hdone
  · rename_i s' hfail
    exact preserve_fail s hs s' hfail
  · rename_i s' hok
    split
    · exact post s'.state s'.env (preserve_ok s hs s' hok)
    · rename_i heof
      have hdec : Prod.Lex (· < ·) (· < ·)
          (rank s'.state, (s'.input.length - (s'.pointer + 1)).toNat)
          (rank s.state, (s.input.length - s.pointer).toNat) := by
        have ⟨hin, hord⟩ := hprog s (weaken s.state s.env hs) s' hok
        rw [hin] at heof ⊢
        rcases hord with hlt | ⟨heq, hptr⟩
        · exact Prod.Lex.left _ _ hlt
        · rw [heq]
          exact Prod.Lex.right _ (by omega)
      exact runStateMachineInvAux_post rank dispatch hprog StrongInv weaken post
        preserve_ok preserve_done preserve_fail
        { s' with pointer := s'.pointer + 1 } (preserve_ok s hs s' hok)
termination_by (rank s.state, (s.input.length - s.pointer).toNat)
decreasing_by exact hdec

/-- Every execution of `runStateMachineInv` satisfies `PostInv` on its resulting `env`. -/
theorem runStateMachineInv_post {St Err Env : Type} (rank : St → Nat)
    {InitPre StepInv : St → Env → Prop} {PostInv : Env → Prop}
    {dispatch : (st : St) → (env : Env) → StepInv st env → StepM St Err Env Unit}
    (hprog : StepProgressInv rank StepInv dispatch)
    (w : InvWitness InitPre StepInv PostInv dispatch)
    (s : StateMachineState St Err Env) (hinit : InitPre s.state s.env) :
    PostInv (runStateMachineInv rank hprog w s hinit).env :=
  runStateMachineInvAux_post rank dispatch hprog w.StrongInv w.weaken w.post
    w.preserve_ok w.preserve_done w.preserve_fail s (w.init s.state s.env hinit)

/-! ## `StepM` Operational Reduction Lemmas -/

namespace StepM

theorem run_pure {St Err Env α : Type} (a : α) (s : StateMachineState St Err Env) :
    (pure a : StepM St Err Env α).run.run s = (.ok a, s) := rfl

theorem run_dite {St Err Env α : Type} (p : Prop) [Decidable p]
    (t : p → StepM St Err Env α) (e : ¬p → StepM St Err Env α)
    (s : StateMachineState St Err Env) :
    (if h : p then t h else e h).run.run s =
      if h : p then (t h).run.run s else (e h).run.run s := by
  split <;> rfl

theorem run_ite {St Err Env α : Type} (p : Prop) [Decidable p]
    (t e : StepM St Err Env α) (s : StateMachineState St Err Env) :
    (if p then t else e).run.run s =
      if p then t.run.run s else e.run.run s := by
  split <;> rfl

theorem run_bind {St Err Env α β : Type} (m : StepM St Err Env α) (f : α → StepM St Err Env β)
    (s : StateMachineState St Err Env) :
    (m >>= f).run.run s =
      match m.run.run s with
      | (.ok a, s') => (f a).run.run s'
      | (.error e, s') => (.error e, s') := by
  change (ExceptT.bind m f).run.run s = _
  simp only [ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.run, bind, StateT.bind]
  cases m s with
  | mk r s' => cases r <;> rfl

theorem run_setState {St Err Env : Type} (st : St) (s : StateMachineState St Err Env) :
    (setState (Err := Err) (Env := Env) st).run.run s = (.ok (), { s with state := st }) := rfl

theorem run_setEnv {St Err Env : Type} (e : Env) (s : StateMachineState St Err Env) :
    (setEnv (St := St) (Err := Err) e).run.run s = (.ok (), { s with env := e }) := rfl

theorem run_modifyEnv {St Err Env : Type} (f : Env → Env) (s : StateMachineState St Err Env) :
    (modifyEnv (St := St) (Err := Err) f).run.run s = (.ok (), { s with env := f s.env }) := rfl

theorem run_getEnv {St Err Env : Type} (s : StateMachineState St Err Env) :
    (getEnv (St := St) (Err := Err) (Env := Env)).run.run s = (.ok s.env, s) := rfl

theorem run_getState {St Err Env : Type} (s : StateMachineState St Err Env) :
    (getState (St := St) (Err := Err) (Env := Env)).run.run s = (.ok s.state, s) := rfl

theorem run_getMachineState {St Err Env : Type} (s : StateMachineState St Err Env) :
    (getMachineState (St := St) (Err := Err) (Env := Env)).run.run s = (.ok s, s) := rfl

theorem run_finish {St Err Env α : Type} (s : StateMachineState St Err Env) :
    (finish (St := St) (Err := Err) (Env := Env) (α := α)).run.run s = (.error .done, s) := rfl

theorem run_fail {St Err Env α : Type} (s : StateMachineState St Err Env) :
    (MonadParse.fail (Err := Err) (m := StepM St Err Env) (α := α)).run.run s = (.error .fail, s) := rfl

theorem run_recordError {St Err Env : Type} (e : Err) (s : StateMachineState St Err Env) :
    (MonadParse.recordError (m := StepM St Err Env) e).run.run s =
      (.ok (), { s with errors := s.errors ++ [e] }) := rfl

theorem run_recordErrors {St Err Env : Type} (es : List Err) (s : StateMachineState St Err Env) :
    (recordErrors (m := StepM St Err Env) es).run.run s =
      (.ok (), { s with errors := s.errors ++ es }) := rfl

theorem run_getParseState {St Err Env : Type} (s : StateMachineState St Err Env) :
    (MonadParse.getParseState (Err := Err) (m := StepM St Err Env)).run.run s =
      (.ok { input := s.input, pointer := s.pointer, errors := s.errors }, s) := rfl

theorem run_currentChar {St Err Env : Type} (s : StateMachineState St Err Env) :
    (currentChar (Err := Err) (m := StepM St Err Env)).run.run s =
      (.ok (if s.pointer < 0 then none else s.input[s.pointer.toNat]?), s) := by
  unfold currentChar
  rw [run_bind, run_getParseState]
  dsimp only
  split <;> rfl

theorem run_remaining {St Err Env : Type} (s : StateMachineState St Err Env) :
    (remaining (Err := Err) (m := StepM St Err Env)).run.run s =
      (.ok (if s.pointer < 0 then s.input else s.input.drop (s.pointer.toNat + 1)), s) := by
  unfold remaining
  rw [run_bind, run_getParseState]
  dsimp only
  split <;> rfl

theorem run_decreasePointer {St Err Env : Type} (n : Nat) (s : StateMachineState St Err Env) :
    (decreasePointer (Err := Err) (m := StepM St Err Env) n).run.run s =
      (.ok (), { s with pointer := s.pointer - (n : Int) }) := rfl

theorem run_increasePointer {St Err Env : Type} (n : Nat) (s : StateMachineState St Err Env) :
    (increasePointer (Err := Err) (m := StepM St Err Env) n).run.run s =
      (.ok (), { s with pointer := s.pointer + (n : Int) }) := rfl

theorem run_startOver {St Err Env : Type} (s : StateMachineState St Err Env) :
    (startOver (Err := Err) (m := StepM St Err Env)).run.run s =
      (.ok (), { s with pointer := -1 }) := rfl

end StepM

end

end Bikeshed2Lean
