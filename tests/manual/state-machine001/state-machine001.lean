module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `state-machine001.bs`.
-/

@[expose] public section

namespace SynthSM

open Bikeshed2Lean

/-- Compiled from `state-machine001.bs`:L18. -/
inductive ScanErr where
  | badChar
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity ScanErr where

/-- Compiled from `state-machine001.bs`:L22. -/
structure ScanOut where
  word : String := ""
  count : Nat := 0
  deriving Repr, Inhabited

/-- Compiled from `state-machine001.bs`:L30 (`#alpha-cp`). -/
@[b2l_pred] def isAlphaCp (char : Char) : Bool :=
  (0x0061 ≤ char.toNat && char.toNat ≤ 0x007A)

/-- State enum for `runScanner` (`state-machine001.bs`:L33). -/
inductive ScanState where
  | head
  | headAlt
  | tail
  deriving DecidableEq, Repr, Inhabited

instance : Bikeshed2Lean.ValueIdentity ScanState where

/-- Termination rank for `ScanState`: each step must advance the pointer or move to a strictly smaller rank. -/
def ScanState.rank : ScanState → Nat
  | .head => 2
  | .headAlt => 2
  | .tail => 1

/-- Mutable state threaded through `runScanner` steps. -/
structure ScanEnv where
  out : ScanOut := ({} : ScanOut)
  buffer : String := ""
  deriving Repr

def runScanner_step_head : Bikeshed2Lean.StepM ScanState ScanErr ScanEnv Unit := do
  let c ← Bikeshed2Lean.currentChar
  if (c.isNone) then do
    Bikeshed2Lean.setState ScanState.tail
    Bikeshed2Lean.decreasePointer (1)
  else do
    if (match c with | some char => isAlphaCp char | none => false) then do
      Bikeshed2Lean.modifyEnv fun env => { env with buffer := (env.buffer.push ((c.getD '\x00'))) }
      Bikeshed2Lean.modifyEnv fun env => { env with out := { env.out with count := env.out.count + 1 } }
    else do
      Bikeshed2Lean.MonadParse.recordError .badChar

theorem runScanner_step_head_advances : Bikeshed2Lean.AdvancesAtMost ScanState.rank 2 runScanner_step_head := by
  unfold runScanner_step_head
  spec_advances

theorem runScanner_step_head_progress : Bikeshed2Lean.StateStepProgress ScanState.rank .head runScanner_step_head := by
  exact Bikeshed2Lean.stateStepProgress_of_advancesAtMost ScanState.rank .head runScanner_step_head (runScanner_step_head_advances)

theorem runScanner_step_headAlt_progress : Bikeshed2Lean.StateStepProgress ScanState.rank .headAlt runScanner_step_head := by
  exact Bikeshed2Lean.stateStepProgress_of_advancesAtMost ScanState.rank .headAlt runScanner_step_head (runScanner_step_head_advances)

def runScanner_step_tail : Bikeshed2Lean.StepM ScanState ScanErr ScanEnv Unit := do
  Bikeshed2Lean.modifyEnv fun env => { env with out := { env.out with word := env.buffer } }
  Bikeshed2Lean.finish

theorem runScanner_step_tail_progress : Bikeshed2Lean.StateStepProgress ScanState.rank .tail runScanner_step_tail := by
  apply Bikeshed2Lean.stateStepProgress_of_advancesAtMost
  unfold runScanner_step_tail
  spec_advances

def runScanner_dispatch : ScanState → Bikeshed2Lean.StepM ScanState ScanErr ScanEnv Unit
  | .head => runScanner_step_head
  | .headAlt => runScanner_step_head
  | .tail => runScanner_step_tail

theorem runScanner_progress : Bikeshed2Lean.StepProgress ScanState.rank (Bikeshed2Lean.getState >>= runScanner_dispatch) := by
  apply Bikeshed2Lean.stepProgress_dispatch
  intro state
  cases state
  · exact runScanner_step_head_progress
  · exact runScanner_step_headAlt_progress
  · exact runScanner_step_tail_progress

/-- Compiled from `state-machine001.bs`:L33 (`#scanner-sm`). -/
def runScanner (input : String) (out : Option ScanOut := none) (stateOverride : Option ScanState := none) : Bikeshed2Lean.StateMachineResult ScanErr ScanEnv :=
  let resolvedOut :=
    if out.isNone then
      let resolvedOut := ({} : ScanOut)
      resolvedOut
    else
      (out.getD ({} : ScanOut))
  let state := (stateOverride.getD ScanState.head)
  let buffer := ""
  Bikeshed2Lean.runStateMachine ScanState.rank (Bikeshed2Lean.getState >>= runScanner_dispatch) runScanner_progress
    { state := state, env := { out := resolvedOut, buffer := buffer }, input := input.toList, pointer := 0, errors := [] }

end SynthSM

end
