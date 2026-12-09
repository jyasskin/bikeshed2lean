module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `algorithms-effects001.bs`.
-/

@[expose] public section

namespace SynthEff

open Bikeshed2Lean

/-- Compiled from `algorithms-effects001.bs`:L18. -/
inductive EffErr where
  | badInput
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity EffErr where

/-- Compiled from `algorithms-effects001.bs`:L23 (`#alpha-cp`). -/
def isAlphaCp (char : Char) : Bool :=
  (0x0061 ≤ char.toNat && char.toNat ≤ 0x007A)

/-- Compiled from `algorithms-effects001.bs`:L24. -/
structure CounterBox where
  count : Nat := 0
  deriving Repr, Inhabited

/-- Compiled from `algorithms-effects001.bs`:L29 (`#find-first`). -/
def findFirst (xs : List Nat) : Option Nat :=
  if (xs.isEmpty) then
    none
  else
    some ((xs.head!))

/-- Compiled from `algorithms-effects001.bs`:L37 (`#check-nonzero`). -/
def checkNonZero (n : Nat) : Except String Nat :=
  if (Bikeshed2Lean.isIdentical (n) (0)) then
    Except.error default
  else
    Except.ok (n)

/-- Compiled from `algorithms-effects001.bs`:L45 (`#parse-nonempty`). -/
def parseNonEmpty (input : String) : Bikeshed2Lean.ParseOutcome EffErr String :=
  Bikeshed2Lean.runParseM (do
    if (Bikeshed2Lean.isIdentical (input) ("")) then do
      Bikeshed2Lean.MonadParse.recordError .badInput
      Bikeshed2Lean.MonadParse.fail
    else do
      pure (input)
  ) input.toList

/-- Compiled from `algorithms-effects001.bs`:L53 (`#collect-alpha`). -/
def collectAlpha (input : String) (position : Nat) : String × Nat :=
  let collected := Bikeshed2Lean.collectWhile (isAlphaCp) input.toList position
  (String.ofList collected.1, collected.2)

@[simp] theorem collectAlpha_snd (input : String) (position : Nat) :
    (collectAlpha input position).2 = (Bikeshed2Lean.collectWhile (isAlphaCp) input.toList position).2 := rfl

/-- Compiled from `algorithms-effects001.bs`:L68 (`#bump-box`). -/
def bumpBox (box : CounterBox) (val : Nat) : CounterBox :=
  let box := { box with count := val }
  box

/-- Compiled from `algorithms-effects001.bs`:L75 (`#drain-queue`). -/
def drainQueue (queue : List Char) (consumer : Bikeshed2Lean.QueueConsumer Char Char Unit) : List Char :=
  let output := []
  let rec loop output (queue : List Char) : Bikeshed2Lean.LoopOutcome (List Char) _ :=
    if (!(queue.isEmpty)) then
      let queueResult := (consumer).run queue
      have := ((consumer).progress queue).1
      have := ((consumer).progress queue).2
      let output := output ++ queueResult.1
      let stepErr := queueResult.2.1
      let queue := queueResult.2.2
      if (stepErr.isNone) then
        (Bikeshed2Lean.LoopOutcome.completed (output, queue) : Bikeshed2Lean.LoopOutcome (List Char) _)
      else
        loop output queue
    else
      Bikeshed2Lean.LoopOutcome.completed (output, queue)
  termination_by queue.length
  decreasing_by all_goals (try simp_all +zetaDelta [Option.isSome_iff_ne_none]; try omega)
  let loopResult := loop output queue
  match loopResult with
  | .earlyReturn value => value
  | .completed (output, _) =>
    output

end SynthEff

end
