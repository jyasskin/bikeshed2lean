module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `algorithms-effects001.bs`.
-/

@[expose] public section

namespace SynthEff

open Bikeshed2Lean

/-- Compiled from `algorithms-effects001.bs`:L15. -/
inductive EffErr where
  | badInput
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity EffErr where

/-- Compiled from `algorithms-effects001.bs`:L20 (`#alpha-cp`). -/
def isAlphaCp (c : Char) : Bool :=
  (0x0061 ≤ c.toNat && c.toNat ≤ 0x007A)

/-- Compiled from `algorithms-effects001.bs`:L21. -/
structure CounterBox where
  count : Nat := 0
  deriving Repr, Inhabited

/-- Compiled from `algorithms-effects001.bs`:L26 (`#find-first`). -/
def findFirst (xs : List Nat) : Option Nat :=
  if (xs.isEmpty) then
    none
  else
    some ((xs.head!))

/-- Compiled from `algorithms-effects001.bs`:L34 (`#check-nonzero`). -/
def checkNonZero (n : Nat) : Except String Nat :=
  if (Bikeshed2Lean.isIdentical (n) (0)) then
    Except.error default
  else
    Except.ok (n)

/-- Compiled from `algorithms-effects001.bs`:L42 (`#parse-nonempty`). -/
def parseNonEmpty (input : String) : Bikeshed2Lean.ParseOutcome EffErr String :=
  Bikeshed2Lean.runParseM (do
    if _h_if_1 : ((Bikeshed2Lean.isIdentical (input) (""))) then do
      Bikeshed2Lean.MonadParse.recordError .badInput
      Bikeshed2Lean.MonadParse.fail
    else do
      pure (input)
  ) input.toList

/-- Compiled from `algorithms-effects001.bs`:L50 (`#collect-alpha`). -/
def collectAlpha (input : String) (position : Nat) : String × Nat :=
  let _cw := Bikeshed2Lean.collectWhile (isAlphaCp) input.toList position
  (String.ofList _cw.1, _cw.2)

@[simp] theorem collectAlpha_snd (input : String) (position : Nat) :
    (collectAlpha input position).2 = (Bikeshed2Lean.collectWhile (isAlphaCp) input.toList position).2 := rfl

/-- Compiled from `algorithms-effects001.bs`:L65 (`#bump-box`). -/
def bumpBox (box : CounterBox) (val : Nat) : CounterBox :=
  let box_1 := { box with count := val }
  box_1

/-- Compiled from `algorithms-effects001.bs`:L72 (`#drain-queue`). -/
def drainQueue (queue : List Char) (consumer : Bikeshed2Lean.QueueConsumer Char Char Unit) : List Char :=
  let output := []
  let rec whileLoop_1 output_l (queue_l : List Char) : Except (List Char) _ :=
    if (!(queue_l.isEmpty)) then
      let qRes_2 := (consumer).run queue_l
      let output_3 := output_l ++ qRes_2.1
      let stepErr_4 := qRes_2.2.1
      let queue_5 := qRes_2.2.2
      have _h_consumer_prog := (consumer).progress queue_l
      if (stepErr_4.isNone) then
        (Except.ok (output_3, queue_5) : Except (List Char) _)
      else
        whileLoop_1 output_3 queue_5
    else
      Except.ok (output_l, queue_l)
  termination_by queue_l.length
  decreasing_by all_goals (rcases _h_consumer_prog with ⟨_hle, _hlt⟩; try simp_all +zetaDelta [Option.isSome_iff_ne_none]; try omega)
  let whileRes_6 := whileLoop_1 output queue
  match whileRes_6 with
  | .error r => r
  | .ok (output_7, _) =>
    output_7

end SynthEff

end
