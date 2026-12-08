module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `algorithms-control-flow001.bs`.
-/

@[expose] public section

namespace SynthFlow

open Bikeshed2Lean

/-- Compiled from `algorithms-control-flow001.bs`:L18 (`#digit-cp`). -/
def isDigitCp (c : Char) : Bool :=
  (0x0030 ≤ c.toNat && c.toNat ≤ 0x0039)

/-- Compiled from `algorithms-control-flow001.bs`:L19 (`#upper-cp`). -/
def isUpperCp (c : Char) : Bool :=
  (0x0041 ≤ c.toNat && c.toNat ≤ 0x005A)

/-- Compiled from `algorithms-control-flow001.bs`:L20 (`#lower-cp`). -/
def isLowerCp (c : Char) : Bool :=
  (0x0061 ≤ c.toNat && c.toNat ≤ 0x007A)

def foldLowerChar (c : Char) : Char :=
  if isUpperCp c then Char.ofNat (c.toNat + 32) else c

/-- Compiled from `algorithms-control-flow001.bs`:L22 (`#upper-to-lower`). -/
def foldLower (input : String) : String :=
  String.ofList (input.toList.map foldLowerChar)

/-- Compiled from `algorithms-control-flow001.bs`:L25 (`#pick-bound`). -/
def pickBound (from_ : Nat) (end_ : Nat) : Nat :=
  if (from_ < end_) then
    from_
  else
    end_

/-- Compiled from `algorithms-control-flow001.bs`:L33 (`#count-digits`). -/
def countDigits (input : String) : Nat :=
  let total := 0
  let forRes_3 := Bikeshed2Lean.forEachLoop (input.toList) (fun ch total_1 =>
    if (isDigitCp ch) then
      let total_2 := total_1 + 1
      Bikeshed2Lean.LoopStep.next total_2
    else
      Bikeshed2Lean.LoopStep.next total_1
  ) total
  match forRes_3 with
  | .error r => r
  | .ok total_4 =>
    total_4

/-- Compiled from `algorithms-control-flow001.bs`:L46 (`#countdown`). -/
def countdown (n : Nat) : Nat :=
  let rem := n
  let steps := 0
  let rec whileLoop_1 (rem_l : Nat) (steps_l : Nat) : Except (Nat) (Nat × Nat) :=
    if (rem_l > 0) then
      let rem_2 := rem_l - 1
      let steps_3 := steps_l + 1
      whileLoop_1 rem_2 steps_3
    else
      Except.ok (rem_l, steps_l)
  termination_by rem_l
  decreasing_by all_goals (try simp_all; try omega)
  let whileRes_4 := whileLoop_1 rem steps
  match whileRes_4 with
  | .error r => r
  | .ok (_, steps_6) =>
    steps_6

end SynthFlow

end
