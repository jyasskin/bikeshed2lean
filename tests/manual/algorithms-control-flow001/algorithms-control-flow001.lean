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
def isDigitCp (char : Char) : Bool :=
  (0x0030 ≤ char.toNat && char.toNat ≤ 0x0039)

/-- Compiled from `algorithms-control-flow001.bs`:L19 (`#upper-cp`). -/
def isUpperCp (char : Char) : Bool :=
  (0x0041 ≤ char.toNat && char.toNat ≤ 0x005A)

/-- Compiled from `algorithms-control-flow001.bs`:L20 (`#lower-cp`). -/
def isLowerCp (char : Char) : Bool :=
  (0x0061 ≤ char.toNat && char.toNat ≤ 0x007A)

/-- Element-level helper for `foldLower`, compiled from `algorithms-control-flow001.bs`:L22 (`#upper-to-lower`). -/
def foldLowerChar (char : Char) : Char :=
  if isUpperCp char then Char.ofNat (char.toNat + 32) else char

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
  let loopResult := Bikeshed2Lean.forEachLoop (input.toList) (fun ch total =>
    if (isDigitCp ch) then
      let total := total + 1
      Bikeshed2Lean.LoopStep.continue_ total
    else
      Bikeshed2Lean.LoopStep.continue_ total
  ) total
  match loopResult with
  | .earlyReturn value => value
  | .completed total =>
    total

/-- Compiled from `algorithms-control-flow001.bs`:L46 (`#countdown`). -/
def countdown (n : Nat) : Nat :=
  let rem := n
  let steps := 0
  let rec loop (rem : Nat) (steps : Nat) : Bikeshed2Lean.LoopOutcome (Nat × Nat) (Nat) :=
    if (rem > 0) then
      let rem := rem - 1
      let steps := steps + 1
      loop rem steps
    else
      Bikeshed2Lean.LoopOutcome.completed (rem, steps)
  termination_by rem
  decreasing_by all_goals (try simp_all; try omega)
  let loopResult := loop rem steps
  match loopResult with
  | .earlyReturn value => value
  | .completed (_, steps) =>
    steps

end SynthFlow

end
