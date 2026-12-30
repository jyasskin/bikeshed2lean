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
@[b2l_pred] def isDigitCp (char : Char) : Bool :=
  (0x0030 ≤ char.toNat && char.toNat ≤ 0x0039)

/-- Compiled from `algorithms-control-flow001.bs`:L19 (`#upper-cp`). -/
@[b2l_pred] def isUpperCp (char : Char) : Bool :=
  (0x0041 ≤ char.toNat && char.toNat ≤ 0x005A)

/-- Compiled from `algorithms-control-flow001.bs`:L20 (`#lower-cp`). -/
@[b2l_pred] def isLowerCp (char : Char) : Bool :=
  (0x0061 ≤ char.toNat && char.toNat ≤ 0x007A)

/-- Compiled from `algorithms-control-flow001.bs`:L23 (`#upper-to-lower`). -/
def foldLower (input : String) : String := Id.run do
  let mut out := ""
  for ch in input.toList do
    if (isUpperCp ch) then
      out := (out.push (ch))
    else
      out := (out.push (ch))
  return out

/-- Compiled from `algorithms-control-flow001.bs`:L37 (`#pick-bound`). -/
def pickBound (from_ : Nat) (end_ : Nat) : Nat := Id.run do
  if (from_ < end_) then
    return from_
  return end_

/-- Compiled from `algorithms-control-flow001.bs`:L45 (`#count-digits`). -/
def countDigits (input : String) : Nat := Id.run do
  let mut total := 0
  for ch in input.toList do
    if (isDigitCp ch) then
      total := total + 1
  return total

/-- Compiled from `algorithms-control-flow001.bs`:L58 (`#countdown`). -/
def countdown (n : Nat) : Nat := Id.run do
  let rem := n
  let steps := 0
  let rec loop (rem : Nat) (steps : Nat) : Bikeshed2Lean.LoopOutcome (Nat × Nat) (Nat) := Id.run do
    if (rem > 0) then
      let rem := rem - 1
      let steps := steps + 1
      return loop rem steps
    else
      return Bikeshed2Lean.LoopOutcome.completed (rem, steps)
  termination_by rem
  decreasing_by b2l_decreases
  match loop rem steps with
  | .earlyReturn value => return value
  | .completed (_, steps) => return steps

end SynthFlow

end
