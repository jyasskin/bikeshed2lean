module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `algorithms-injectable001.bs`.
-/

@[expose] public section

namespace SynthInj

open Bikeshed2Lean

/-- Compiled from `algorithms-injectable001.bs`:L18 (`#alpha-cp`). -/
@[b2l_pred] def isAlphaCp (char : Char) : Bool :=
  (0x0061 ≤ char.toNat && char.toNat ≤ 0x007A)

/-- Compiled from `algorithms-injectable001.bs`:L21 (`#filter-valid`). -/
def filterValid (input : String) : String := Id.run do
  let mut out := ""
  for ch in input.toList do
    if (isAlphaCp ch) then
      out := (out.push (ch))
  return out

/-- Compiled from `algorithms-injectable001.bs`:L33 (`#anon-count-alpha`). -/
def countAlpha (input : String) : Nat := Id.run do
  let mut count := 0
  for ch in input.toList do
    if (isAlphaCp ch) then
      count := count + 1
  return count

end SynthInj

end
