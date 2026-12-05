module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `algorithms-injectable001.bs`.
-/

@[expose] public section

namespace SynthInj

open Bikeshed2Lean

/-- Compiled from `algorithms-injectable001.bs`:L15 (`#alpha-cp`). -/
def isAlphaCp (c : Char) : Bool :=
  (0x0061 ≤ c.toNat && c.toNat ≤ 0x007A)

/-- Compiled from `algorithms-injectable001.bs`:L18 (`#filter-valid`). -/
def filterValidWith (isAllowed : Char → Bool) (input : String) : String :=
  let out := ""
  let forRes_3 := Bikeshed2Lean.forEachLoop (input.toList) (fun ch out_1 =>
    if (isAllowed ch) then
      let out_2 := (out_1.push (ch))
      Bikeshed2Lean.LoopStep.next out_2
    else
      Bikeshed2Lean.LoopStep.next out_1
  ) out
  match forRes_3 with
  | .error r => r
  | .ok out_4 =>
    out_4

def filterValid (input : String) : String :=
  filterValidWith isAlphaCp input

/-- Compiled from `algorithms-injectable001.bs`:L30 (`#anon-count-alpha`). -/
def countAlpha (input : String) : Nat :=
  let count := 0
  let forRes_3 := Bikeshed2Lean.forEachLoop (input.toList) (fun ch count_1 =>
    if (isAlphaCp ch) then
      let count_2 := count_1 + 1
      Bikeshed2Lean.LoopStep.next count_2
    else
      Bikeshed2Lean.LoopStep.next count_1
  ) count
  match forRes_3 with
  | .error r => r
  | .ok count_4 =>
    count_4

end SynthInj

end
