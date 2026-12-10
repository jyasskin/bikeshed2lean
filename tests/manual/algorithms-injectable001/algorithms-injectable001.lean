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
def isAlphaCp (char : Char) : Bool :=
  (0x0061 ≤ char.toNat && char.toNat ≤ 0x007A)

/-- Compiled from `algorithms-injectable001.bs`:L21 (`#filter-valid`).
Parameterizes the call to `isAlphaCp` via `isAllowed` so callers and proofs can substitute an alternative implementation. -/
def filterValidWith (isAllowed : Char → Bool) (input : String) : String :=
  let out := ""
  let loopResult := Bikeshed2Lean.forEachLoop (input.toList) (fun ch out =>
    if (isAllowed ch) then
      let out := (out.push (ch))
      Bikeshed2Lean.LoopStep.continue_ out
    else
      Bikeshed2Lean.LoopStep.continue_ out
  ) out
  match loopResult with
  | .earlyReturn value => value
  | .completed out =>
    out

/-- Compiled from `algorithms-injectable001.bs`:L21 (`#filter-valid`), using the default `isAlphaCp` implementation. -/
def filterValid (input : String) : String :=
  filterValidWith isAlphaCp input

/-- Compiled from `algorithms-injectable001.bs`:L33 (`#anon-count-alpha`). -/
def countAlpha (input : String) : Nat :=
  let count := 0
  let loopResult := Bikeshed2Lean.forEachLoop (input.toList) (fun ch count =>
    if (isAlphaCp ch) then
      let count := count + 1
      Bikeshed2Lean.LoopStep.continue_ count
    else
      Bikeshed2Lean.LoopStep.continue_ count
  ) count
  match loopResult with
  | .earlyReturn value => value
  | .completed count =>
    count

end SynthInj

end
