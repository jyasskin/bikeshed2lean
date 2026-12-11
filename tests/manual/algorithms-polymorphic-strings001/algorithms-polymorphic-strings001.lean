module

public import Bikeshed2Lean
public import PolyBase

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `algorithms-polymorphic-strings001.bs`.
-/

@[expose] public section

namespace SynthPoly

open Bikeshed2Lean

/-- Compiled from `algorithms-polymorphic-strings001.bs`:L39 (`#split-plain`). -/
def splitPlain (input : String) : List String := Id.run do
  return (PolyBase.splitOn input '.')

/-- Compiled from `algorithms-polymorphic-strings001.bs`:L46 (`#split-small`). -/
def splitSmall (input : PolyBase.SmallStr) : List PolyBase.SmallStr := Id.run do
  return (PolyBase.splitOn input (CharLike.ofChar '.'))

/-- Compiled from `algorithms-polymorphic-strings001.bs`:L53 (`#lower-if-small`). -/
def lowerIfSmall (input : String) : Option PolyBase.SmallStr := Id.run do
  if branchCondition : (PolyBase.isSmallStr input) then
    return (some ((PolyBase.toLower (⟨input, branchCondition⟩ : PolyBase.SmallStr))))
  return none

end SynthPoly

end
