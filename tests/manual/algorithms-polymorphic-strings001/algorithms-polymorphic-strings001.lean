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

/-- Compiled from `algorithms-polymorphic-strings001.bs`:L36 (`#split-plain`). -/
def splitPlain (input : String) : List String :=
  (PolyBase.splitOn input '.')

/-- Compiled from `algorithms-polymorphic-strings001.bs`:L43 (`#split-small`). -/
def splitSmall (input : PolyBase.SmallStr) : List PolyBase.SmallStr :=
  (PolyBase.splitOn input (CharLike.ofChar '.'))

/-- Compiled from `algorithms-polymorphic-strings001.bs`:L50 (`#lower-if-small`). -/
def lowerIfSmall (input : String) : Option PolyBase.SmallStr :=
  if _h_if_1 : (PolyBase.isSmallStr input) then
    (some ((PolyBase.toLower (⟨input, _h_if_1⟩ : PolyBase.SmallStr))))
  else
    none

end SynthPoly

end
