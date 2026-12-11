module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `structs-and-fields001.bs`.
-/

@[expose] public section

namespace SynthStructs

open Bikeshed2Lean

/-- Compiled from `structs-and-fields001.bs`:L18. -/
structure Gadget where
  label : String := ""
  count : Nat := 0
  tag : Option String := none
  items : List Char := []
  deriving Repr, Inhabited

/-- Compiled from `structs-and-fields001.bs`:L26 (`#make-gadget`). -/
def makeGadget (lbl : String) : Gadget := Id.run do
  let g := ({} : Gadget)
  let g := { g with label := lbl }
  return g

end SynthStructs

end
