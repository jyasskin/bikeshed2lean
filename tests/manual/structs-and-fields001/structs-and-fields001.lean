module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `structs-and-fields001.bs`.
-/

@[expose] public section

namespace SynthStructs

open Bikeshed2Lean

/-- Compiled from `structs-and-fields001.bs`:L15. -/
structure Gadget where
  label : String := ""
  count : Nat := 0
  tag : Option String := none
  items : List Char := []
  deriving DecidableEq, Repr, Inhabited

/-- Compiled from `structs-and-fields001.bs`:L23 (`#make-gadget`). -/
def makeGadget (lbl : String) : Gadget :=
  let g := ({} : Gadget)
  let g_1 := { g with label := lbl }
  g_1

end SynthStructs

end
