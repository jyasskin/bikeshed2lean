module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `sum-types001.bs`.
-/

@[expose] public section

namespace SynthSum

open Bikeshed2Lean

/-- Compiled from `sum-types001.bs`:L19 (`#doc-route`). -/
inductive DocRoute where
  | raw (val : String)
  | list (val : List String)
  deriving DecidableEq, Repr

instance : Inhabited DocRoute := ⟨.list []⟩

def DocRoute.isRaw : DocRoute → Bool
  | .raw _ => true
  | _ => false
@[simp] theorem DocRoute.isRaw_raw (v : String) : DocRoute.isRaw (.raw v) = true := rfl
@[simp] theorem DocRoute.isRaw_list (v : List String) : DocRoute.isRaw (.list v) = false := rfl

def DocRoute.isList : DocRoute → Bool
  | .list _ => true
  | _ => false
@[simp] theorem DocRoute.isList_raw (v : String) : DocRoute.isList (.raw v) = false := rfl
@[simp] theorem DocRoute.isList_list (v : List String) : DocRoute.isList (.list v) = true := rfl

@[simp] theorem DocRoute.isList_eq_not_isRaw (x : DocRoute) :
    DocRoute.isList x = !(DocRoute.isRaw x) := by
  cases x <;> rfl

/-- Compiled from `sum-types001.bs`:L22 (`#make-raw-route`). -/
def makeRawRoute (s : String) : DocRoute :=
  (DocRoute.raw (s))

/-- Compiled from `sum-types001.bs`:L29 (`#route-count`). -/
def routeCount (route : DocRoute) : Nat :=
  if _h_if_1 : ((DocRoute.isRaw route)) then
    1
  else
    ((match _h_sum : route with | .list _ps => _ps | .raw _ => False.elim (by simp_all +zetaDelta)).length)

end SynthSum

end
