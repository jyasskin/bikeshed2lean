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

instance : Bikeshed2Lean.ValueIdentity DocRoute where

instance : Inhabited DocRoute := ⟨.list []⟩

instance : Coe String DocRoute := ⟨DocRoute.raw⟩

instance : Coe (List String) DocRoute := ⟨DocRoute.list⟩

def DocRoute.isRaw : DocRoute → Bool
  | .raw _ => true
  | _ => false
@[simp] theorem DocRoute.isRaw_raw (value : String) : DocRoute.isRaw (.raw value) = true := rfl
@[simp] theorem DocRoute.isRaw_list (value : List String) : DocRoute.isRaw (.list value) = false := rfl

def DocRoute.isList : DocRoute → Bool
  | .list _ => true
  | _ => false
@[simp] theorem DocRoute.isList_raw (value : String) : DocRoute.isList (.raw value) = false := rfl
@[simp] theorem DocRoute.isList_list (value : List String) : DocRoute.isList (.list value) = true := rfl

@[simp] theorem DocRoute.isList_eq_not_isRaw (value : DocRoute) :
    DocRoute.isList value = !(DocRoute.isRaw value) := by
  cases value <;> rfl

/-- Compiled from `sum-types001.bs`:L26 (`#make-raw-route`). -/
def makeRawRoute (s : String) : DocRoute := Id.run do
  return (DocRoute.raw (s))

/-- Compiled from `sum-types001.bs`:L33 (`#route-count`). -/
def routeCount (route : DocRoute) : Nat := Id.run do
  match route with
  | .raw _ =>
    return 1
  | .list list =>
    return (list.length)

end SynthSum

end
