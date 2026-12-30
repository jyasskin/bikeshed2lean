module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `enums-and-tables001.bs`.
-/

@[expose] public section

namespace SynthEnums

open Bikeshed2Lean

/-- Compiled from `enums-and-tables001.bs`:L18. -/
inductive Tone where
  | warm
  | deepBlue
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity Tone where

def Tone.toneName : Tone → String
  | .warm => "warm"
  | .deepBlue => "deep blue"

/-- Compiled from `enums-and-tables001.bs`:L26. -/
inductive Phase where
  | init
  | done
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity Phase where

/-- Compiled from `enums-and-tables001.bs`:L33. -/
inductive Flag where
  | fast
  | safe
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity Flag where

/-- Compiled from `enums-and-tables001.bs`:L39 (`#tag-weight`). -/
@[b2l_pred] def tagWeight (key : String) : Option Nat :=
  match key with
  | "alpha" => some 10
  | "beta" => none
  | _ => none

/-- Compiled from `enums-and-tables001.bs`:L39 (`#reserved-tag`). -/
@[b2l_pred] def reservedTag (key : String) : Bool :=
  key == "alpha" || key == "beta"

/-- Compiled from `enums-and-tables001.bs`:L48 (`#lean-lookup-modelimit`). -/
@[b2l_pred] def modeLimit (key : String) : Nat :=
  match key with
  | "fast" => 1
  | "slow" => 4
  | _ => 0

end SynthEnums

end
