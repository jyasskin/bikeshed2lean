module

public import Bikeshed2Lean
public import SynthWrap.Prelude

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `wrapper-types001.bs`.
-/

@[expose] public section

namespace SynthWrap

open Bikeshed2Lean

/-- Compiled from `wrapper-types001.bs`:L18. -/
inductive WrapErr where
  | emptyTag
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity WrapErr where

/-- Compiled from `wrapper-types001.bs`:L27 (`#tag-len`). -/
def tagLen (t : SmallTag) : Nat :=
  (t.length)

/-- Compiled from `wrapper-types001.bs`:L34 (`#measure-wrapper`). -/
def measureWrapper (w : NonEmptyTag) : Nat :=
  (tagLen w.val)

/-- Compiled from `wrapper-types001.bs`:L41 (`#choose-tag`). -/
def chooseTag (flag : Bool) : NonEmptyTag :=
  if (Bikeshed2Lean.isIdentical (flag) (true)) then
    (SynthWrap.NonEmptyTag.mk ⟨"yes", rfl⟩ (by decide))
  else
    (SynthWrap.NonEmptyTag.mk ⟨"no", rfl⟩ (by decide))

/-- Compiled from `wrapper-types001.bs`:L49 (`#strict-norm`). -/
def strictNorm (s : String) : Bikeshed2Lean.ParseOutcome WrapErr NonEmptyTag :=
  Bikeshed2Lean.runParseM (do
    match (SynthWrap.normalizeTag s true) with
    | none => do
      Bikeshed2Lean.MonadParse.recordError .emptyTag
      Bikeshed2Lean.MonadParse.fail
    | some res => do
      pure (res)
  ) s.toList

end SynthWrap

end
