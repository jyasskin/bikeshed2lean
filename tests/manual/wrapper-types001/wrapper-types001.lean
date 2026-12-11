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
def tagLen (t : SmallTag) : Nat := Id.run do
  return (t.length)

/-- Compiled from `wrapper-types001.bs`:L34 (`#measure-wrapper`). -/
def measureWrapper (w : NonEmptyTag) : Nat := Id.run do
  return (tagLen w.val)

/-- Compiled from `wrapper-types001.bs`:L41 (`#choose-tag`). -/
def chooseTag (flag : Bool) : NonEmptyTag := Id.run do
  if (Bikeshed2Lean.isIdentical (flag) (true)) then
    return (SynthWrap.NonEmptyTag.mk ⟨"yes", rfl⟩ (by decide))
  return (SynthWrap.NonEmptyTag.mk ⟨"no", rfl⟩ (by decide))

/-- Compiled from `wrapper-types001.bs`:L49 (`#strict-norm`). -/
def strictNorm (s : String) : Bikeshed2Lean.ParseOutcome WrapErr NonEmptyTag :=
  Bikeshed2Lean.runParseM (do
    match (SynthWrap.normalizeTag s true) with
    | none =>
      Bikeshed2Lean.MonadParse.recordError .emptyTag
      Bikeshed2Lean.MonadParse.fail
    | some res =>
      return (res)
  ) s.toList

end SynthWrap

end
