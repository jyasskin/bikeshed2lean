module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `assert-and-invariants001.bs`.
-/

@[expose] public section

namespace SynthInv

open Bikeshed2Lean

/-- Compiled from `assert-and-invariants001.bs`:L18 (`#small-byte`). -/
@[b2l_pred] def isSmallByte (byte : UInt8) : Bool :=
  (0x00 ≤ byte && byte ≤ 0x7F)

/-- Compiled from `assert-and-invariants001.bs`:L19 (`#small-char`). -/
@[b2l_pred] def isSmallChar {C : Type} [CharLike C] (c : C) : Bool :=
  (0x0000 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x007F)

/-- Compiled from `assert-and-invariants001.bs`:L20 (`#small-string`). -/
@[b2l_refine] def isSmallString {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : Bool :=
  (StringLike.toChars s).all (fun char => isSmallChar char)

/-- Refinement type compiled from `assert-and-invariants001.bs`:L20 (`#small-string`). -/
structure SmallStr where
  val : String
  valid : isSmallString val = true := by decide

@[ext] theorem SmallStr.ext {left right : SmallStr} (eqVal : left.val = right.val) : left = right := by
  cases left; cases right; cases eqVal; rfl

instance : DecidableEq SmallStr := fun left right =>
  match decEq left.val right.val with
  | isTrue eqVal => isTrue (by cases left; cases right; cases eqVal; rfl)
  | isFalse neqVal => isFalse (fun eqProof => neqVal (congrArg SmallStr.val eqProof))

instance : Bikeshed2Lean.ValueIdentity SmallStr where

instance : Repr SmallStr where
  reprPrec value prec := reprPrec value.val prec

instance : Coe SmallStr String := ⟨SmallStr.val⟩

def SmallStr.of? (value : String) : Option SmallStr :=
  if valid : isSmallString value = true then some ⟨value, valid⟩ else none

@[simp] def SmallStr.toList (str : SmallStr) : List Char :=
  str.val.toList

/-- Compiled from `assert-and-invariants001.bs`:L22 (`#raw-decode`). -/
def rawDecode (input : List UInt8) : String := Id.run do
  let mut output := ""
  for b in input do
    output := (output.push ((Char.ofNat (b.toNat))))
  return output

/-- Compiled from `assert-and-invariants001.bs`:L35 (`#decode-small`). -/
def decodeSmall (input : List UInt8) (_precondition : input.all isSmallByte = true := by b2l_assert) : String := Id.run do
  return (rawDecode input)

/-- Compiled from `assert-and-invariants001.bs`:L42 (`#item-payload`). -/
inductive ItemPayload where
  | raw (val : String)
  | list (val : List String)
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity ItemPayload where

instance : Inhabited ItemPayload := ⟨.list []⟩

instance : Coe String ItemPayload := ⟨ItemPayload.raw⟩

instance : Coe (List String) ItemPayload := ⟨ItemPayload.list⟩

def ItemPayload.isRaw : ItemPayload → Bool
  | .raw _ => true
  | _ => false
@[simp] theorem ItemPayload.isRaw_raw (value : String) : ItemPayload.isRaw (.raw value) = true := rfl
@[simp] theorem ItemPayload.isRaw_list (value : List String) : ItemPayload.isRaw (.list value) = false := rfl

def ItemPayload.isList : ItemPayload → Bool
  | .list _ => true
  | _ => false
@[simp] theorem ItemPayload.isList_raw (value : String) : ItemPayload.isList (.raw value) = false := rfl
@[simp] theorem ItemPayload.isList_list (value : List String) : ItemPayload.isList (.list value) = true := rfl

@[simp] theorem ItemPayload.isList_eq_not_isRaw (value : ItemPayload) :
    ItemPayload.isList value = !(ItemPayload.isRaw value) := by
  cases value <;> rfl

/-- Compiled from `assert-and-invariants001.bs`:L48. -/
structure ItemRec where
  tag : String := ""
  payload : ItemPayload := .list []
  deriving Repr, Inhabited

/-- Compiled from `assert-and-invariants001.bs`:L56 (`#item-is-tagged`). -/
@[b2l_pred] def ItemRec.isTagged (value : ItemRec) : Bool :=
  (Bikeshed2Lean.isIdentical (value.tag) ("list"))

/-- Well-formedness invariant for `ItemRec`, compiled from `assert-and-invariants001.bs`:L59 (`#inv-tagged-list`). -/
@[b2l_inv] def ItemRec.Invariant (record : ItemRec) : Prop :=
  (ItemRec.isTagged record = true → ItemPayload.isList record.payload = true)

/-- Compiled from `assert-and-invariants001.bs`:L57 (`#item-has-raw`). -/
@[b2l_pred] def ItemRec.hasRaw (value : ItemRec) : Bool :=
  (ItemPayload.isRaw value.payload)

/-- Compiled from `assert-and-invariants001.bs`:L62 (`#item-trim`). -/
def ItemRec.trimPayload (rec_ : ItemRec) (precondition : ItemRec.hasRaw rec_ = false := by b2l_assert) : ItemRec := Id.run do
  match caseProof : rec_.payload with
  | .raw _ => False.elim (by b2l_impossible)
  | .list items =>
    let items := items.dropLast
    let rec_ := { rec_ with payload := .list items }
    return rec_

theorem ItemRec.trimPayload_preserves_hasRaw (rec_ : ItemRec) (precondition : ItemRec.hasRaw rec_ = false := by b2l_assert) :
    ItemRec.hasRaw (ItemRec.trimPayload rec_ precondition) = false := by
  have := precondition
  unfold ItemRec.trimPayload
  b2l_preserves

/-- Compiled from `assert-and-invariants001.bs`:L71 (`#trim-if-tagged`). -/
def trimIfTagged (rec_ : ItemRec) (hinv : ItemRec.Invariant rec_) : ItemRec := Id.run do
  let mut rec_ := rec_
  if branchCondition : (ItemRec.isTagged rec_) then
    have : ItemRec.hasRaw rec_ = false := by b2l_assert
    rec_ := (ItemRec.trimPayload rec_)
  return rec_

end SynthInv

end
