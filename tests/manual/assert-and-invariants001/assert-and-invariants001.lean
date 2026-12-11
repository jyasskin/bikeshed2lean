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
def isSmallByte (byte : UInt8) : Bool :=
  (0x00 ≤ byte && byte ≤ 0x7F)

/-- Compiled from `assert-and-invariants001.bs`:L19 (`#small-char`). -/
def isSmallChar {C : Type} [CharLike C] (c : C) : Bool :=
  (0x0000 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x007F)

/-- Compiled from `assert-and-invariants001.bs`:L20 (`#small-string`). -/
def isSmallString {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : Bool :=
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

/-- Compiled from `assert-and-invariants001.bs`:L21 (`#raw-decode`). -/
def rawDecode (input : List UInt8) : String :=
  String.ofList (input.map (fun byte => Char.ofNat byte.toNat))

/-- Compiled from `assert-and-invariants001.bs`:L24 (`#decode-small`). -/
def decodeSmall (input : List UInt8) (precondition : input.all isSmallByte = true) : SmallStr := Id.run do
  return ⟨(rawDecode input), by simp only [rawDecode, isSmallByte, isSmallString, isSmallChar, Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.CharLike.toNat_char, String.toList_ofList, List.all_eq_true, List.mem_map, Bikeshed2Lean.uint8_le_iff_toNat, Bool.and_eq_true, decide_eq_true_eq] at precondition ⊢; rintro _ ⟨byte, byteMem, rfl⟩; rw [Bikeshed2Lean.char_ofNat_uint8_toNat]; have byteValid := precondition byte byteMem; simp at byteValid; omega⟩

/-- Compiled from `assert-and-invariants001.bs`:L31 (`#item-payload`). -/
inductive ItemPayload where
  | raw (val : String)
  | list (val : List String)
  deriving DecidableEq, Repr

instance : Inhabited ItemPayload := ⟨.list []⟩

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

/-- Compiled from `assert-and-invariants001.bs`:L33. -/
structure ItemRec where
  tag : String := ""
  payload : ItemPayload := .list []
  deriving Repr, Inhabited

/-- Compiled from `assert-and-invariants001.bs`:L37 (`#item-is-tagged`). -/
def ItemRec.isTagged (value : ItemRec) : Bool :=
  (Bikeshed2Lean.isIdentical (value.tag) ("list"))

/-- Well-formedness invariant for `ItemRec`, compiled from `assert-and-invariants001.bs`:L40 (`#invariant-f4e27257`). -/
def ItemRec.Invariant (record : ItemRec) : Prop :=
  (ItemRec.isTagged record = true → ItemPayload.isList record.payload = true)

/-- Compiled from `assert-and-invariants001.bs`:L38 (`#item-has-raw`). -/
def ItemRec.hasRaw (value : ItemRec) : Bool :=
  (ItemPayload.isRaw value.payload)

/-- Compiled from `assert-and-invariants001.bs`:L43 (`#item-trim`). -/
def ItemRec.trimPayload (rec_ : ItemRec) (_precondition : ItemRec.hasRaw rec_ = false) : ItemRec := Id.run do
  match caseProof : rec_.payload with
  | .raw _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [ItemRec.hasRaw]; done) | (dup_prop_hyps; (try simp +zetaDelta [ItemRec.hasRaw] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [ItemRec.Invariant, ItemRec.isTagged] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [ItemRec.hasRaw, ItemRec.Invariant, ItemRec.isTagged] at *); simp_all +zetaDelta; done))
  | .list items =>
    let items := items.dropLast
    let rec_ := { rec_ with payload := .list items }
    return rec_

theorem ItemRec.trimPayload_preserves_hasRaw (rec_ : ItemRec) (precondition : ItemRec.hasRaw rec_ = false) :
    ItemRec.hasRaw (ItemRec.trimPayload rec_ precondition) = false := by
  have := precondition
  unfold ItemRec.trimPayload
  repeat (first | (focus (simp_all +zetaDelta [Id.run, pure, Pure.pure]; done)) | (focus (simp_all +zetaDelta [Id.run, pure, Pure.pure, ItemRec.hasRaw]; done)) | (focus split))

/-- Compiled from `assert-and-invariants001.bs`:L52 (`#trim-if-tagged`). -/
def trimIfTagged (rec_ : ItemRec) (_hinv : ItemRec.Invariant rec_) : ItemRec := Id.run do
  let mut rec_ := rec_
  if branchCondition : (ItemRec.isTagged rec_) then
    have : ItemRec.hasRaw rec_ = false := by first | (simp_all +zetaDelta [ItemRec.hasRaw]; done) | (simp_all +zetaDelta [ItemRec.hasRaw, ItemRec.Invariant]; done)
    rec_ := (ItemRec.trimPayload rec_ (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [ItemRec.hasRaw]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)))
  return rec_

end SynthInv

end
