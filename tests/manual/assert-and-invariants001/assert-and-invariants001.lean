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
def isSmallByte (b : UInt8) : Bool :=
  (0x00 ≤ b && b ≤ 0x7F)

/-- Compiled from `assert-and-invariants001.bs`:L19 (`#small-char`). -/
def isSmallChar {C : Type} [CharLike C] (c : C) : Bool :=
  (0x0000 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x007F)

/-- Compiled from `assert-and-invariants001.bs`:L20 (`#small-string`). -/
def isSmallString {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : Bool :=
  (StringLike.toChars s).all (fun c => isSmallChar c)

/-- Refinement type compiled from `assert-and-invariants001.bs`:L20 (`#small-string`). -/
structure SmallStr where
  val : String
  valid : isSmallString val = true := by decide

@[ext] theorem SmallStr.ext {a b : SmallStr} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq SmallStr := fun a b =>
  match decEq a.val b.val with
  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg SmallStr.val heq))

instance : Bikeshed2Lean.ValueIdentity SmallStr where

instance : Repr SmallStr where
  reprPrec s prec := reprPrec s.val prec

instance : Coe SmallStr String := ⟨SmallStr.val⟩

def SmallStr.of? (v : String) : Option SmallStr :=
  if h : isSmallString v = true then some ⟨v, h⟩ else none

@[simp] def SmallStr.toList (s : SmallStr) : List Char :=
  s.val.toList

/-- Compiled from `assert-and-invariants001.bs`:L21 (`#raw-decode`). -/
def rawDecode (input : List UInt8) : String :=
  String.ofList (input.map (fun b => Char.ofNat b.toNat))

/-- Compiled from `assert-and-invariants001.bs`:L24 (`#decode-small`). -/
def decodeSmall (input : List UInt8) (h_assert_1 : input.all isSmallByte = true) : SmallStr :=
  ⟨(rawDecode input), by simp only [rawDecode, isSmallByte, isSmallString, isSmallChar, Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.CharLike.toNat_char, String.toList_ofList, List.all_eq_true, List.mem_map, Bikeshed2Lean.uint8_le_iff_toNat, Bool.and_eq_true, decide_eq_true_eq] at h_assert_1 ⊢; rintro _ ⟨_b, _hb, rfl⟩; rw [Bikeshed2Lean.char_ofNat_uint8_toNat]; have _h := h_assert_1 _b _hb; simp at _h; omega⟩

/-- Compiled from `assert-and-invariants001.bs`:L31 (`#item-payload`). -/
inductive ItemPayload where
  | raw (val : String)
  | list (val : List String)
  deriving DecidableEq, Repr

instance : Inhabited ItemPayload := ⟨.list []⟩

def ItemPayload.isRaw : ItemPayload → Bool
  | .raw _ => true
  | _ => false
@[simp] theorem ItemPayload.isRaw_raw (v : String) : ItemPayload.isRaw (.raw v) = true := rfl
@[simp] theorem ItemPayload.isRaw_list (v : List String) : ItemPayload.isRaw (.list v) = false := rfl

def ItemPayload.isList : ItemPayload → Bool
  | .list _ => true
  | _ => false
@[simp] theorem ItemPayload.isList_raw (v : String) : ItemPayload.isList (.raw v) = false := rfl
@[simp] theorem ItemPayload.isList_list (v : List String) : ItemPayload.isList (.list v) = true := rfl

@[simp] theorem ItemPayload.isList_eq_not_isRaw (x : ItemPayload) :
    ItemPayload.isList x = !(ItemPayload.isRaw x) := by
  cases x <;> rfl

/-- Compiled from `assert-and-invariants001.bs`:L33. -/
structure ItemRec where
  tag : String := ""
  payload : ItemPayload := .list []
  deriving Repr, Inhabited

/-- Compiled from `assert-and-invariants001.bs`:L37 (`#item-is-tagged`). -/
def ItemRec.isTagged (x : ItemRec) : Bool :=
  (Bikeshed2Lean.isIdentical (x.tag) ("list"))

/-- Invariant compiled from `assert-and-invariants001.bs`:L40. -/
def ItemRec.Invariant (u : ItemRec) : Prop :=
  (ItemRec.isTagged u = true → ItemPayload.isList u.payload = true)

/-- Compiled from `assert-and-invariants001.bs`:L38 (`#item-has-raw`). -/
def ItemRec.hasRaw (x : ItemRec) : Bool :=
  (ItemPayload.isRaw x.payload)

/-- Compiled from `assert-and-invariants001.bs`:L43 (`#item-trim`). -/
def ItemRec.trimPayload (rec : ItemRec) (_h_assert_1 : ItemRec.hasRaw rec = false) : ItemRec :=
  match _h_sum_1 : rec.payload with
  | .raw _ => False.elim (by first | (simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta at *); simp_all +zetaDelta; done) | (simp_all +zetaDelta [ItemRec.hasRaw]; done) | (dup_prop_hyps; (try simp +zetaDelta [ItemRec.hasRaw] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [ItemRec.Invariant, ItemRec.isTagged] at *); simp_all +zetaDelta; done) | (dup_prop_hyps; (try simp +zetaDelta [ItemRec.hasRaw, ItemRec.Invariant, ItemRec.isTagged] at *); simp_all +zetaDelta; done))
  | .list items =>
    let items_2 := items.dropLast
    let rec_3 := { rec with payload := .list items_2 }
    rec_3

theorem ItemRec.trimPayload_preserves_hasRaw (rec : ItemRec) (h_assert_1 : ItemRec.hasRaw rec = false) :
    ItemRec.hasRaw (ItemRec.trimPayload rec h_assert_1) = false := by
  have _h_pre := h_assert_1
  unfold ItemRec.trimPayload
  repeat (first | (focus (simp_all +zetaDelta; done)) | (focus (simp_all +zetaDelta [ItemRec.hasRaw]; done)) | (focus split))

/-- Compiled from `assert-and-invariants001.bs`:L52 (`#trim-if-tagged`). -/
def trimIfTagged (rec : ItemRec) (_hinv : ItemRec.Invariant rec) : ItemRec :=
  if _h_if_1 : (ItemRec.isTagged rec) then
    have _h_assert_2 : ItemRec.hasRaw rec = false := by first | (simp_all [ItemRec.hasRaw]; done) | (simp_all [ItemRec.hasRaw, ItemRec.Invariant]; done)
    let rec_3 := (ItemRec.trimPayload rec (by first | (simp_all +zetaDelta; done) | ((try simp_all +zetaDelta); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done) | ((try simp_all +zetaDelta [ItemRec.hasRaw]); (try split <;> simp_all +zetaDelta); (try (apply Classical.or_iff_not_imp_left.mpr; intro _; simp_all +zetaDelta)); done)))
    rec_3
  else
    rec

end SynthInv

end
