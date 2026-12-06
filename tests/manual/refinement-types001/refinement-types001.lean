module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `refinement-types001.bs`.
-/

@[expose] public section

namespace SynthRef

open Bikeshed2Lean

/-- Compiled from `refinement-types001.bs`:L24 (`#r-narrow-atom`). -/
def isNarrowAtom {C : Type} [CharLike C] (c : C) : Bool :=
  (0x0000 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x007F)

/-- Compiled from `refinement-types001.bs`:L27 (`#r-narrow-seq`). -/
def isNarrowSeq {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : Bool :=
  (StringLike.toChars s).all (fun c => isNarrowAtom c)

/-- Refinement type compiled from `refinement-types001.bs`:L27 (`#r-narrow-seq`). -/
structure NarrowSeq where
  val : String
  valid : isNarrowSeq val = true := by decide

@[ext] theorem NarrowSeq.ext {a b : NarrowSeq} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq NarrowSeq := fun a b =>
  match decEq a.val b.val with
  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg NarrowSeq.val heq))

instance : Bikeshed2Lean.ValueIdentity NarrowSeq where

instance : Repr NarrowSeq where
  reprPrec s prec := reprPrec s.val prec

instance : Coe NarrowSeq String := ⟨NarrowSeq.val⟩

def NarrowSeq.of? (v : String) : Option NarrowSeq :=
  if h : isNarrowSeq v = true then some ⟨v, h⟩ else none

@[simp] def NarrowSeq.toList (s : NarrowSeq) : List Char :=
  s.val.toList

/-- Compiled from `refinement-types001.bs`:L28 (`#r-wide-seq`). -/
def isWideSeq {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : Bool :=
  (StringLike.toChars s).all (fun c => (0x0000 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x00FF))

/-- Refinement type compiled from `refinement-types001.bs`:L28 (`#r-wide-seq`). -/
structure WideSeq where
  val : String
  valid : isWideSeq val = true := by decide

@[ext] theorem WideSeq.ext {a b : WideSeq} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq WideSeq := fun a b =>
  match decEq a.val b.val with
  | isTrue h => isTrue (by cases a; cases b; cases h; rfl)
  | isFalse h => isFalse (fun heq => h (congrArg WideSeq.val heq))

instance : Bikeshed2Lean.ValueIdentity WideSeq where

instance : Repr WideSeq where
  reprPrec s prec := reprPrec s.val prec

instance : Coe WideSeq String := ⟨WideSeq.val⟩

def WideSeq.of? (v : String) : Option WideSeq :=
  if h : isWideSeq v = true then some ⟨v, h⟩ else none

@[simp] def WideSeq.toList (s : WideSeq) : List Char :=
  s.val.toList

/-- Compiled from `refinement-types001.bs`:L20 (`#r-decode-wide`). -/
def decodeWide (input : List UInt8) : WideSeq :=
  ⟨String.ofList (input.map (fun b => Char.ofNat b.toNat)), by
    simp only [isWideSeq, Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList, List.all_eq_true, List.mem_map, Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, decide_eq_true_eq]
    rintro _ ⟨_b, _, rfl⟩
    rw [Bikeshed2Lean.char_ofNat_uint8_toNat]
    have := _b.toNat_lt
    omega⟩

/-- Compiled from `refinement-types001.bs`:L31 (`#r-encode-wide`). -/
def encodeWide (input : WideSeq) : List UInt8 :=
  input.val.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Compiled from `refinement-types001.bs`:L35 (`#r-encode-narrow`). -/
def encodeNarrow (input : NarrowSeq) : List UInt8 :=
  (encodeWide (⟨(input).val, by have _h_ref := (input).valid; simp only [isNarrowSeq, isWideSeq, isNarrowAtom, Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.CharLike.toNat_char, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at _h_ref ⊢; intro _c _hc; have := _h_ref _c _hc; omega⟩ : WideSeq))

end SynthRef

end
