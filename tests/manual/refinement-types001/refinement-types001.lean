module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `refinement-types001.bs`.
-/

@[expose] public section

namespace SynthRef

open Bikeshed2Lean

/-- Compiled from `refinement-types001.bs`:L27 (`#r-narrow-atom`). -/
def isNarrowAtom {C : Type} [CharLike C] (c : C) : Bool :=
  (0x0000 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x007F)

/-- Compiled from `refinement-types001.bs`:L30 (`#r-narrow-seq`). -/
def isNarrowSeq {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : Bool :=
  (StringLike.toChars s).all (fun char => isNarrowAtom char)

/-- Refinement type compiled from `refinement-types001.bs`:L30 (`#r-narrow-seq`). -/
structure NarrowSeq where
  val : String
  valid : isNarrowSeq val = true := by decide

@[ext] theorem NarrowSeq.ext {left right : NarrowSeq} (eqVal : left.val = right.val) : left = right := by
  cases left; cases right; cases eqVal; rfl

instance : DecidableEq NarrowSeq := fun left right =>
  match decEq left.val right.val with
  | isTrue eqVal => isTrue (by cases left; cases right; cases eqVal; rfl)
  | isFalse neqVal => isFalse (fun eqProof => neqVal (congrArg NarrowSeq.val eqProof))

instance : Bikeshed2Lean.ValueIdentity NarrowSeq where

instance : Repr NarrowSeq where
  reprPrec value prec := reprPrec value.val prec

instance : Coe NarrowSeq String := ⟨NarrowSeq.val⟩

def NarrowSeq.of? (value : String) : Option NarrowSeq :=
  if valid : isNarrowSeq value = true then some ⟨value, valid⟩ else none

@[simp] def NarrowSeq.toList (str : NarrowSeq) : List Char :=
  str.val.toList

/-- Compiled from `refinement-types001.bs`:L31 (`#r-wide-seq`). -/
def isWideSeq {S : Type} {C : Type} [StringLike S C] [CharLike C] (s : S) : Bool :=
  (StringLike.toChars s).all (fun char => (0x0000 ≤ CharLike.toNat char && CharLike.toNat char ≤ 0x00FF))

/-- Refinement type compiled from `refinement-types001.bs`:L31 (`#r-wide-seq`). -/
structure WideSeq where
  val : String
  valid : isWideSeq val = true := by decide

@[ext] theorem WideSeq.ext {left right : WideSeq} (eqVal : left.val = right.val) : left = right := by
  cases left; cases right; cases eqVal; rfl

instance : DecidableEq WideSeq := fun left right =>
  match decEq left.val right.val with
  | isTrue eqVal => isTrue (by cases left; cases right; cases eqVal; rfl)
  | isFalse neqVal => isFalse (fun eqProof => neqVal (congrArg WideSeq.val eqProof))

instance : Bikeshed2Lean.ValueIdentity WideSeq where

instance : Repr WideSeq where
  reprPrec value prec := reprPrec value.val prec

instance : Coe WideSeq String := ⟨WideSeq.val⟩

def WideSeq.of? (value : String) : Option WideSeq :=
  if valid : isWideSeq value = true then some ⟨value, valid⟩ else none

@[simp] def WideSeq.toList (str : WideSeq) : List Char :=
  str.val.toList

/-- Compiled from `refinement-types001.bs`:L23 (`#r-decode-wide`). -/
def decodeWide (input : List UInt8) : WideSeq :=
  ⟨String.ofList (input.map (fun byte => Char.ofNat byte.toNat)), by
    simp only [isWideSeq, Bikeshed2Lean.StringLike.toChars_string, String.toList_ofList, List.all_eq_true, List.mem_map, Bikeshed2Lean.CharLike.toNat_char, Bool.and_eq_true, decide_eq_true_eq]
    rintro _ ⟨byte, _, rfl⟩
    rw [Bikeshed2Lean.char_ofNat_uint8_toNat]
    have := byte.toNat_lt
    omega⟩

/-- Compiled from `refinement-types001.bs`:L34 (`#r-encode-wide`). -/
def encodeWide (input : WideSeq) : List UInt8 :=
  input.val.toList.map (fun char => UInt8.ofNat char.toNat)

/-- Compiled from `refinement-types001.bs`:L38 (`#r-encode-narrow`). -/
def encodeNarrow (input : NarrowSeq) : List UInt8 :=
  (encodeWide (⟨(input).val, by have validProof := (input).valid; simp only [isNarrowSeq, isWideSeq, isNarrowAtom, Bikeshed2Lean.StringLike.toChars_string, Bikeshed2Lean.CharLike.toNat_char, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at validProof ⊢; intro char charMem; have := validProof char charMem; omega⟩ : WideSeq))

end SynthRef

end
