module

public import Bikeshed2Lean

@[expose] public section

open Bikeshed2Lean

namespace SynthWrap

def isSmallChar {C : Type} [CharLike C] (c : C) : Bool :=
  0x0000 ≤ CharLike.toNat c && CharLike.toNat c ≤ 0x007F

def isSmallTag {S C : Type} [StringLike S C] [CharLike C] (s : S) : Bool :=
  (StringLike.toChars s).all isSmallChar

structure SmallTag where
  val : String
  valid : isSmallTag val = true := by decide
  deriving DecidableEq, Repr

instance : Coe SmallTag String := ⟨SmallTag.val⟩

def SmallTag.length (s : SmallTag) : Nat := s.val.length

structure NonEmptyTag where
  val : SmallTag
  nonEmpty : val.val ≠ ""
  deriving DecidableEq, Repr

def normalizeTag (s : String) (beStrict : Bool) : Option (if beStrict then NonEmptyTag else SmallTag) :=
  if h : isSmallTag s = true then
    let st : SmallTag := ⟨s, h⟩
    match beStrict with
    | true => if hne : st.val ≠ "" then some ⟨st, hne⟩ else none
    | false => some st
  else
    none

end SynthWrap

end
