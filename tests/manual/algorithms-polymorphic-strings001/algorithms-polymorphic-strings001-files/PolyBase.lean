module

public import Bikeshed2Lean

@[expose] public section

open Bikeshed2Lean

namespace PolyBase

def isSmallChar {C : Type} [CharLike C] (c : C) : Bool :=
  CharLike.toNat c ≤ 0x007F

def isSmallStr {S C : Type} [StringLike S C] [CharLike C] (s : S) : Bool :=
  (StringLike.toChars s).all isSmallChar

structure SmallChar where
  val : Char
  valid : isSmallChar val = true := by decide
  deriving DecidableEq, Repr

instance : Inhabited SmallChar := ⟨⟨'\x00', by decide⟩⟩

instance : CharLike SmallChar where
  toNat c := c.val.toNat
  ofNat n :=
    if h : isSmallChar (Char.ofNat n) = true then ⟨Char.ofNat n, h⟩ else default
  ofChar c :=
    if h : isSmallChar c = true then ⟨c, h⟩ else default

structure SmallStr where
  val : String
  valid : isSmallStr val = true := by decide
  deriving DecidableEq, Repr

instance : Inhabited SmallStr := ⟨⟨"", by decide⟩⟩

instance : StringLike SmallStr SmallChar where
  toChars s :=
    let rec go (cs : List Char) (h : cs.all isSmallChar = true) : List SmallChar :=
      match cs, h with
      | [], _ => []
      | c :: rest, h =>
        have h' : isSmallChar c = true ∧ rest.all isSmallChar = true := by simpa using h
        ⟨c, h'.1⟩ :: go rest h'.2
    go s.val.toList (by simpa [isSmallStr, StringLike.toChars_string] using s.valid)
  ofChars cs :=
    ⟨String.ofList (cs.map (·.val)), by
      simp only [isSmallStr, StringLike.toChars_string, String.toList_ofList, List.all_map]
      exact List.all_eq_true.mpr (fun c _ => c.valid)⟩
  empty := ⟨"", by decide⟩

def splitOn {S C : Type} [StringLike S C] [CharLike C] (s : S) (sep : C) : List S :=
  let sepNat := CharLike.toNat sep
  let rec go (cs : List C) (cur : List C) : List S :=
    match cs with
    | [] => [StringLike.ofChars cur.reverse]
    | c :: rest =>
      if CharLike.toNat c == sepNat then
        StringLike.ofChars cur.reverse :: go rest []
      else
        go rest (c :: cur)
  go (StringLike.toChars s) []

def toLower {S C : Type} [StringLike S C] [CharLike C] (s : S) : S :=
  StringLike.ofChars <| (StringLike.toChars s).map fun c =>
    let n := CharLike.toNat c
    if 0x0041 ≤ n && n ≤ 0x005A then CharLike.ofNat (n + 32) else c

end PolyBase

end
