module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `grammars001.bs`.
-/

@[expose] public section

namespace SynthGram

open Bikeshed2Lean

/-- Compiled from `grammars001.bs`:L18 (`#letter`). -/
def isLetter (c : Char) : Bool :=
  (0x0061 ≤ c.toNat && c.toNat ≤ 0x007A)

/-- Compiled from `grammars001.bs`:L19 (`#numeral`). -/
def isNumeral (c : Char) : Bool :=
  (0x0030 ≤ c.toNat && c.toNat ≤ 0x0039)

/-- Compiled from `grammars001.bs`:L20 (`#magic-prefix`). -/
def magicPrefix : String :=
  "zap"

/-- Compiled from `grammars001.bs`:L22 (`#escaped-pair`). -/
def escapeAtomList (cs : List Char) : Bool :=
  Bikeshed2Lean.hasPairMatching '%' isNumeral cs

def escapeAtom (s : String) : Bool :=
  escapeAtomList s.toList

/-- Compiled from `grammars001.bs`:L23 (`#token-atom`). -/
def tokenAtom (excluded : Char → Bool) (cs : List Char) : Bool :=
  Bikeshed2Lean.matchesEscapedUnits isLetter '%' isNumeral excluded cs

/-- Compiled from `grammars001.bs`:L25 (`#word`). -/
def isWord (s : String) : Prop :=
  s ≠ "" ∧ (∀ c ∈ s.toList, (isLetter c) = true)

/-- Compiled from `grammars001.bs`:L26 (`#number`). -/
def isNumber (s : String) : Prop :=
  ∃ (s1 : String) (s3 : String), (∃ ch2 : Char, s1 = String.singleton ch2 ∧ (isNumeral ch2) = true) ∧ (∀ c ∈ s3.toList, (isNumeral c) = true) ∧ s = s1 ++ s3

/-- Compiled from `grammars001.bs`:L27 (`#pair`). -/
def isPair (s : String) : Prop :=
  ∃ (s4 : String) (s5 : String), (isWord s4) ∧ (s5 = "" ∨ (isNumber s5)) ∧ s = s4 ++ ":" ++ s5

/-- Compiled from `grammars001.bs`:L28 (`#dotted`). -/
def isDottedWords (s : String) : Prop :=
  ∃ parts6 : List String, parts6.length ≥ 1 ∧ (∀ p7 ∈ parts6, isWord p7) ∧ s = String.ofList (List.intercalate ['.'] (parts6.map String.toList))

/-- Compiled from `grammars001.bs`:L29 (`#non-magic`). -/
def isNonMagicWord (s : String) : Prop :=
  (isWord s) ∧ s.startsWith magicPrefix = false

/-- Compiled from `grammars001.bs`:L30 (`#small-int`). -/
def isSmallRange (s : String) : Prop :=
  Bikeshed2Lean.isRadixInRange 10 0 255 s = true

/-- Compiled from `grammars001.bs`:L32 (`#tagged`). -/
def isTagged (mode : String) (s : String) : Prop :=
  (if (Bikeshed2Lean.isIdentical (mode) ("fast")) then (isWord s) else (isPair s))

end SynthGram

end
