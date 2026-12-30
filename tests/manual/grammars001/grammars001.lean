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
@[b2l_pred] def isLetter (char : Char) : Bool :=
  (0x0061 ≤ char.toNat && char.toNat ≤ 0x007A)

/-- Compiled from `grammars001.bs`:L19 (`#numeral`). -/
@[b2l_pred] def isNumeral (char : Char) : Bool :=
  (0x0030 ≤ char.toNat && char.toNat ≤ 0x0039)

/-- Compiled from `grammars001.bs`:L20 (`#magic-prefix`). -/
def magicPrefix : String :=
  "zap"

/-- Compiled from `grammars001.bs`:L22 (`#escaped-pair`). -/
@[b2l_pred] def escapeAtomList (chars : List Char) : Bool :=
  Bikeshed2Lean.hasPairMatching '%' isNumeral chars

@[b2l_pred] def escapeAtom (str : String) : Bool :=
  escapeAtomList str.toList

/-- Compiled from `grammars001.bs`:L23 (`#token-atom`). -/
@[b2l_pred] def tokenAtom (excluded : Char → Bool) (chars : List Char) : Bool :=
  Bikeshed2Lean.matchesEscapedUnits isLetter '%' isNumeral excluded chars

/-- Compiled from `grammars001.bs`:L25 (`#word`). -/
def isWord (input : String) : Prop :=
  input ≠ "" ∧ (∀ char ∈ input.toList, (isLetter char) = true)

/-- Compiled from `grammars001.bs`:L26 (`#number`). -/
def isNumber (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String), (∃ char : Char, part1 = String.singleton char ∧ (isNumeral char) = true) ∧ (∀ char ∈ part2.toList, (isNumeral char) = true) ∧ input = part1 ++ part2

/-- Compiled from `grammars001.bs`:L27 (`#pair`). -/
def isPair (input : String) : Prop :=
  ∃ (part1 : String) (part2 : String), (isWord part1) ∧ (part2 = "" ∨ (isNumber part2)) ∧ input = part1 ++ ":" ++ part2

/-- Compiled from `grammars001.bs`:L28 (`#dotted`). -/
def isDottedWords (input : String) : Prop :=
  ∃ segments : List String, segments.length ≥ 1 ∧ (∀ segment ∈ segments, isWord segment) ∧ input = String.ofList (List.intercalate ['.'] (segments.map String.toList))

/-- Compiled from `grammars001.bs`:L29 (`#non-magic`). -/
def isNonMagicWord (input : String) : Prop :=
  (isWord input) ∧ input.startsWith magicPrefix = false

/-- Compiled from `grammars001.bs`:L30 (`#small-int`). -/
def isSmallRange (input : String) : Prop :=
  Bikeshed2Lean.isRadixInRange 10 0 255 input = true

/-- Compiled from `grammars001.bs`:L32 (`#tagged`). -/
def isTagged (mode : String) (input : String) : Prop :=
  (if (Bikeshed2Lean.isIdentical (mode) ("fast")) then (isWord input) else (isPair input))

end SynthGram

end
