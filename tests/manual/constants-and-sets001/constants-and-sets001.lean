module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `constants-and-sets001.bs`.
-/

@[expose] public section

namespace SynthSets

open Bikeshed2Lean

/-- Compiled from `constants-and-sets001.bs`:L17 (`#c-dash`). -/
def dash : Char :=
  '-'

/-- Compiled from `constants-and-sets001.bs`:L18 (`#c-zero`). -/
def zeroByte : UInt8 :=
  0x00

/-- Compiled from `constants-and-sets001.bs`:L19 (`#c-limit`). -/
def maxLimit : Nat :=
  16

/-- Compiled from `constants-and-sets001.bs`:L20 (`#c-tag`). -/
def defaultTag : String :=
  "ok"

/-- Compiled from `constants-and-sets001.bs`:L23 (`#digit-rune`). -/
@[b2l_pred] def isDigitRune (char : Char) : Bool :=
  (0x0030 ≤ char.toNat && char.toNat ≤ 0x0039)

/-- Compiled from `constants-and-sets001.bs`:L24 (`#small-rune`). -/
@[b2l_pred] def isSmallRune (char : Char) : Bool :=
  char == '!' || isDigitRune char

/-- Compiled from `constants-and-sets001.bs`:L25 (`#nonzero-digit`). -/
@[b2l_pred] def isNonzeroDigitRune (char : Char) : Bool :=
  (isDigitRune char && char != '0')

/-- Compiled from `constants-and-sets001.bs`:L26 (`#low-byte`). -/
@[b2l_pred] def isLowByte (byte : UInt8) : Bool :=
  (0x00 ≤ byte && byte ≤ 0x1F) || byte == 0x7F

/-- Compiled from `constants-and-sets001.bs`:L27 (`#high-rune`). -/
@[b2l_pred] def isHighRune {C : Type} [CharLike C] (c : C) : Bool :=
  CharLike.toNat c == 0x0009 || CharLike.toNat c == 0x000A || CharLike.toNat c == 0x10000

/-- Compiled from `constants-and-sets001.bs`:L30 (`#base-band`). -/
@[b2l_pred] def isBaseBand (char : Char) : Bool :=
  isDigitRune char || char == '-'

/-- Compiled from `constants-and-sets001.bs`:L31 (`#ext-band`). -/
@[b2l_pred] def isExtendedBand (char : Char) : Bool :=
  isBaseBand char || char == '+'

/-- Set family enum generated from `constants-and-sets001.bs` `TokenBand` set-family definitions. -/
inductive TokenBand where
  | base
  | extended
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity TokenBand where

@[b2l_pred] def TokenBand.contains : TokenBand → Char → Bool
  | .base => isBaseBand
  | .extended => isExtendedBand

/-- Compiled from `constants-and-sets001.bs`:L33 (`#check-digit`). -/
@[b2l_pred] def checkDigit (char : Char) : Bool :=
  isDigitRune char

end SynthSets

end
