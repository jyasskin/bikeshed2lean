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
def isDigitRune (c : Char) : Bool :=
  (0x0030 ≤ c.toNat && c.toNat ≤ 0x0039)

/-- Compiled from `constants-and-sets001.bs`:L24 (`#small-rune`). -/
def isSmallRune (c : Char) : Bool :=
  c == '!' || isDigitRune c

/-- Compiled from `constants-and-sets001.bs`:L25 (`#nonzero-digit`). -/
def isNonzeroDigitRune (c : Char) : Bool :=
  (isDigitRune c && c != '0')

/-- Compiled from `constants-and-sets001.bs`:L26 (`#low-byte`). -/
def isLowByte (b : UInt8) : Bool :=
  (0x00 ≤ b && b ≤ 0x1F) || b == 0x7F

/-- Compiled from `constants-and-sets001.bs`:L27 (`#high-rune`). -/
def isHighRune {C : Type} [CharLike C] (c : C) : Bool :=
  CharLike.toNat c == 0x0009 || CharLike.toNat c == 0x000A || CharLike.toNat c == 0x10000

/-- Compiled from `constants-and-sets001.bs`:L30 (`#base-band`). -/
def isBaseBand (c : Char) : Bool :=
  isDigitRune c || c == '-'

/-- Compiled from `constants-and-sets001.bs`:L31 (`#ext-band`). -/
def isExtendedBand (c : Char) : Bool :=
  isBaseBand c || c == '+'

/-- Set family enum generated from `constants-and-sets001.bs` `TokenBand` set-family definitions. -/
inductive TokenBand where
  | base
  | extended
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity TokenBand where

def TokenBand.contains : TokenBand → Char → Bool
  | .base => isBaseBand
  | .extended => isExtendedBand

/-- Compiled from `constants-and-sets001.bs`:L33 (`#check-digit`). -/
def checkDigit (c : Char) : Bool :=
  isDigitRune c

end SynthSets

end
