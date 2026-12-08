module

public import Bikeshed2Lean

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `html-reflection001.bs`.
-/

@[expose] public section

namespace SynthHtml

open Bikeshed2Lean

/-- Compiled from `html-reflection001.bs`:L17 (`#alpha-rune`). -/
def isAlphaRune (c : Char) : Bool :=
  c == 'a'

/-- Compiled from `html-reflection001.bs`:L22 (`#direct-rune`). -/
def isDirectRune (c : Char) : Bool :=
  c == 'b'

/-- Compiled from `html-reflection001.bs`:L23 (`#para-num`). -/
def paraNum : Nat :=
  9

/-- Compiled from `html-reflection001.bs`:L26 (`#sec-num`). -/
def sectionNumber : Nat :=
  12

/-- Compiled from `html-reflection001.bs`:L30 (`#op-check-alpha`). -/
def checkAlpha (c : Char) : Bool :=
  if (isAlphaRune c) then
    true
  else
    false

/-- Compiled from `html-reflection001.bs`:L37 (`#anon-check`). -/
def checkDirect (c : Char) : Bool :=
  if (isDirectRune c) then
    true
  else
    false

/-- Compiled from `html-reflection001.bs`:L46 (`#op-countdown`). -/
def countdown (n : Nat) : Nat :=
  let rec whileLoop_1 (n_l : Nat) : Except (Nat) (Nat) :=
    if (n_l > 0) then
      let n_2 := n_l - 1
      whileLoop_1 n_2
    else
      Except.ok n_l
  termination_by n_l
  decreasing_by all_goals (try simp_all; try omega)
  let whileRes_3 := whileLoop_1 n
  match whileRes_3 with
  | .error r => r
  | .ok n_4 =>
    n_4

/-- Compiled from `html-reflection001.bs`:L58. -/
inductive TblKind where
  | one
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity TblKind where

/-- Compiled from `html-reflection001.bs`:L62. -/
inductive DlKind where
  | two
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity DlKind where

/-- Compiled from `html-reflection001.bs`:L67. -/
inductive UlKind where
  | three
  deriving DecidableEq, Repr

instance : Bikeshed2Lean.ValueIdentity UlKind where

end SynthHtml

end
