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
def isAlphaRune (char : Char) : Bool :=
  char == 'a'

/-- Compiled from `html-reflection001.bs`:L22 (`#direct-rune`). -/
def isDirectRune (char : Char) : Bool :=
  char == 'b'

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
  let rec loop (n : Nat) : Bikeshed2Lean.LoopOutcome (Nat) (Nat) :=
    if (n > 0) then
      let n := n - 1
      loop n
    else
      Bikeshed2Lean.LoopOutcome.completed n
  termination_by n
  decreasing_by all_goals (try simp_all; try omega)
  let loopResult := loop n
  match loopResult with
  | .earlyReturn value => value
  | .completed n =>
    n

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
