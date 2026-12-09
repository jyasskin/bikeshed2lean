module

public import Bikeshed2Lean
public import SynthBits.Prelude

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `bitwise-and-switch001.bs`.
-/

@[expose] public section

namespace SynthBits

open Bikeshed2Lean

/-- Compiled from `bitwise-and-switch001.bs`:L18 (`#low-cp`). -/
def isLowCodePoint (char : Char) : Bool :=
  (0x0000 ≤ char.toNat && char.toNat ≤ 0x007F)

/-- Compiled from `bitwise-and-switch001.bs`:L25 (`#packet-encoder`). -/
def packetEncoder (_unused : Pipe Char) (cp : Option Char) : FrameOut UInt8 :=
  match cp with
  | none =>
    FrameOut.done
  | some cp =>
    if (isLowCodePoint cp) then
      (UInt8.ofNat cp.toNat)
    else
      let (count, offset) := if (0x0080 ≤ cp.toNat && cp.toNat ≤ 0x07FF) then (1, (0xC0 : Nat)) else if (0x0800 ≤ cp.toNat && cp.toNat ≤ 0xFFFF) then (2, (0xE0 : Nat)) else (3, (0xF0 : Nat))
      let bytes := [UInt8.ofNat ((cp.toNat >>> (6 * count)) + offset)]
      let rec loop (bytes : List UInt8) (count : Nat) : Bikeshed2Lean.LoopOutcome (FrameOut UInt8) (List UInt8 × Nat) :=
        if (count > 0) then
          let temp := (cp.toNat >>> (6 * (count - 1)))
          let bytes := (bytes ++ [(UInt8.ofNat ((0x80 : Nat) ||| (temp &&& (0x3F : Nat))))])
          let count := count - 1
          loop bytes count
        else
          Bikeshed2Lean.LoopOutcome.completed (bytes, count)
      termination_by count
      decreasing_by all_goals (try simp_all; try omega)
      let loopResult := loop bytes count
      match loopResult with
      | .earlyReturn value => value
      | .completed (bytes, _) =>
        bytes

/-- Compiled from `bitwise-and-switch001.bs`:L62 (`#step-one`). -/
def stepOne {α : Type} {β : Type} {σ : Type} [PipePush β Char] [PipePush β (List UInt8)] (item : Option α) (runner : FrameRunner α β σ) (input : Pipe α) (output : Pipe β) (mode : FaultMode) : FrameOut β × Pipe α × Pipe β × FrameRunner α β σ :=
  let (res, input, runner) := (SynthBits.FrameRunner.run runner input item)
  match res with
  | .done =>
    let output := SynthBits.PipePush.pushVal output (none : Option β)
    (res, input, output, runner)
  | _ =>
    match res with
    | .items items =>
      let output := SynthBits.PipePush.pushVal output (items)
      (FrameOut.cont, input, output, runner)
    | _ =>
      match res with
      | .fault payload =>
        match mode with
        | .substitute =>
          let output := SynthBits.PipePush.pushVal output (Char.ofNat 0xFFFD)
          (FrameOut.cont, input, output, runner)
        | .numeric =>
          let output := SynthBits.PipePush.pushVal output (([(0x26 : UInt8), (0x23 : UInt8)] ++ ((Bikeshed2Lean.natToDecList ((payload.getD default).toNat)).map (fun char => UInt8.ofNat char.toNat)) ++ [(0x3B : UInt8)]))
          (FrameOut.cont, input, output, runner)
        | .abort =>
          (res, input, output, runner)
      | _ =>
        (FrameOut.cont, input, output, runner)

/-- Compiled from `bitwise-and-switch001.bs`:L100 (`#pack-nibble`). -/
def packNibble (hi : UInt8) (lo : UInt8) : Nat :=
  ((((hi.toNat) &&& (0x0F : Nat)) <<< 4) ||| ((lo.toNat) % 16))

end SynthBits

end
