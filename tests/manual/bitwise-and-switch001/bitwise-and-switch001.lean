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
def packetEncoder (_unused : Pipe Char) (cp : Option Char) : FrameOut UInt8 := Id.run do
  match cp with
  | none =>
    return FrameOut.done
  | some cp =>
    if (isLowCodePoint cp) then
      return (UInt8.ofNat cp.toNat)
    let (count, offset) := if (0x0080 ≤ cp.toNat && cp.toNat ≤ 0x07FF) then (1, (0xC0 : Nat)) else if (0x0800 ≤ cp.toNat && cp.toNat ≤ 0xFFFF) then (2, (0xE0 : Nat)) else (3, (0xF0 : Nat))
    let bytes := [UInt8.ofNat ((cp.toNat >>> (6 * count)) + offset)]
    let rec loop (bytes : List UInt8) (count : Nat) : Bikeshed2Lean.LoopOutcome (List UInt8 × Nat) (FrameOut UInt8) := Id.run do
      if (count > 0) then
        let temp := (cp.toNat >>> (6 * (count - 1)))
        let bytes := (bytes ++ [(UInt8.ofNat ((0x80 : Nat) ||| (temp &&& (0x3F : Nat))))])
        let count := count - 1
        return loop bytes count
      else
        return Bikeshed2Lean.LoopOutcome.completed (bytes, count)
    termination_by count
    decreasing_by all_goals (try simp_all; try omega)
    match loop bytes count with
    | .earlyReturn value => return value
    | .completed (bytes, _) => return bytes

/-- Compiled from `bitwise-and-switch001.bs`:L62 (`#step-one`). -/
def stepOne {α : Type} {β : Type} {σ : Type} [PipePush β Char] [PipePush β (List UInt8)] (item : Option α) (runner : FrameRunner α β σ) (input : Pipe α) (output : Pipe β) (mode : FaultMode) : FrameOut β × Pipe α × Pipe β × FrameRunner α β σ := Id.run do
  let mut output := output
  let (res, input, runner) := (SynthBits.FrameRunner.run runner input item)
  match res with
  | .done =>
    output := SynthBits.PipePush.pushVal output (none : Option β)
    return (res, input, output, runner)
  | _ =>
    match res with
    | .items items =>
      output := SynthBits.PipePush.pushVal output (items)
    | _ =>
      match res with
      | .fault payload =>
        match mode with
        | .substitute =>
          output := SynthBits.PipePush.pushVal output (Char.ofNat 0xFFFD)
        | .numeric =>
          output := SynthBits.PipePush.pushVal output (([(0x26 : UInt8), (0x23 : UInt8)] ++ ((Bikeshed2Lean.natToDecList ((payload.getD default).toNat)).map (fun char => UInt8.ofNat char.toNat)) ++ [(0x3B : UInt8)]))
        | .abort =>
          return (res, input, output, runner)
      | _ => pure ()
  return (FrameOut.cont, input, output, runner)

/-- Compiled from `bitwise-and-switch001.bs`:L100 (`#pack-nibble`). -/
def packNibble (hi : UInt8) (lo : UInt8) : Nat := Id.run do
  return ((((hi.toNat) &&& (0x0F : Nat)) <<< 4) ||| ((lo.toNat) % 16))

end SynthBits

end
