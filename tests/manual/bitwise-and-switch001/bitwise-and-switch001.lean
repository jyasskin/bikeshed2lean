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
def isLowCodePoint (c : Char) : Bool :=
  (0x0000 ≤ c.toNat && c.toNat ≤ 0x007F)

/-- Compiled from `bitwise-and-switch001.bs`:L25 (`#packet-encoder`). -/
def packetEncoder (_unused : Pipe Char) (cp : Option Char) : FrameOut UInt8 :=
  match cp with
  | none =>
    FrameOut.done
  | some cp_1 =>
    if (isLowCodePoint cp_1) then
      (UInt8.ofNat cp_1.toNat)
    else
      let (count_2, offset_3) := if (0x0080 ≤ cp_1.toNat && cp_1.toNat ≤ 0x07FF) then (1, (0xC0 : Nat)) else if (0x0800 ≤ cp_1.toNat && cp_1.toNat ≤ 0xFFFF) then (2, (0xE0 : Nat)) else (3, (0xF0 : Nat))
      let bytes := [UInt8.ofNat ((cp_1.toNat >>> (6 * count_2)) + offset_3)]
      let rec whileLoop_4 (bytes_l : List UInt8) (count_l : Nat) : Except (FrameOut UInt8) (List UInt8 × Nat) :=
        if (count_l > 0) then
          let temp_5 := (cp_1.toNat >>> (6 * (count_l - 1)))
          let bytes_6 := (bytes_l ++ [(UInt8.ofNat ((0x80 : Nat) ||| (temp_5 &&& (0x3F : Nat))))])
          let count_7 := count_l - 1
          whileLoop_4 bytes_6 count_7
        else
          Except.ok (bytes_l, count_l)
      termination_by count_l
      decreasing_by all_goals (try simp_all; try omega)
      let whileRes_8 := whileLoop_4 bytes count_2
      match whileRes_8 with
      | .error r => r
      | .ok (bytes_9, _) =>
        bytes_9

/-- Compiled from `bitwise-and-switch001.bs`:L62 (`#step-one`). -/
def stepOne {α : Type} {β : Type} {σ : Type} [PipePush β Char] [PipePush β (List UInt8)] (item : Option α) (runner : FrameRunner α β σ) (input : Pipe α) (output : Pipe β) (mode : FaultMode) : FrameOut β × Pipe α × Pipe β × FrameRunner α β σ :=
  let (res, input_1, runner_2) := (SynthBits.FrameRunner.run runner input item)
  match res with
  | .done =>
    let output_3 := SynthBits.PipePush.pushVal output (none : Option β)
    (res, input_1, output_3, runner_2)
  | _ =>
    match res with
    | .items res_4 =>
      let output_5 := SynthBits.PipePush.pushVal output (res_4)
      (FrameOut.cont, input_1, output_5, runner_2)
    | _ =>
      match res with
      | .fault _payload_6 =>
        match mode with
        | .substitute =>
          let output_7 := SynthBits.PipePush.pushVal output (Char.ofNat 0xFFFD)
          (FrameOut.cont, input_1, output_7, runner_2)
        | .numeric =>
          let output_8 := SynthBits.PipePush.pushVal output (([(0x26 : UInt8), (0x23 : UInt8)] ++ ((Bikeshed2Lean.natToDecList ((_payload_6.getD default).toNat)).map (fun c => UInt8.ofNat c.toNat)) ++ [(0x3B : UInt8)]))
          (FrameOut.cont, input_1, output_8, runner_2)
        | .abort =>
          (res, input_1, output, runner_2)
      | _ =>
        (FrameOut.cont, input_1, output, runner_2)

/-- Compiled from `bitwise-and-switch001.bs`:L100 (`#pack-nibble`). -/
def packNibble (hi : UInt8) (lo : UInt8) : Nat :=
  ((((hi.toNat) &&& (0x0F : Nat)) <<< 4) ||| ((lo.toNat) % 16))

end SynthBits

end
