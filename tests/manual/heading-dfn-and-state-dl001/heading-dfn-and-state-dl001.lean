module

public import Bikeshed2Lean
public import SynthState.Prelude

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `heading-dfn-and-state-dl001.bs`.
-/

@[expose] public section

namespace SynthState

open Bikeshed2Lean

/-- Compiled from `heading-dfn-and-state-dl001.bs`:L24. -/
structure PacketState where
  packetAccum : Nat := 0
  packetBytesSeen : Nat := 0
  packetBytesNeeded : Nat := 0
  packetLower : UInt8 := 0x80
  packetUpper : UInt8 := 0xBF
  deriving Repr, Inhabited

/-- Compiled from `heading-dfn-and-state-dl001.bs`:L20 (`#packet-decoder`). -/
def packetDecoder (state : PacketState) (pipe : Pipe UInt8) (byte : Option UInt8) : StepOut Char × Pipe UInt8 × PacketState :=
  if (byte.isNone) && (!(Bikeshed2Lean.isIdentical (state.packetBytesNeeded) (0))) then
    let state_1 := { state with packetBytesNeeded := 0 }
    (StepOut.err, pipe, state_1)
  else
    match byte with
    | none =>
      (StepOut.done, pipe, state)
    | some byte_2 =>
      if (Bikeshed2Lean.isIdentical (state.packetBytesNeeded) (0)) then
        if (0x00 ≤ byte_2 && byte_2 ≤ 0x7F) then
          ((Char.ofNat (byte_2.toNat)), pipe, state)
        else
          if (0xC2 ≤ byte_2 && byte_2 ≤ 0xDF) then
            let state_25 := { state with packetBytesNeeded := 1 }
            let state_26 := { state_25 with packetAccum := ((byte_2.toNat) &&& (0x1F : Nat)) }
            (StepOut.cont, pipe, state_26)
          else
            if (0xE0 ≤ byte_2 && byte_2 ≤ 0xEF) then
              if (Bikeshed2Lean.isIdentical (byte_2) (0xE0)) then
                let state_14 := { state with packetLower := 0xA0 }
                if (Bikeshed2Lean.isIdentical (byte_2) (0xED)) then
                  let state_15 := { state_14 with packetUpper := 0x9F }
                  let state_16 := { state_15 with packetBytesNeeded := 2 }
                  let state_17 := { state_16 with packetAccum := ((byte_2.toNat) &&& 0xf) }
                  (StepOut.cont, pipe, state_17)
                else
                  let state_18 := { state_14 with packetBytesNeeded := 2 }
                  let state_19 := { state_18 with packetAccum := ((byte_2.toNat) &&& 0xf) }
                  (StepOut.cont, pipe, state_19)
              else
                if (Bikeshed2Lean.isIdentical (byte_2) (0xED)) then
                  let state_20 := { state with packetUpper := 0x9F }
                  let state_21 := { state_20 with packetBytesNeeded := 2 }
                  let state_22 := { state_21 with packetAccum := ((byte_2.toNat) &&& 0xf) }
                  (StepOut.cont, pipe, state_22)
                else
                  let state_23 := { state with packetBytesNeeded := 2 }
                  let state_24 := { state_23 with packetAccum := ((byte_2.toNat) &&& 0xf) }
                  (StepOut.cont, pipe, state_24)
            else
              if (0xF0 ≤ byte_2 && byte_2 ≤ 0xF4) then
                if (Bikeshed2Lean.isIdentical (byte_2) (0xF0)) then
                  let state_3 := { state with packetLower := 0x90 }
                  if (Bikeshed2Lean.isIdentical (byte_2) (0xF4)) then
                    let state_4 := { state_3 with packetUpper := 0x8F }
                    let state_5 := { state_4 with packetBytesNeeded := 3 }
                    let state_6 := { state_5 with packetAccum := ((byte_2.toNat) &&& 0x7) }
                    (StepOut.cont, pipe, state_6)
                  else
                    let state_7 := { state_3 with packetBytesNeeded := 3 }
                    let state_8 := { state_7 with packetAccum := ((byte_2.toNat) &&& 0x7) }
                    (StepOut.cont, pipe, state_8)
                else
                  if (Bikeshed2Lean.isIdentical (byte_2) (0xF4)) then
                    let state_9 := { state with packetUpper := 0x8F }
                    let state_10 := { state_9 with packetBytesNeeded := 3 }
                    let state_11 := { state_10 with packetAccum := ((byte_2.toNat) &&& 0x7) }
                    (StepOut.cont, pipe, state_11)
                  else
                    let state_12 := { state with packetBytesNeeded := 3 }
                    let state_13 := { state_12 with packetAccum := ((byte_2.toNat) &&& 0x7) }
                    (StepOut.cont, pipe, state_13)
              else
                (StepOut.err, pipe, state)
      else
        if !(state.packetLower ≤ byte_2 && byte_2 ≤ state.packetUpper) then
          let state_27 := { state with packetAccum := 0 }
          let state_28 := { state_27 with packetBytesNeeded := 0 }
          let state_29 := { state_28 with packetBytesSeen := 0 }
          let state_30 := { state_29 with packetLower := 0x80 }
          let state_31 := { state_30 with packetUpper := 0xBF }
          let pipe_32 := SynthState.Pipe.prepend pipe (byte_2)
          (StepOut.err, pipe_32, state_31)
        else
          let state_33 := { state with packetLower := 0x80 }
          let state_34 := { state_33 with packetUpper := 0xBF }
          let state_35 := { state_34 with packetAccum := ((state_34.packetAccum <<< 6) ||| ((byte_2.toNat) &&& (0x3F : Nat))) }
          let state_36 := { state_35 with packetBytesSeen := state_35.packetBytesSeen + 1 }
          if (state_36.packetBytesSeen != state_36.packetBytesNeeded) then
            (StepOut.cont, pipe, state_36)
          else
            let val := state_36.packetAccum
            let state_37 := { state_36 with packetAccum := 0 }
            let state_38 := { state_37 with packetBytesNeeded := 0 }
            let state_39 := { state_38 with packetBytesSeen := 0 }
            ((Char.ofNat val), pipe, state_39)

end SynthState

end
