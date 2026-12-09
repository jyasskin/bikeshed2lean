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

/-- Compiled from `heading-dfn-and-state-dl001.bs`:L27. -/
structure PacketState where
  packetAccum : Nat := 0
  packetBytesSeen : Nat := 0
  packetBytesNeeded : Nat := 0
  packetLower : UInt8 := 0x80
  packetUpper : UInt8 := 0xBF
  deriving Repr, Inhabited

/-- Compiled from `heading-dfn-and-state-dl001.bs`:L23 (`#packet-decoder`). -/
def packetDecoder (state : PacketState) (pipe : Pipe UInt8) (byte : Option UInt8) : StepOut Char × Pipe UInt8 × PacketState :=
  if (byte.isNone) && (!(Bikeshed2Lean.isIdentical (state.packetBytesNeeded) (0))) then
    let state := { state with packetBytesNeeded := 0 }
    (StepOut.err, pipe, state)
  else
    match byte with
    | none =>
      (StepOut.done, pipe, state)
    | some byte =>
      if (Bikeshed2Lean.isIdentical (state.packetBytesNeeded) (0)) then
        if (0x00 ≤ byte && byte ≤ 0x7F) then
          ((Char.ofNat (byte.toNat)), pipe, state)
        else
          if (0xC2 ≤ byte && byte ≤ 0xDF) then
            let state := { state with packetBytesNeeded := 1 }
            let state := { state with packetAccum := ((byte.toNat) &&& (0x1F : Nat)) }
            (StepOut.cont, pipe, state)
          else
            if (0xE0 ≤ byte && byte ≤ 0xEF) then
              if (Bikeshed2Lean.isIdentical (byte) (0xE0)) then
                let state := { state with packetLower := 0xA0 }
                if (Bikeshed2Lean.isIdentical (byte) (0xED)) then
                  let state := { state with packetUpper := 0x9F }
                  let state := { state with packetBytesNeeded := 2 }
                  let state := { state with packetAccum := ((byte.toNat) &&& 0xf) }
                  (StepOut.cont, pipe, state)
                else
                  let state := { state with packetBytesNeeded := 2 }
                  let state := { state with packetAccum := ((byte.toNat) &&& 0xf) }
                  (StepOut.cont, pipe, state)
              else
                if (Bikeshed2Lean.isIdentical (byte) (0xED)) then
                  let state := { state with packetUpper := 0x9F }
                  let state := { state with packetBytesNeeded := 2 }
                  let state := { state with packetAccum := ((byte.toNat) &&& 0xf) }
                  (StepOut.cont, pipe, state)
                else
                  let state := { state with packetBytesNeeded := 2 }
                  let state := { state with packetAccum := ((byte.toNat) &&& 0xf) }
                  (StepOut.cont, pipe, state)
            else
              if (0xF0 ≤ byte && byte ≤ 0xF4) then
                if (Bikeshed2Lean.isIdentical (byte) (0xF0)) then
                  let state := { state with packetLower := 0x90 }
                  if (Bikeshed2Lean.isIdentical (byte) (0xF4)) then
                    let state := { state with packetUpper := 0x8F }
                    let state := { state with packetBytesNeeded := 3 }
                    let state := { state with packetAccum := ((byte.toNat) &&& 0x7) }
                    (StepOut.cont, pipe, state)
                  else
                    let state := { state with packetBytesNeeded := 3 }
                    let state := { state with packetAccum := ((byte.toNat) &&& 0x7) }
                    (StepOut.cont, pipe, state)
                else
                  if (Bikeshed2Lean.isIdentical (byte) (0xF4)) then
                    let state := { state with packetUpper := 0x8F }
                    let state := { state with packetBytesNeeded := 3 }
                    let state := { state with packetAccum := ((byte.toNat) &&& 0x7) }
                    (StepOut.cont, pipe, state)
                  else
                    let state := { state with packetBytesNeeded := 3 }
                    let state := { state with packetAccum := ((byte.toNat) &&& 0x7) }
                    (StepOut.cont, pipe, state)
              else
                (StepOut.err, pipe, state)
      else
        if !(state.packetLower ≤ byte && byte ≤ state.packetUpper) then
          let state := { state with packetAccum := 0 }
          let state := { state with packetBytesNeeded := 0 }
          let state := { state with packetBytesSeen := 0 }
          let state := { state with packetLower := 0x80 }
          let state := { state with packetUpper := 0xBF }
          let pipe := SynthState.Pipe.prepend pipe (byte)
          (StepOut.err, pipe, state)
        else
          let state := { state with packetLower := 0x80 }
          let state := { state with packetUpper := 0xBF }
          let state := { state with packetAccum := ((state.packetAccum <<< 6) ||| ((byte.toNat) &&& (0x3F : Nat))) }
          let state := { state with packetBytesSeen := state.packetBytesSeen + 1 }
          if (state.packetBytesSeen != state.packetBytesNeeded) then
            (StepOut.cont, pipe, state)
          else
            let val := state.packetAccum
            let state := { state with packetAccum := 0 }
            let state := { state with packetBytesNeeded := 0 }
            let state := { state with packetBytesSeen := 0 }
            ((Char.ofNat val), pipe, state)

end SynthState

end
