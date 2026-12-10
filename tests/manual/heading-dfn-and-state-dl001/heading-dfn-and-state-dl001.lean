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
def packetDecoder (state : PacketState) (pipe : Pipe UInt8) (byte : Option UInt8) : StepOut Char × Pipe UInt8 × PacketState := Id.run do
  let mut state := state
  if (byte.isNone) && (!(Bikeshed2Lean.isIdentical (state.packetBytesNeeded) (0))) then
    state := { state with packetBytesNeeded := 0 }
    return (StepOut.err, pipe, state)
  match byte with
  | none =>
    return (StepOut.done, pipe, state)
  | some byte =>
    if (Bikeshed2Lean.isIdentical (state.packetBytesNeeded) (0)) then
      if (0x00 ≤ byte && byte ≤ 0x7F) then
        return ((Char.ofNat (byte.toNat)), pipe, state)
      else if (0xC2 ≤ byte && byte ≤ 0xDF) then
        state := { state with packetBytesNeeded := 1 }
        state := { state with packetAccum := ((byte.toNat) &&& (0x1F : Nat)) }
      else if (0xE0 ≤ byte && byte ≤ 0xEF) then
        if (Bikeshed2Lean.isIdentical (byte) (0xE0)) then
          state := { state with packetLower := 0xA0 }
        if (Bikeshed2Lean.isIdentical (byte) (0xED)) then
          state := { state with packetUpper := 0x9F }
        state := { state with packetBytesNeeded := 2 }
        state := { state with packetAccum := ((byte.toNat) &&& 0xf) }
      else if (0xF0 ≤ byte && byte ≤ 0xF4) then
        if (Bikeshed2Lean.isIdentical (byte) (0xF0)) then
          state := { state with packetLower := 0x90 }
        if (Bikeshed2Lean.isIdentical (byte) (0xF4)) then
          state := { state with packetUpper := 0x8F }
        state := { state with packetBytesNeeded := 3 }
        state := { state with packetAccum := ((byte.toNat) &&& 0x7) }
      else
        return (StepOut.err, pipe, state)
      return (StepOut.cont, pipe, state)
    if !(state.packetLower ≤ byte && byte ≤ state.packetUpper) then
      state := { state with packetAccum := 0 }
      state := { state with packetBytesNeeded := 0 }
      state := { state with packetBytesSeen := 0 }
      state := { state with packetLower := 0x80 }
      state := { state with packetUpper := 0xBF }
      let pipe := SynthState.Pipe.prepend pipe (byte)
      return (StepOut.err, pipe, state)
    state := { state with packetLower := 0x80 }
    state := { state with packetUpper := 0xBF }
    state := { state with packetAccum := ((state.packetAccum <<< 6) ||| ((byte.toNat) &&& (0x3F : Nat))) }
    state := { state with packetBytesSeen := state.packetBytesSeen + 1 }
    if (state.packetBytesSeen != state.packetBytesNeeded) then
      return (StepOut.cont, pipe, state)
    let val := state.packetAccum
    state := { state with packetAccum := 0 }
    state := { state with packetBytesNeeded := 0 }
    state := { state with packetBytesSeen := 0 }
    return ((Char.ofNat val), pipe, state)

end SynthState

end
