module

public import Bikeshed2Lean
public import SynthQueue.Prelude

/-!
AUTO-GENERATED FILE — DO NOT EDIT DIRECTLY.
Compiled mechanically by `bikeshed2lean.py` from `disjunctive-pred-and-queues001.bs`.
-/

@[expose] public section

namespace SynthQueue

open Bikeshed2Lean

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L35 (`#wide-mode`). -/
def isWideMode (m : ModeTag) : Bool :=
  (Bikeshed2Lean.isIdentical (m) (SynthQueue.ModeTag.modeB)) || (Bikeshed2Lean.isIdentical (m) (SynthQueue.ModeTag.modeC))

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L38 (`#normalize-mode`). -/
def normalizeMode (m : ModeTag) : ModeTag := Id.run do
  if (Bikeshed2Lean.isIdentical (m) (SynthQueue.ModeTag.fallback)) || (isWideMode m) then
    return SynthQueue.ModeTag.modeA
  return m

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L110 (`#byte-to-char`). -/
def byteToChar (b : UInt8) : Char := Id.run do
  return (Char.ofNat (b.toNat))

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L117 (`#char-to-byte`). -/
def charToByte (c : Char) : UInt8 := Id.run do
  return (UInt8.ofNat c.toNat)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L46 (`#require-writer`). -/
def requireWriter (m : ModeTag) (_precondition : Bikeshed2Lean.isIdentical (m) (SynthQueue.ModeTag.fallback) = false ∧ isWideMode m = false) : Driver Char UInt8 := Id.run do
  return (SynthQueue.Driver.mkWriterFrom m charToByte)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L124 (`#run-driver`). -/
def runDriver {α : Type} {β : Type} (drv : Driver α β) (inp : StreamBuf α) (out : StreamBuf β) (pol : FaultPolicy) : Status β × StreamBuf α × StreamBuf β := Id.run do
  return (SynthQueue.Driver.exec drv inp out pol)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L54 (`#decode-with-header`). -/
def decodeWithHeader (buf : StreamBuf UInt8) (output : StreamBuf Char := []) : StreamBuf Char := Id.run do
  let mut buf := buf
  let hdr := ((Bikeshed2Lean.SeqLike.ofList ((SynthQueue.StreamBuf.peekN 3 buf))) : SynthQueue.OctetSeq)
  if (Bikeshed2Lean.isIdentical (hdr) ((Bikeshed2Lean.SeqLike.ofList [(0xEF : UInt8), (0xBB : UInt8), (0xBF : UInt8)]))) then
    (_, buf) := (SynthQueue.StreamBuf.readN 3 buf)
  let (_, _, output) := (SynthQueue.pump (SynthQueue.Driver.mkReaderFrom SynthQueue.ModeTag.modeA (byteToChar, fun n => n + 1)) buf output .substitute runDriver)
  return output

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L64 (`#decode-or-fail`). -/
def decodeOrFail (buf : StreamBuf UInt8) (output : StreamBuf Char := []) : Option (StreamBuf Char) := Id.run do
  let (status, _, output) := (SynthQueue.pump (SynthQueue.Driver.mkReaderFrom SynthQueue.ModeTag.modeA (byteToChar, fun n => n + 1)) buf output .abort runDriver)
  match status with
  | .fault _ =>
    return none
  | _ =>
    return some (output)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L73 (`#encode-stream`). -/
def encodeStream (buf : StreamBuf Char) (m : ModeTag) (output : StreamBuf UInt8 := []) : StreamBuf UInt8 := Id.run do
  let w := (SynthQueue.Driver.mkWriterFrom m charToByte)
  let (_, _, output) := (SynthQueue.pump w buf output .numeric runDriver)
  return output

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L82 (`#fast-encode`). -/
def fastEncode (buf : StreamBuf Char) (output : StreamBuf UInt8 := []) : StreamBuf UInt8 :=
  (encodeStream buf SynthQueue.ModeTag.modeA output)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L86 (`#encode-chunk-or-fail`). -/
def encodeChunkOrFail (buf : StreamBuf Char) (w : Driver Char UInt8) (output : StreamBuf UInt8) : Option Nat × StreamBuf UInt8 × StreamBuf Char := Id.run do
  let (status, buf, output) := (SynthQueue.pump w buf output .abort runDriver)
  let output := SynthQueue.StreamBuf.pushOpt output (none : Option UInt8)
  match status with
  | .fault payload =>
    return ((some (((payload.getD default).toNat))), output, buf)
  | _ =>
    return (none, output, buf)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L96 (`#encode-text`). -/
def encodeText (s : String) : List UInt8 := Id.run do
  return (fastEncode (s.toList))

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L103 (`#decode-text`). -/
def decodeText (bs : List UInt8) : String := Id.run do
  return (String.ofList (decodeWithHeader bs))

end SynthQueue

end
