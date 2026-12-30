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

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L39 (`#wide-mode`). -/
@[b2l_pred] def isWideMode (m : ModeTag) : Bool :=
  (Bikeshed2Lean.isIdentical (m) (ModeTag.modeB)) || (Bikeshed2Lean.isIdentical (m) (ModeTag.modeC))

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L42 (`#normalize-mode`). -/
def normalizeMode (m : ModeTag) : ModeTag := Id.run do
  if (Bikeshed2Lean.isIdentical (m) (ModeTag.fallback)) || (isWideMode m) then
    return ModeTag.modeA
  return m

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L120 (`#byte-to-char`). -/
def byteToChar (b : UInt8) : Char := Id.run do
  return (Char.ofNat (b.toNat))

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L127 (`#char-to-byte`). -/
def charToByte (c : Char) : UInt8 := Id.run do
  return (UInt8.ofNat c.toNat)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L50 (`#require-writer`). -/
def requireWriter (m : ModeTag) (_precondition : Bikeshed2Lean.isIdentical (m) (ModeTag.fallback) = false ∧ isWideMode m = false := by b2l_assert) : Driver Char UInt8 := Id.run do
  return (SynthQueue.Driver.mkWriterFrom m charToByte)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L134 (`#run-driver`). -/
def runDriver {α : Type} {β : Type} (drv : Driver α β) (inp : StreamBuf α) (out : StreamBuf β) (pol : FaultPolicy) : Status β × StreamBuf α × StreamBuf β := Id.run do
  return (SynthQueue.Driver.exec drv inp out pol)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L58 (`#decode-with-header`). -/
def decodeWithHeader (buf : StreamBuf UInt8) (output : StreamBuf Char := []) : StreamBuf Char := Id.run do
  let mut buf := buf
  let hdr := ((Bikeshed2Lean.SeqLike.ofList ((SynthQueue.StreamBuf.peekN 3 buf))) : SynthQueue.OctetSeq)
  if (Bikeshed2Lean.isIdentical (hdr) ((Bikeshed2Lean.SeqLike.ofList [(0xEF : UInt8), (0xBB : UInt8), (0xBF : UInt8)]))) then
    (_, buf) := (SynthQueue.StreamBuf.readN 3 buf)
  let (_, _, output) := (SynthQueue.pump (SynthQueue.Driver.mkReaderFrom ModeTag.modeA (byteToChar, fun n => n + 1)) buf output FaultPolicy.substitute runDriver)
  return output

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L68 (`#decode-or-fail`). -/
def decodeOrFail (buf : StreamBuf UInt8) (output : StreamBuf Char := []) : Option (StreamBuf Char) := Id.run do
  let (status, _, output) := (SynthQueue.pump (SynthQueue.Driver.mkReaderFrom ModeTag.modeA (byteToChar, fun n => n + 1)) buf output FaultPolicy.abort runDriver)
  if (match status with | .fault _ => true | _ => false) then
    return none
  return some (output)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L77 (`#encode-stream`). -/
def encodeStream (buf : StreamBuf Char) (m : ModeTag) (output : StreamBuf UInt8 := []) : StreamBuf UInt8 := Id.run do
  let w := (SynthQueue.Driver.mkWriterFrom m charToByte)
  let (_, _, output) := (SynthQueue.pump w buf output FaultPolicy.numeric runDriver)
  return output

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L86 (`#fast-encode`). -/
def fastEncode (buf : StreamBuf Char) (output : StreamBuf UInt8 := []) : StreamBuf UInt8 :=
  (encodeStream buf ModeTag.modeA output)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L90 (`#encode-chunk-or-fail`). -/
def encodeChunkOrFail (buf : StreamBuf Char) (w : Driver Char UInt8) (output : StreamBuf UInt8) : Option Nat × StreamBuf UInt8 × StreamBuf Char := Id.run do
  let (status, buf, output) := (SynthQueue.pump w buf output FaultPolicy.abort runDriver)
  let output := SynthQueue.StreamBuf.pushOpt output (none : Option UInt8)
  match status with
  | .fault payload =>
    return ((some (((payload.getD default).toNat))), output, buf)
  | _ => pure ()
  return (none, output, buf)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L106 (`#encode-text`). -/
def encodeText (s : String) : List UInt8 := Id.run do
  return (fastEncode (s.toList))

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L113 (`#decode-text`). -/
def decodeText (bs : List UInt8) : String := Id.run do
  return (String.ofList (decodeWithHeader bs))

end SynthQueue

end
