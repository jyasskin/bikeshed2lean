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

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L32 (`#wide-mode`). -/
def isWideMode (m : ModeTag) : Bool :=
  (Bikeshed2Lean.isIdentical (m) (SynthQueue.ModeTag.modeB)) || (Bikeshed2Lean.isIdentical (m) (SynthQueue.ModeTag.modeC))

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L35 (`#normalize-mode`). -/
def normalizeMode (m : ModeTag) : ModeTag :=
  if (Bikeshed2Lean.isIdentical (m) (SynthQueue.ModeTag.fallback)) || (isWideMode m) then
    SynthQueue.ModeTag.modeA
  else
    m

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L107 (`#byte-to-char`). -/
def byteToChar (b : UInt8) : Char :=
  (Char.ofNat (b.toNat))

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L114 (`#char-to-byte`). -/
def charToByte (c : Char) : UInt8 :=
  (UInt8.ofNat c.toNat)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L43 (`#require-writer`). -/
def requireWriter (m : ModeTag) (_h_assert_1 : m ≠ SynthQueue.ModeTag.fallback ∧ isWideMode m = false) : Driver Char UInt8 :=
  let _ := Bikeshed2Lean.isIdentical (m) (m)
  (SynthQueue.Driver.mkWriterFrom m charToByte)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L121 (`#run-driver`). -/
def runDriver {α : Type} {β : Type} (drv : Driver α β) (inp : StreamBuf α) (out : StreamBuf β) (pol : FaultPolicy) : Status β × StreamBuf α × StreamBuf β :=
  (SynthQueue.Driver.exec drv inp out pol)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L51 (`#decode-with-header`). -/
def decodeWithHeader (buf : StreamBuf UInt8) (output : StreamBuf Char := []) : StreamBuf Char :=
  let hdr := ((Bikeshed2Lean.SeqLike.ofList ((SynthQueue.StreamBuf.peekN 3 buf))) : SynthQueue.OctetSeq)
  if (Bikeshed2Lean.isIdentical (hdr) ((Bikeshed2Lean.SeqLike.ofList [(0xEF : UInt8), (0xBB : UInt8), (0xBF : UInt8)]))) then
    let (_, buf_1) := (SynthQueue.StreamBuf.readN 3 buf)
    let (_, _, output_2) := (SynthQueue.pump (SynthQueue.Driver.mkReaderFrom SynthQueue.ModeTag.modeA (byteToChar, fun n => n + 1)) buf_1 output .substitute runDriver)
    output_2
  else
    let (_, _, output_3) := (SynthQueue.pump (SynthQueue.Driver.mkReaderFrom SynthQueue.ModeTag.modeA (byteToChar, fun n => n + 1)) buf output .substitute runDriver)
    output_3

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L61 (`#decode-or-fail`). -/
def decodeOrFail (buf : StreamBuf UInt8) (output : StreamBuf Char := []) : Option (StreamBuf Char) :=
  let (status, _, output_1) := (SynthQueue.pump (SynthQueue.Driver.mkReaderFrom SynthQueue.ModeTag.modeA (byteToChar, fun n => n + 1)) buf output .abort runDriver)
  match status with
  | .fault _ =>
    none
  | _ =>
    some (output_1)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L70 (`#encode-stream`). -/
def encodeStream (buf : StreamBuf Char) (m : ModeTag) (output : StreamBuf UInt8 := []) : StreamBuf UInt8 :=
  let w := (SynthQueue.Driver.mkWriterFrom m charToByte)
  let (_, _, output_1) := (SynthQueue.pump w buf output .numeric runDriver)
  output_1

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L79 (`#fast-encode`). -/
def fastEncode (buf : StreamBuf Char) (output : StreamBuf UInt8 := []) : StreamBuf UInt8 :=
  (encodeStream buf SynthQueue.ModeTag.modeA output)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L83 (`#encode-chunk-or-fail`). -/
def encodeChunkOrFail (buf : StreamBuf Char) (w : Driver Char UInt8) (output : StreamBuf UInt8) : Option Nat × StreamBuf UInt8 × StreamBuf Char :=
  let (status, buf_1, output_2) := (SynthQueue.pump w buf output .abort runDriver)
  let output_3 := SynthQueue.StreamBuf.pushOpt output_2 (none : Option UInt8)
  match status with
  | .fault _payload_4 =>
    ((some (((_payload_4.getD default).toNat))), output_3, buf_1)
  | _ =>
    (none, output_3, buf_1)

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L93 (`#encode-text`). -/
def encodeText (s : String) : List UInt8 :=
  (fastEncode (s.toList))

/-- Compiled from `disjunctive-pred-and-queues001.bs`:L100 (`#decode-text`). -/
def decodeText (bs : List UInt8) : String :=
  (String.ofList (decodeWithHeader bs))

end SynthQueue

end
