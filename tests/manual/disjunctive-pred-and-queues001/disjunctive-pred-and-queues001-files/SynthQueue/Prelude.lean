module

public import Bikeshed2Lean

@[expose] public section

namespace SynthQueue

abbrev StreamBuf (α : Type) : Type := List α

def StreamBuf.peekN {α : Type} (n : Nat) (q : StreamBuf α) : List α :=
  q.take n

def StreamBuf.readN {α : Type} (n : Nat) (q : StreamBuf α) : List α × StreamBuf α :=
  (q.take n, q.drop n)

def StreamBuf.pushOpt {α : Type} (q : StreamBuf α) : Option α → StreamBuf α
  | none => q
  | some x => q ++ [x]

inductive Status (α : Type) where
  | done
  | items (vals : List α)
  | fault (cp : Option Char := none)
  | cont
  deriving DecidableEq, Repr, Inhabited

inductive FaultPolicy where
  | substitute
  | abort
  | numeric
  deriving DecidableEq, Repr, Inhabited

structure OctetSeq where
  data : List UInt8
  deriving DecidableEq, Repr, Inhabited

instance : Bikeshed2Lean.ValueIdentity OctetSeq where

instance : Bikeshed2Lean.SeqLike OctetSeq UInt8 where
  toList := OctetSeq.data
  ofList := OctetSeq.mk

inductive ModeTag where
  | modeA
  | modeB
  | modeC
  | fallback
  deriving DecidableEq, Repr, Inhabited

instance : Bikeshed2Lean.ValueIdentity ModeTag where

structure Driver (α β : Type) where
  runAll : StreamBuf α → StreamBuf β → FaultPolicy → Status β × StreamBuf α × StreamBuf β

def Driver.mkReaderFrom (_ : ModeTag) (cfg : (UInt8 → Char) × (Nat → Nat)) : Driver UInt8 Char where
  runAll inp out _ :=
    let _ := cfg.2 inp.length
    (.done, [], out ++ inp.map cfg.1)

def Driver.mkWriterFrom (_ : ModeTag) (stepFn : Char → UInt8) : Driver Char UInt8 where
  runAll inp out _ := (.done, [], out ++ inp.map stepFn)

def Driver.exec {α β : Type} (drv : Driver α β) (inp : StreamBuf α) (out : StreamBuf β) (pol : FaultPolicy) :
    Status β × StreamBuf α × StreamBuf β :=
  drv.runAll inp out pol

def pump {α β : Type} (drv : Driver α β) (inp : StreamBuf α) (out : StreamBuf β) (pol : FaultPolicy)
    (stepAll : Driver α β → StreamBuf α → StreamBuf β → FaultPolicy → Status β × StreamBuf α × StreamBuf β) :
    Status β × StreamBuf α × StreamBuf β :=
  stepAll drv inp out pol

end SynthQueue

end
