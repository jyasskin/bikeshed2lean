module

public import Bikeshed2Lean

@[expose] public section

namespace SynthState

abbrev Pipe (α : Type) : Type := List α

def Pipe.prepend {α : Type} (p : Pipe α) (x : α) : Pipe α :=
  x :: p

inductive StepOut (α : Type) where
  | done
  | items (vals : List α)
  | err (cp : Option Char := none)
  | cont
  deriving DecidableEq, Repr, Inhabited

instance {α : Type} : Coe α (StepOut α) := ⟨fun x => .items [x]⟩
instance {α : Type} : Coe (List α) (StepOut α) := ⟨StepOut.items⟩

inductive CodecTag where
  | alpha
  | beta
  deriving DecidableEq, Repr, Inhabited

end SynthState

end
