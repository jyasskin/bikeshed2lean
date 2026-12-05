module

public import Bikeshed2Lean

@[expose] public section

namespace SynthBits

abbrev Pipe (α : Type) : Type := List α

inductive FrameOut (α : Type) where
  | done
  | items (vals : List α)
  | fault (cp : Option Char := none)
  | cont
  deriving DecidableEq, Repr, Inhabited

instance {α : Type} : Coe α (FrameOut α) := ⟨fun x => .items [x]⟩
instance {α : Type} : Coe (List α) (FrameOut α) := ⟨FrameOut.items⟩

inductive FaultMode where
  | substitute
  | abort
  | numeric
  deriving DecidableEq, Repr, Inhabited

class PipePush (β γ : Type) where
  pushVal : Pipe β → γ → Pipe β

instance {β : Type} : PipePush β β where
  pushVal q x := q ++ [x]

instance {β : Type} : PipePush β (List β) where
  pushVal q xs := q ++ xs

instance {β : Type} : PipePush β (Option β) where
  pushVal q
    | none => q
    | some x => q ++ [x]

instance : PipePush UInt8 Char where
  pushVal q _ := q

instance : PipePush Char (List UInt8) where
  pushVal q _ := q

structure FrameRunner (α β σ : Type) where
  state : σ
  step : σ → Pipe α → Option α → FrameOut β × Pipe α × σ

def FrameRunner.run {α β σ : Type} (r : FrameRunner α β σ) (input : Pipe α) (item : Option α) :
    FrameOut β × Pipe α × FrameRunner α β σ :=
  let (res, nextIn, nextSt) := r.step r.state input item
  (res, nextIn, { r with state := nextSt })

end SynthBits

end
