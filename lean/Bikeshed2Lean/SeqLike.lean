module

/-!
# Polymorphic Sequence-Like Typeclass

Spec-agnostic `SeqLike` abstraction allowing compiled specification operations
to operate uniformly over Lean `List α` and nominal sequence wrapper structures
without exposing `List α` via `Coe` or `abbrev`.
Intentionally does NOT extend `ValueIdentity`.
Contains zero specification-specific names or definitions.
-/

@[expose] public section

namespace Bikeshed2Lean

/-- Abstraction for sequence types backed by ordered elements of type `α`
    (determined functionally from `S` via `outParam`). -/
class SeqLike (S : Type) (α : outParam Type) where
  /-- View the sequence as a Lean `List α`. -/
  toList : S → List α
  /-- Construct a sequence from a Lean `List α`. -/
  ofList : List α → S
  /-- Empty sequence. -/
  empty : S := ofList []
  /-- Append a single element to the end of a sequence. -/
  push : S → α → S := fun s x => ofList (toList s ++ [x])
  /-- Prepend a single element to the start of a sequence. -/
  prepend : α → S → S := fun x s => ofList (x :: toList s)
  /-- Concatenate two sequences. -/
  append : S → S → S := fun a b => ofList (toList a ++ toList b)
  /-- Map a function across all elements of a sequence. -/
  map : (α → α) → S → S := fun f s => ofList ((toList s).map f)

instance {α : Type} : SeqLike (List α) α where
  toList := id
  ofList := id
  empty := []
  push := fun xs x => xs ++ [x]
  prepend := List.cons
  append := List.append
  map := List.map

@[simp] theorem SeqLike.toList_list {α : Type} (xs : List α) :
    SeqLike.toList xs = xs := rfl

@[simp] theorem SeqLike.ofList_list {α : Type} (xs : List α) :
    SeqLike.ofList xs = xs := rfl

@[simp] theorem SeqLike.empty_list {α : Type} :
    (SeqLike.empty : List α) = [] := rfl

@[simp] theorem SeqLike.push_list {α : Type} (xs : List α) (x : α) :
    SeqLike.push xs x = xs ++ [x] := rfl

@[simp] theorem SeqLike.prepend_list {α : Type} (x : α) (xs : List α) :
    SeqLike.prepend x xs = x :: xs := rfl

@[simp] theorem SeqLike.append_list {α : Type} (xs ys : List α) :
    SeqLike.append xs ys = xs ++ ys := rfl

@[simp] theorem SeqLike.map_list {α : Type} (f : α → α) (xs : List α) :
    SeqLike.map f xs = xs.map f := rfl

end Bikeshed2Lean

end
