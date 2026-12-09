module

/-!
# Polymorphic Sequence-Like Typeclass

Spec-agnostic `SeqLike` abstraction allowing compiled specification operations
to operate uniformly over Lean `List Elem` and nominal sequence wrapper structures
without exposing `List Elem` via `Coe` or `abbrev`.
Intentionally does NOT extend `ValueIdentity`.
Contains zero specification-specific names or definitions.
-/

@[expose] public section

namespace Bikeshed2Lean

/-- Abstraction for ordered sequence types whose elements have type `Elem`
    (determined functionally from `Seq` via `outParam`). -/
class SeqLike (Seq : Type) (Elem : outParam Type) where
  /-- View the sequence as a Lean `List Elem`. -/
  toList : Seq → List Elem
  /-- Construct a sequence from a Lean `List Elem`. -/
  ofList : List Elem → Seq
  /-- Empty sequence. -/
  empty : Seq := ofList []
  /-- Append a single element to the end of a sequence. -/
  push : Seq → Elem → Seq := fun seq elem => ofList (toList seq ++ [elem])
  /-- Prepend a single element to the start of a sequence. -/
  prepend : Elem → Seq → Seq := fun elem seq => ofList (elem :: toList seq)
  /-- Concatenate two sequences. -/
  append : Seq → Seq → Seq := fun left right => ofList (toList left ++ toList right)
  /-- Apply a function to every element of a sequence. -/
  map : (Elem → Elem) → Seq → Seq := fun transform seq => ofList ((toList seq).map transform)

/-- Standard `SeqLike` instance treating Lean `List Elem` as a sequence directly. -/
instance {Elem : Type} : SeqLike (List Elem) Elem where
  toList := id
  ofList := id
  empty := []
  push := fun items elem => items ++ [elem]
  prepend := List.cons
  append := List.append
  map := List.map

/-- Converting a `List` via `SeqLike.toList` returns the list unchanged. -/
@[simp] theorem SeqLike.toList_list {Elem : Type} (items : List Elem) :
    SeqLike.toList items = items := rfl

/-- Converting a `List` via `SeqLike.ofList` returns the list unchanged. -/
@[simp] theorem SeqLike.ofList_list {Elem : Type} (items : List Elem) :
    SeqLike.ofList items = items := rfl

/-- The empty `SeqLike` value for `List` is `[]`. -/
@[simp] theorem SeqLike.empty_list {Elem : Type} :
    (SeqLike.empty : List Elem) = [] := rfl

/-- Pushing an element onto a `List` appends `[elem]` to the end. -/
@[simp] theorem SeqLike.push_list {Elem : Type} (items : List Elem) (elem : Elem) :
    SeqLike.push items elem = items ++ [elem] := rfl

/-- Prepending an element onto a `List` adds `elem` at the front. -/
@[simp] theorem SeqLike.prepend_list {Elem : Type} (elem : Elem) (items : List Elem) :
    SeqLike.prepend elem items = elem :: items := rfl

/-- Appending two `List`s via `SeqLike.append` concatenates them with `++`. -/
@[simp] theorem SeqLike.append_list {Elem : Type} (left right : List Elem) :
    SeqLike.append left right = left ++ right := rfl

/-- Mapping a function over a `List` via `SeqLike.map` reduces to `List.map`. -/
@[simp] theorem SeqLike.map_list {Elem : Type} (transform : Elem → Elem) (items : List Elem) :
    SeqLike.map transform items = items.map transform := rfl

end Bikeshed2Lean

end
