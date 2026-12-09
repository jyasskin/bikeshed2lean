module

/-!
# Value-Identity Typeclass

Spec-agnostic `ValueIdentity` typeclass restricting specification identity
comparisons (`is` / `identical to`) to value types while rejecting identity
checks on container and record types (`List`, tuples, plain structures).
Contains zero specification-specific names or definitions.
-/

@[expose] public section

namespace Bikeshed2Lean

/-- Marks value types (such as booleans, numbers, bytes, code points, strings,
    and enums) whose values are compared by value identity (`is` / `identical to`).
    Mutable container and record types (`List`, tuples, plain structures)
    intentionally omit an instance: in web specifications, `is` on a container
    or struct tests object reference identity rather than structural equality,
    so omitting `ValueIdentity` ensures accidental container `is` checks fail
    typechecking instead of silently comparing contents. -/
class ValueIdentity (Value : Type) extends BEq Value

/-- Value-identity comparison compiled from specification prose `is` / `identical to`.
    Only types implementing `ValueIdentity` can be compared with `isIdentical`;
    for those value types it compares values directly with `==`. -/
@[simp] abbrev isIdentical {Value : Type} [ValueIdentity Value] (left right : Value) : Bool :=
  left == right

instance : ValueIdentity Bool where
instance : ValueIdentity Nat where
instance : ValueIdentity Int where
instance : ValueIdentity UInt8 where
instance : ValueIdentity UInt16 where
instance : ValueIdentity UInt32 where
instance : ValueIdentity UInt64 where
instance {width : Nat} : ValueIdentity (BitVec width) where
instance : ValueIdentity Char where
instance : ValueIdentity String where
instance {Value : Type} [ValueIdentity Value] : ValueIdentity (Option Value) where

end Bikeshed2Lean

end
