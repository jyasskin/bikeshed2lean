module

/-!
# Value-Identity Typeclass

Spec-agnostic `ValueIdentity` typeclass restricting prose identity comparisons
(`is` / `identical to`) to value types while statically rejecting identity checks
on reference-like containers (`List`, `Prod`, arbitrary `structure`s).
Contains zero specification-specific names or definitions.
-/

@[expose] public section

namespace Bikeshed2Lean

/-- Marks types whose values are compared by value identity (`is` / `identical to`).
    Container and mutable-reference types (`List`, `Prod`, plain structures) intentionally
    omit an instance so prose `is` fails typechecking rather than silently performing
    structural equality. -/
class ValueIdentity (α : Type) extends BEq α

/-- Value-identity comparison compiled from prose `is` / `identical to`.
    Declared `abbrev` (`@[reducible]`) so rewriting inside a `dite` condition stays
    well-typed under Lean's `implicit` transparency level while still enforcing
    `[ValueIdentity α]` at every call site. -/
@[simp] abbrev isIdentical {α : Type} [ValueIdentity α] (a b : α) : Bool :=
  a == b

instance : ValueIdentity Bool where
instance : ValueIdentity Nat where
instance : ValueIdentity Int where
instance : ValueIdentity UInt8 where
instance : ValueIdentity UInt16 where
instance : ValueIdentity UInt32 where
instance : ValueIdentity UInt64 where
instance {n : Nat} : ValueIdentity (BitVec n) where
instance : ValueIdentity Char where
instance : ValueIdentity String where
instance {α : Type} [ValueIdentity α] : ValueIdentity (Option α) where

end Bikeshed2Lean

end
