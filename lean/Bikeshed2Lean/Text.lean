module

public import Bikeshed2Lean.Identity

/-!
# Polymorphic Character and String Sequence Typeclasses

Spec-agnostic abstractions (`CharLike` and `StringLike`) enabling compiled
specification operations to work uniformly over Lean's native `Char`/`String`
and over custom character/string representations (such as 16-bit code-unit
sequences capable of representing unpaired code values).
Contains zero specification-specific names or definitions.
-/

@[expose] public section

namespace Bikeshed2Lean

/-- Abstraction for character-like element types with numeric code values. -/
class CharLike (C : Type) extends ValueIdentity C, Inhabited C where
  /-- Numeric code value of the character-like element. -/
  toNat : C → Nat
  /-- Construct an element from its numeric code value (total; out-of-range
      inputs map to a safe default rather than wrapping modularly). -/
  ofNat : Nat → C
  /-- Embed a Lean `Char` into `C`. -/
  ofChar : Char → C := fun c => ofNat c.toNat

/-- Abstraction for string-like sequences whose logical elements have type `C`
    (determined functionally from `S` via `outParam`). -/
class StringLike (S : Type) (C : outParam Type) extends ValueIdentity S, Inhabited S where
  /-- Decode a sequence into its list of logical elements. -/
  toChars : S → List C
  /-- Encode a list of logical elements back into a sequence. -/
  ofChars : List C → S
  /-- Empty sequence. -/
  empty : S := ofChars []
  /-- Append a single logical element to the end of a sequence. -/
  push : S → C → S := fun s c => ofChars (toChars s ++ [c])
  /-- Prepend a single logical element to the start of a sequence. -/
  prepend : C → S → S := fun c s => ofChars (c :: toChars s)
  /-- Join a list of sequences separated by `sep`. -/
  intercalate : S → List S → S :=
    fun sep xs => ofChars (List.intercalate (toChars sep) (xs.map toChars))

instance : CharLike Char where
  toNat := Char.toNat
  ofNat := Char.ofNat
  ofChar := id

instance : StringLike String Char where
  toChars := String.toList
  ofChars := String.ofList
  empty := ""
  push := String.push
  prepend := fun c s => String.singleton c ++ s
  intercalate := String.intercalate

@[simp] theorem CharLike.toNat_char (c : Char) :
    CharLike.toNat c = c.toNat := rfl

@[simp] theorem CharLike.ofNat_char (n : Nat) :
    CharLike.ofNat n = Char.ofNat n := rfl

@[simp] theorem CharLike.ofChar_char (c : Char) :
    CharLike.ofChar c = c := rfl

@[simp] theorem StringLike.toChars_string (s : String) :
    StringLike.toChars s = s.toList := rfl

@[simp] theorem StringLike.ofChars_string (cs : List Char) :
    StringLike.ofChars cs = String.ofList cs := rfl

@[simp] theorem StringLike.empty_string :
    (StringLike.empty : String) = "" := rfl

@[simp] theorem StringLike.push_string (s : String) (c : Char) :
    StringLike.push s c = s.push c := rfl

@[simp] theorem StringLike.prepend_string (c : Char) (s : String) :
    StringLike.prepend c s = String.singleton c ++ s := rfl

@[simp] theorem StringLike.intercalate_string (sep : String) (xs : List String) :
    StringLike.intercalate sep xs = String.intercalate sep xs := rfl

/-- Decode any `StringLike` sequence whose elements have `CharLike` numeric code values
    into a Lean `String`. -/
def StringLike.toString {S C : Type} [StringLike S C] [CharLike C] (s : S) : String :=
  String.ofList ((StringLike.toChars s).map (fun c => Char.ofNat (CharLike.toNat c)))

@[simp] theorem StringLike.toString_string (s : String) :
    StringLike.toString s = s := by
  simp [StringLike.toString]

/-- Converting any 8-bit unsigned integer to `Char` preserves its numeric value. -/
@[simp] theorem char_ofNat_uint8_toNat (b : UInt8) :
    (Char.ofNat b.toNat).toNat = b.toNat := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hvalid : Nat.isValidChar b.toNat := Or.inl (by omega)
  simp [Char.ofNat, hvalid, Char.ofNatAux, Char.toNat]

/-- Order comparison on `UInt8` reduces directly to `Nat` comparison on `.toNat`. -/
theorem uint8_le_iff_toNat (a b : UInt8) :
    (a ≤ b) ↔ a.toNat ≤ b.toNat :=
  UInt8.le_iff_toNat_le

end Bikeshed2Lean

end
