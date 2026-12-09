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
class CharLike (Elem : Type) extends ValueIdentity Elem, Inhabited Elem where
  /-- Numeric code value of the character-like element. -/
  toNat : Elem → Nat
  /-- Construct an element from its numeric code value (total; out-of-range
      inputs map to a safe default rather than wrapping modularly). -/
  ofNat : Nat → Elem
  /-- Embed a Lean `Char` into `Elem`. -/
  ofChar : Char → Elem := fun char => ofNat char.toNat

/-- Abstraction for string-like sequences whose logical elements have type `Elem`
    (determined functionally from `Seq` via `outParam`). -/
class StringLike (Seq : Type) (Elem : outParam Type) extends ValueIdentity Seq, Inhabited Seq where
  /-- Decode a sequence into its list of logical elements. -/
  toChars : Seq → List Elem
  /-- Encode a list of logical elements back into a sequence. -/
  ofChars : List Elem → Seq
  /-- Empty sequence. -/
  empty : Seq := ofChars []
  /-- Append a single logical element to the end of a sequence. -/
  push : Seq → Elem → Seq := fun seq char => ofChars (toChars seq ++ [char])
  /-- Prepend a single logical element to the start of a sequence. -/
  prepend : Elem → Seq → Seq := fun char seq => ofChars (char :: toChars seq)
  /-- Join a list of sequences using the first argument as separator between adjacent items. -/
  intercalate : Seq → List Seq → Seq :=
    fun separator parts => ofChars (List.intercalate (toChars separator) (parts.map toChars))

/-- Standard `CharLike` instance for Lean's native `Char`. -/
instance : CharLike Char where
  toNat := Char.toNat
  ofNat := Char.ofNat
  ofChar := id

/-- Standard `StringLike` instance for Lean's native `String`. -/
instance : StringLike String Char where
  toChars := String.toList
  ofChars := String.ofList
  empty := ""
  push := String.push
  prepend := fun char str => String.singleton char ++ str
  intercalate := String.intercalate

/-- `CharLike.toNat` on a native `Char` reduces to `Char.toNat`. -/
@[simp] theorem CharLike.toNat_char (char : Char) :
    CharLike.toNat char = char.toNat := rfl

/-- `CharLike.ofNat` targeting `Char` reduces to `Char.ofNat`. -/
@[simp] theorem CharLike.ofNat_char (code : Nat) :
    CharLike.ofNat code = Char.ofNat code := rfl

/-- `CharLike.ofChar` targeting `Char` is the identity. -/
@[simp] theorem CharLike.ofChar_char (char : Char) :
    CharLike.ofChar char = char := rfl

/-- `StringLike.toChars` on a native `String` reduces to `String.toList`. -/
@[simp] theorem StringLike.toChars_string (str : String) :
    StringLike.toChars str = str.toList := rfl

/-- `StringLike.ofChars` targeting `String` reduces to `String.ofList`. -/
@[simp] theorem StringLike.ofChars_string (chars : List Char) :
    StringLike.ofChars chars = String.ofList chars := rfl

/-- The empty `StringLike` value for `String` is `""`. -/
@[simp] theorem StringLike.empty_string :
    (StringLike.empty : String) = "" := rfl

/-- `StringLike.push` on a native `String` reduces to `String.push`. -/
@[simp] theorem StringLike.push_string (str : String) (char : Char) :
    StringLike.push str char = str.push char := rfl

/-- `StringLike.prepend` on a native `String` prepends a single-character string. -/
@[simp] theorem StringLike.prepend_string (char : Char) (str : String) :
    StringLike.prepend char str = String.singleton char ++ str := rfl

/-- `StringLike.intercalate` on native `String`s reduces to `String.intercalate`. -/
@[simp] theorem StringLike.intercalate_string (separator : String) (parts : List String) :
    StringLike.intercalate separator parts = String.intercalate separator parts := rfl

/-- Decode any `StringLike` sequence whose elements have `CharLike` numeric code values
    into a Lean `String`. -/
def StringLike.toString {Seq Elem : Type} [StringLike Seq Elem] [CharLike Elem] (seq : Seq) : String :=
  String.ofList ((StringLike.toChars seq).map (fun elem => Char.ofNat (CharLike.toNat elem)))

/-- Converting a native `String` via `StringLike.toString` returns it unchanged. -/
@[simp] theorem StringLike.toString_string (str : String) :
    StringLike.toString str = str := by
  simp [StringLike.toString]

/-- Converting any 8-bit unsigned integer to `Char` preserves its numeric value. -/
@[simp] theorem char_ofNat_uint8_toNat (byte : UInt8) :
    (Char.ofNat byte.toNat).toNat = byte.toNat := by
  have byteBound : byte.toNat < 256 := byte.toNat_lt
  have validChar : Nat.isValidChar byte.toNat := Or.inl (by omega)
  simp [Char.ofNat, validChar, Char.ofNatAux, Char.toNat]

/-- Order comparison on `UInt8` reduces directly to `Nat` comparison on `.toNat`. -/
theorem uint8_le_iff_toNat (left right : UInt8) :
    (left ≤ right) ↔ left.toNat ≤ right.toNat :=
  UInt8.le_iff_toNat_le

end Bikeshed2Lean

end
