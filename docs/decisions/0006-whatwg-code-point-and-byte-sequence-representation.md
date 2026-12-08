# 6. Lean representations of WHATWG code points, strings, and byte sequences

Date: 2026-12-03
Updated: 2026-12-06

## Context

WHATWG Infra distinguishes four text concepts:
- `#code-unit` (16-bit unsigned integers representing UTF-16 code units),
- `#code-point` (Unicode code points `U+0000`–`U+10FFFF`, including leading and trailing surrogates `U+D800`–`U+DFFF`),
- `#string` / `#javascript-string` (sequences of 16-bit code units that may contain unpaired surrogates and can be interpreted as code-point sequences per ECMA-262), and
- `#scalar-value` / `#scalar-value-string` (code points and strings containing no surrogates).

Infra also defines `#byte-sequence` (ordered sequences of 8-bit bytes).
Downstream specifications such as WHATWG URL operate primarily on scalar values (`Char`) and scalar value strings (`String`) and rely on a large Lean 4 proof suite over `Char`, `String`, and `List UInt8`, whereas Infra itself specifies surrogate-sensitive operations such as `#code-unit-substring` (which can split a surrogate pair into a single lone surrogate) and `#javascript-string-convert` (which replaces unpaired surrogates with `U+FFFD`).

## Considered Options

- **Bind `#code-point` to Lean `Char` and `#string` to Lean `String` (previously used)**:
  We initially chose this representation to align directly with Lean 4's `Char` / `String` ecosystem and avoid conversions in `URL`.
  We changed course after review because Lean `Char` excludes `U+D800`–`U+DFFF` by construction: lone surrogates could not exist in `#code-point` or `#string`, making `#is-surrogate` vacuously `false`, `#javascript-string-convert` an identity, and `#code-unit-substring` unable to produce a lone-surrogate string when splitting an astral character.
- **Bind `#code-point` to `UInt32` and `#byte-sequence` to `ByteArray` without polymorphism**:
  Allows representing surrogates and matches byte buffers in Lean's runtime, but `UInt32` allows invalid values `≥ 0x110000` and modular arithmetic wrap-around, and monomorphic `JSString` / `UInt32` signatures force conversion glue across every `URL` definition and proof over `String` and `List UInt8`.
- **Distinct nominal `Infra.CodePoint` (`Fin 0x110000`), `Infra.JSString := List CodeUnit`, Lean `Char`/`String` for scalar values, `List UInt8` for `#byte-sequence`, and polymorphic `Bikeshed2Lean.CharLike`/`StringLike` ops**:
  Models every Infra concept faithfully while keeping downstream `String` / `Char` specifications ergonomic and conversion-free.
  `Infra.CodePoint` wraps `Fin 0x110000` with no modular arithmetic instances so `c.val.val < 0x110000` holds statically (keeping `isScalarValue c := !(isSurrogate c)` exact).
  `Infra.JSString := List CodeUnit` (`List UInt16`, never shadowing `_root_.String`) represents UTF-16 code-unit sequences directly, including unpaired surrogates.
  Code-unit operations stay concrete on `Infra.JSString`, while code-point predicates and code-point-preserving string operations are polymorphic over spec-agnostic `Bikeshed2Lean.CharLike` and `Bikeshed2Lean.StringLike` typeclasses implemented for both `(String, Char)` and `(Infra.JSString, Infra.CodePoint)`.
  `#scalar-value` and `#scalar-value-string` declare `lean-value-type="Char"` and `lean-value-type="String"` so downstream specs infer Lean `Char` and `String` in type position while keeping compiled `isScalarValue` and `isScalarValueString` predicates.

## Decision

We adopt the distinct nominal representation with polymorphic text typeclasses:

1. `Infra.CodeUnit := UInt16` (`#code-unit`) and nominal `structure Infra.ByteSequence where toList : List UInt8` (`#byte-sequence`, implementing `ValueIdentity` and `SeqLike`, plus `ByteArray` interop helpers in `Infra/Prelude.lean`).
2. `structure Infra.CodePoint where val : Fin 0x110000` (`#code-point`) with `toNat`, `ofNat?`, clamped/defaulted `ofNat` (no modular wrap-around), `ofChar`, `toChar?`, `toChar`, `Coe Char CodePoint`, `DecidableEq`, `Ord`, `LT`/`LE`, `Inhabited`, `U+XXXX` `Repr`, `ValueIdentity`, and `CharLike CodePoint`.
3. Nominal `structure Infra.JSString where toList : List CodeUnit` (`#string` / `#javascript-string`, never shadowing `_root_.String`) with `toCodePoints`, `ofCodePoints`, `ofString`, `Coe String JSString`, `ValueIdentity`, `SeqLike JSString CodeUnit`, and `StringLike JSString CodePoint`.
4. `#scalar-value` binds `lean-value-type="Char"` (while compiling polymorphic `Infra.isScalarValue`) and `#scalar-value-string` binds `lean-value-type="String"` (while compiling concrete `Infra.isScalarValueString : JSString → Bool`); `#javascript-string-convert` compiles `Infra.convertToScalarValueString : JSString → String`.
5. Code-unit operations (`stringLength`, `stringCodeUnitAt`, `stringIs`, `isCodeUnitPrefix`, `stringStartsWith`, `isCodeUnitSuffix`, `stringEndsWith`, `isCodeUnitLessThan`, `codeUnitSubstring{,ByPositions,ToEnd}`, `isScalarValueString`, `convertToScalarValueString`) remain concrete on `Infra.JSString`; code-point predicates and code-point-preserving string operations are polymorphic over `Bikeshed2Lean.CharLike` / `Bikeshed2Lean.StringLike`; `Infra.ASCIIString` and `Infra.IsomorphicString` are generated as proof-carrying refinement structures over `String` (see [ADR 0008](0008-proof-carrying-refinement-types.md) for the refinement codecs `isomorphicDecode`, `isomorphicEncode`, `asciiEncode`, and proof-carrying `asciiDecode`).

Neither `Infra.ByteSequence` nor `Infra.JSString` provides a `Coe` from `List`, so `List` values cannot coerce silently into a `ValueIdentity` wrapper (see [ADR 0012](0012-value-identity-equality-and-future-store-monad.md)).

## Consequences

- `Infra.codeUnitSubstring 0 1 (JSString.ofString "👽")` produces `[0xD83D]` (an exact lone surrogate) and `Infra.convertToScalarValueString [0xD83D, 0xDCA9, 0xD800]` produces `"💩\uFFFD"`, matching WHATWG Infra's examples literally.
- `JSString.ofCodePoints (JSString.toCodePoints s) = s` holds for all `s : JSString`, whereas `JSString.toCodePoints (JSString.ofCodePoints cs) = cs` holds iff `cs` contains no adjacent `(leadingSurrogate, trailingSurrogate)` pair (which UTF-16 encoding pairs into an astral scalar value per ECMA-262).
- `Bikeshed2Lean/Text.lean` provides `@[simp]` lemmas reducing `(String, Char)` `CharLike`/`StringLike` projections directly to `Char.toNat`, `Char.ofNat`, `String.toList`, `String.ofList`, `""`, `String.push`, and `String.intercalate`, so downstream `URL` definitions and proofs work directly on `Char` and `String` with minimal overhead.
