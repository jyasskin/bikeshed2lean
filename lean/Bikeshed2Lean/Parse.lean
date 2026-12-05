module

/-!
# Polymorphic Pointer-Based Parser Monad (`ParseM`)

Provides a spec-agnostic pointer-based parser interface (`ParseState`, `ParseOutcome`,
`MonadParse`, `ParseM`) parameterized over an arbitrary error type `Err`.
-/

@[expose] public section

namespace Bikeshed2Lean

/-- Result of running a parser that can record non-fatal errors and optionally fail. -/
structure ParseOutcome (Err α : Type) where
  value : Option α
  errors : List Err
  deriving DecidableEq, Repr

/-- Pointer-based parser state (`input`, signed `pointer`, accumulated `errors`). -/
structure ParseState (Err : Type) where
  input : List Char
  pointer : Int := 0
  errors : List Err := []
  deriving Repr

/-- Common pointer-parser interface shared by `ParseM` and `StepM`. -/
class MonadParse (Err : outParam Type) (m : Type → Type) where
  recordError : Err → m Unit
  fail : {α : Type} → m α
  getParseState : m (ParseState Err)
  modifyParseState : (ParseState Err → ParseState Err) → m Unit

abbrev ParseM (Err : Type) := ExceptT Unit (StateM (ParseState Err))

instance {Err : Type} : MonadParse Err (ParseM Err) where
  recordError e := modify fun s => { s with errors := s.errors ++ [e] }
  fail := throw ()
  getParseState := get
  modifyParseState f := modify f

def runParseM {Err α : Type} (m : ParseM Err α) (input : List Char) : ParseOutcome Err α :=
  let (res, st) := (m.run).run { input := input, pointer := 0, errors := [] }
  match res with
  | .ok v => { value := some v, errors := st.errors }
  | .error () => { value := none, errors := st.errors }

/-! ## Polymorphic Pointer Operations -/

def currentChar {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m] : m (Option Char) := do
  let s ← MonadParse.getParseState
  if s.pointer < 0 then
    pure none
  else
    pure s.input[s.pointer.toNat]?

def remaining {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m] : m (List Char) := do
  let s ← MonadParse.getParseState
  if s.pointer < 0 then
    pure s.input
  else
    pure (s.input.drop (s.pointer.toNat + 1))

def fromPointer {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m] : m (List Char) := do
  let s ← MonadParse.getParseState
  if s.pointer < 0 then
    pure s.input
  else
    pure (s.input.drop s.pointer.toNat)

def increasePointer {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m] (n : Nat := 1) :
    m Unit :=
  MonadParse.modifyParseState fun s => { s with pointer := s.pointer + (n : Int) }

def decreasePointer {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m] (n : Nat := 1) :
    m Unit :=
  MonadParse.modifyParseState fun s => { s with pointer := s.pointer - (n : Int) }

def startOver {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m] : m Unit :=
  MonadParse.modifyParseState fun s => { s with pointer := -1 }

def recordErrors {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m] (es : List Err) :
    m Unit :=
  MonadParse.modifyParseState fun s => { s with errors := s.errors ++ es }

def warnIf {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m] (c : Bool) (e : Err) :
    m Unit :=
  if c then MonadParse.recordError e else pure ()

end Bikeshed2Lean

end
