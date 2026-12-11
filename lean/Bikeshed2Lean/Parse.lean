module

/-!
# Polymorphic Pointer-Based Parser Monad (`ParseM`)

Provides a spec-agnostic pointer-based parser interface (`ParseState`, `ParseOutcome`,
`MonadParse`, `ParseM`) parameterized over an arbitrary error type `Err`.
-/

@[expose] public section

namespace Bikeshed2Lean

/-- Result of running a parser that can record non-fatal errors and optionally fail. -/
structure ParseOutcome (Err Result : Type) where
  /-- Parsed value on success, or `none` if the parser returned failure. -/
  value : Option Result
  /-- All non-fatal errors recorded during parsing, in order. -/
  errors : List Err
  deriving DecidableEq, Repr

/-- Pointer-based parser state (`input`, signed `pointer`, accumulated `errors`). -/
structure ParseState (Err : Type) where
  /-- Input sequence of characters being scanned. -/
  input : List Char
  /-- Signed zero-based cursor index into `input` (`-1` means before the first character). -/
  pointer : Int := 0
  /-- Non-fatal errors recorded so far, in order. -/
  errors : List Err := []
  deriving Repr

/-- Common pointer-parser interface shared by `ParseM` and `StepM`. -/
class MonadParse (Err : outParam Type) (m : Type → Type) where
  /-- Append a non-fatal error to the accumulated error list without aborting. -/
  recordError : Err → m Unit
  /-- Abort the current parser computation with failure. -/
  fail : {Result : Type} → m Result
  /-- Read the current `ParseState` (`input`, `pointer`, and `errors`). -/
  getParseState : m (ParseState Err)
  /-- Apply an update function to the current `ParseState`. -/
  modifyParseState : (ParseState Err → ParseState Err) → m Unit

/-- Pointer-based parser monad supporting non-fatal error recording and early failure. -/
abbrev ParseM (Err : Type) := ExceptT Unit (StateM (ParseState Err))

/-- `MonadParse` instance for `ParseM`, storing pointer and errors in `ParseState`. -/
instance {Err : Type} : MonadParse Err (ParseM Err) where
  recordError err := modify fun parseState => { parseState with errors := parseState.errors ++ [err] }
  fail := throw ()
  getParseState := get
  modifyParseState update := modify update

/-- Lift `MonadParse` through `StateT` (used by `let mut` inside `ParseM` `do`-blocks). -/
instance (priority := low) {Err σ : Type} {m : Type → Type} [Monad m] [MonadParse Err m] :
    MonadParse Err (StateT σ m) where
  recordError err := liftM (m := m) (MonadParse.recordError err)
  fail := liftM (m := m) MonadParse.fail
  getParseState := liftM (m := m) MonadParse.getParseState
  modifyParseState update := liftM (m := m) (MonadParse.modifyParseState update)

/-- Lift `MonadParse` through `ExceptT` (used by `return` / `break` inside `for` loops in `ParseM` `do`-blocks). -/
instance (priority := low) {Err ε : Type} {m : Type → Type} [Monad m] [MonadParse Err m] :
    MonadParse Err (ExceptT ε m) where
  recordError err := liftM (m := m) (MonadParse.recordError err)
  fail := liftM (m := m) MonadParse.fail
  getParseState := liftM (m := m) MonadParse.getParseState
  modifyParseState update := liftM (m := m) (MonadParse.modifyParseState update)

/-- Lift `MonadParse` through `OptionT` (used by `do`-notation control-flow transformers). -/
instance (priority := low) {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m] :
    MonadParse Err (OptionT m) where
  recordError err := liftM (m := m) (MonadParse.recordError err)
  fail := liftM (m := m) MonadParse.fail
  getParseState := liftM (m := m) MonadParse.getParseState
  modifyParseState update := liftM (m := m) (MonadParse.modifyParseState update)

/-- Execute a `ParseM` parser action on `input` starting at pointer `0`,
    returning both the optional result and all recorded errors. -/
def runParseM {Err Result : Type} (action : ParseM Err Result) (input : List Char) :
    ParseOutcome Err Result :=
  let (outcome, finalState) := (action.run).run { input := input, pointer := 0, errors := [] }
  match outcome with
  | .ok value => { value := some value, errors := finalState.errors }
  | .error () => { value := none, errors := finalState.errors }

/-! ## Polymorphic Pointer Operations -/

/-- Return the character at the current pointer, or `none` if the pointer is before
    the start (`< 0`) or at/past the end of input (EOF). -/
def currentChar {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m] : m (Option Char) := do
  let parseState ← MonadParse.getParseState
  if parseState.pointer < 0 then
    pure none
  else
    pure parseState.input[parseState.pointer.toNat]?

/-- Return all characters strictly after the current pointer (the remaining input). -/
def remaining {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m] : m (List Char) := do
  let parseState ← MonadParse.getParseState
  if parseState.pointer < 0 then
    pure parseState.input
  else
    pure (parseState.input.drop (parseState.pointer.toNat + 1))

/-- Return all characters starting at the current pointer (inclusive). -/
def fromPointer {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m] : m (List Char) := do
  let parseState ← MonadParse.getParseState
  if parseState.pointer < 0 then
    pure parseState.input
  else
    pure (parseState.input.drop parseState.pointer.toNat)

/-- Advance the input pointer forward by `count` positions (default `1`). -/
def increasePointer {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m]
    (count : Nat := 1) : m Unit :=
  MonadParse.modifyParseState fun parseState =>
    { parseState with pointer := parseState.pointer + (count : Int) }

/-- Move the input pointer backward by `count` positions (default `1`). -/
def decreasePointer {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m]
    (count : Nat := 1) : m Unit :=
  MonadParse.modifyParseState fun parseState =>
    { parseState with pointer := parseState.pointer - (count : Int) }

/-- Reset the input pointer to `-1` so the next loop step restarts at index `0`. -/
def startOver {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m] : m Unit :=
  MonadParse.modifyParseState fun parseState => { parseState with pointer := -1 }

/-- Append a list of non-fatal errors to the parser's accumulated error list. -/
def recordErrors {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m]
    (errors : List Err) : m Unit :=
  MonadParse.modifyParseState fun parseState =>
    { parseState with errors := parseState.errors ++ errors }

/-- Record a non-fatal error if `condition` is `true`; otherwise do nothing. -/
def warnIf {Err : Type} {m : Type → Type} [Monad m] [MonadParse Err m]
    (condition : Bool) (err : Err) : m Unit :=
  if condition then MonadParse.recordError err else pure ()

end Bikeshed2Lean

end
