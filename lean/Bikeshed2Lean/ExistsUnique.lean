module

/-!
# Unique Existence (`ExistsUnique`, `∃!`)

Ported from Mathlib4 (`Mathlib/Basic/ExistsUnique.lean`, formerly
`Mathlib/Logic/ExistsUnique.lean`, Apache 2.0):
https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Basic/ExistsUnique.lean

Adapted with `module`, `@[expose] public section`, and `universe u; variable {α : Sort u}`
for Lean `v4.36.0` with zero Mathlib dependency.
-/

@[expose] public section

universe u
variable {α : Sort u}

/-- Unique existence (`∃! x, p x`): there exists `x : α` satisfying `p`, and
    every `y : α` satisfying `p` equals `x`. -/
def ExistsUnique (p : α → Prop) : Prop :=
  ∃ x, p x ∧ ∀ y, p y → y = x

end

public section

open Lean TSyntax.Compat in
/-- Return `true` iff `explicitBinders` contains a single binder variable. -/
meta def isExplicitBinderSingular (xs : TSyntax ``explicitBinders) : Bool :=
  let explicitBinders := xs.raw[0]
  if explicitBinders.getKind == ``Lean.unbracketedExplicitBinders then
    explicitBinders[0].getArgs.size == 1
  else if explicitBinders.getArgs.all (·.getKind == ``Lean.bracketedExplicitBinders) then
    explicitBinders.getArgs.size == 1 && explicitBinders[0][1].getArgs.size == 1
  else
    false

open Lean TSyntax.Compat in
/-- Unique existential quantifier: `∃! x, p x` means `ExistsUnique (fun x => p x)`.
    Rejects multiple binders (such as `∃! x y, p x y`) to avoid ambiguity between
    nested unique quantifiers and unique pairs. -/
macro "∃!" xs:explicitBinders ", " b:term : term => do
  if !isExplicitBinderSingular xs then
    Macro.throwError "The `ExistsUnique` notation should not be used with more than one binder.\n\n\
      The reason for this is that `∃! (x : α), ∃! (y : β), P x y` has a completely different \
      meaning than `∃! (p : α × β), P p.1 p.2`. To prevent confusion, this notation requires \
      that you be explicit and use one with the correct semantics."
  expandExplicitBinders ``ExistsUnique xs b

/-- Pretty-printer unexpander for `ExistsUnique`, rendering `ExistsUnique (fun x => b)`
    as `∃! x, b` and `ExistsUnique (fun (x : t) => b)` as `∃! x : t, b`. -/
@[app_unexpander ExistsUnique]
meta def unexpandExistsUnique : Lean.PrettyPrinter.Unexpander
  | `($(_) fun $x:ident => $b)        => `(∃! $x:ident, $b)
  | `($(_) fun ($x:ident : $t) => $b) => `(∃! $x:ident : $t, $b)
  | _                                 => throw ()

end
