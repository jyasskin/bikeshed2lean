---
name: bikeshed2lean-authoring
description: >-
  Load when authoring or editing Bikeshed (.bs) specifications for Lean 4 compilation
  with bikeshed2lean, updating spec Makefiles or CI workflows, or editing docs/AUTHORING.md.
---

# Authoring Bikeshed Specifications for `bikeshed2lean`

Consult [docs/AUTHORING.md](../../../docs/AUTHORING.md) and [docs/decisions/README.md](../../../docs/decisions/README.md) as the authoritative references, applying these non-obvious rules when writing or auditing specs:

## Minimal Markup & Canonical Prose

- **Omit redundant attributes:** Omit bare `lean` whenever another non-ignore opt-in `lean-*` attribute (`lean-kind`, `lean-name`, `lean-manual`, `lean-params`, etc.) is already present.
  `lean-ignore` and `lean-aliasing-note` never opt an element in.
- **Algorithm headers & parameters:**
  - Use post-var typing: `given <var>x</var> (a [=Type=])`, `an optional <var>x</var> (a [=Type=])`, or `(null or a [=Type=]) with default null`, paired with `They return ...` or `which return ...:` and explicit `updating <var>x</var>` for in-place mutations.
  - Use `nonnegative integer` for `Nat` parameters/returns (not bare `number` or `integer`).
  - Use prose container type variables (`of <var>Elem</var>`, `from <var>Key</var> to <var>Value</var>`) with section- or `<dfn>`-scoped `lean-needs-equality` / `lean-needs-inhabited` (omitting `of <var>Elem</var>` only for unused generic parameters).
- **Conditionals, switches, sums, and enums:**
  - Always write `, then` in inline `If ..., then` steps and theorem/invariant implications (compilation fails closed on comma-only `if <cond>, <prop>`).
  - Use `<dl class=switch>` for payload-destructuring or multi-arm switches, `<ul>` lists for sum types, and inline `<dfn for="...">` links for local enum values.
- **Verify `<dfn>` attributes against Bikeshed docs:** Do not invent attributes on `<dfn>` without checking Bikeshed's documentation to ensure they do not collide with built-in definition types or attributes (for example, `value` exports a public CSS value definition).
- **`Termination:` notes:** Document loop termination using one of the supported informative `Termination:` note forms (or a linked `<dfn>` rank measure), never ad-hoc phrasing or deleted compiler attributes.

## Invariants, Theorems, and Challenge Verification

- **Strict 1-per-block rule:** Keep strictly 1 theorem per `.theorem` block and 1 invariant per `.invariant` block, with no descendant `lean*` attributes inside them (besides pure `<var>` type annotations where supported).
  Use explicit `Given <var>x</var> (a [=T=]), ...` binders in invariants (`T → Prop`) and `For any <var>x</var> (a [=T=]), ...` / `∃!` `"there exists a unique"` parse-tree prose in theorems, aiming for **0** `lean-signature` attributes.
- **Grouping & heading outline:** Group related invariants via `<dfn lean-invariant for=...>` + `<ul>` of links/inline invariants.
  Place any theorem summary subsection `<h4 id=...-theorems>` only at the **end** of its parent `<h3>` so HTML heading outline generation does not swallow subsequent algorithms.
- **Spec-side CI & `Makefile`s:**
  - Commit the 5-layer `lean/` package (`Prelude.lean`, `Generated.lean`, `Spec.lean`, `Proofs/*.lean`, `Solution.lean`) plus `Challenge.lean` and `comparator.json` so PR diffs and `lake comparator` catch spec/proof drift.
  - Declare `Lean-Aliasing` (`no-aliasing` + normative `<p lean-aliasing-note>`—never `.note`—or `explicit-in-place-algorithms`), `Lean-Root` (defaults to `lean`), and Git-URL `Lean-Import` metadata listed normatively in the bibliography.
  - Invoke `bikeshed`, `bikeshed2lean`, and `lake` via `PATH` in `Makefile` targets, without hardcoded tool paths or `/tmp` artifacts.
  - In GitHub Actions with `leanprover/lean-action`, run `lake` with `working-directory: lean` (because `lean-action` does not set a global default toolchain for `lake --dir lean`), and preserve action defaults unless a step specifically requires overriding one.

## Keeping `docs/AUTHORING.md` Accurate

- Keep instructions generic, though examples from actual specification text are welcome when they clarify a rule.
- Avoid referencing any terms internal to the compiler (internal attributes, compiler pass or class names, or helper identifiers).
- Do not repeat explanations across sections, and minimize forward references; whenever a forward reference is necessary, link it to the full explanation.
- Whenever `docs/AUTHORING.md` changes, run a first-time-reader documentation review focused on the changed sections using the [`bikeshed2lean-review`](../bikeshed2lean-review/SKILL.md) skill.
