---
name: bikeshed2lean-compiler-dev
description: >-
  Load when modifying, refactoring, testing, or reviewing
  bikeshed2lean's Python compiler (b2l/), Lean 4 runtime (lean/Bikeshed2Lean/),
  or companion Bikeshed Lean integration.
---

# `bikeshed2lean` Compiler & Runtime Development

## Architecture Boundary (Bikeshed vs. `b2l/` vs. Lean Runtime)

- **Patched Bikeshed:** Normalizes authored `lean-*` attributes into internal DOM attributes, validates metadata (`Lean-Aliasing`, `Lean-Import`, `Lean-Root`), enforces the 1-per-block theorem/invariant contract, synthesizes content-hashed `theorem-<8hex>` / `invariant-<8hex>` IDs when `id` is omitted, and reflects only the public `data-lean-*` subset onto HTML `<dfn>` / `<div algorithm>` elements (zero `data-lean-*` on `.theorem`).
- **`b2l/`:** Parses Bikeshed DOM output via `bikeshed.Spec` (accounting for smart-typography quotes and local link text), resolves cross-spec symbol manifests (`--import-manifest`), compiles specification definitions, algorithms, invariants, and theorems into Lean 4, and manages `Challenge.lean` and `lakefile.toml` `[[require]]` verification.
  If adding general compiler support for typed local variables in the future, follow ReSpec's `data-type` precedent (`<var data-type="...">`, mapping the spec-level type name to its Lean name via its definition) rather than inventing a Lean-specific `<var>` attribute.
- **`lean/Bikeshed2Lean/`:** Provides a minimal, spec-agnostic Lean 4 runtime supporting generated definitions, control flow, and identity/equality semantics.
  Keep runtime dependencies minimal.

## Developing Companion Bikeshed Patches

- **Patched environment check:** Before editing or testing either repository, confirm `bikeshed.lean` resolves to the patched `bikeshed` checkout per `AGENTS.md`.
  If an unpatched `bikeshed` is active, stop with a clear setup error rather than duplicating Bikeshed parsing in `b2l/`.
- **Minimal, upstream-friendly patches:** Concentrate Lean normalization and validation in `bikeshed/lean.py`, touching existing Bikeshed modules only for minimal hooks.
  Match unpatched Bikeshed's coding style and naming conventions inside Bikeshed files.
- **Strict spec-agnosticism & public HTML contract:** Keep Bikeshed patches and `tests/unit/test_lean.py` 100% spec-agnostic (synthetic domains such as `Widget`), while `docs/index.bs` keeps instructions generic and may include real specification examples where helpful.
  Map authored `lean-*` attributes to internal attributes during parsing, report validation failures through Bikeshed's message system, strip all internal and raw `lean-*` attributes before serialization, and reflect only the documented public `data-lean-*` subset onto opted-in `<dfn>` / anonymous `<div algorithm>` elements (never on `.theorem` blocks).
- **Styles, metadata, and docs:** Keep theorem and invariant stylesheets opt-outtable via `Boilerplate: style-invariant off, style-theorem off`.
  Document every user-facing Lean attribute, metadata key, and block syntax in `docs/index.bs`, minimizing forward references (linking any that remain to their full explanation) and avoiding repeated prose.
- **Verification in the Bikeshed checkout:** Run `mypy .` (0 errors, 0 `type: ignore`), `python -m unittest discover -s tests/unit` (adding new unit tests to `tests/unit/test_lean.py`), and `python -m bikeshed -f spec docs/index.bs /dev/null` (using the highest `--die-on` level that passes upstream, with zero new warnings or errors).
  Never patch Bikeshed's spec-data fetcher offline if `spec-data` is missing or stale; ask the user to run `bikeshed update`.

## Lean 4.36 & Codegen Traps Caught in Practice

- **Nominal wrappers vs. `def` aliases:** Type aliases (`def`) share `ValueIdentity` via definitional equality; use single-field `structure`s without `Coe` from `List` when identity and equality must diverge.
- **`isIdentical` transparency:** Define `isIdentical` as `@[simp] abbrev`, not `@[simp] def`, so `dite_congr` and `generalize` rewrite smoothly.
- **`module` + `@[expose]` literal proofs:** Emit `rfl` rather than `by decide` on constant string/character refinement literals to avoid `(kernel) application type mismatch` in abstracted `_proof_N` terms.
- **Total loops & optional arguments:** Never emit Lean `do`-`while` (implicitly `partial`); compile loops as structurally/well-founded recursive `let rec loop`.
  Emit `@fn` when referring to functions with defaulted optional parameters in higher-order contexts.
- **Soundness of Python-synthesized proofs:** Keep inline Lean proof synthesis restricted to tight syntactic allowlists (for example, guarding against multi-binder `:` types, literals, and lower-precedence connectives) rather than ad-hoc Lean expression parsers.
- **Unified `followed by` & container checks:** Infer concatenation operand segments recursively rather than flatly scanning all tokens.

## Testing & Verification Workflow

- Run unit and golden/typecheck manual tests under `bikeshed2lean/`:
  - `lake --dir lean build`
  - `mypy b2l bikeshed2lean.py tests` (setting `MYPYPATH` to the Bikeshed checkout if editable-installed without compat mode)
  - `python -m unittest discover -s tests` (includes the automated spec-agnosticism suite and `tests/manual/` end-to-end specs; run `python -m tests.test_manual --filter ...` or `--rebase` when iterating on manual cases)
- For `Lean-Import` unit tests, use local-path `git` repositories rather than inventing test-only `.bs` syntax.
- Add a fail-closed `CompileError` negative test for every new compiler failure path, and verify the automated spec-agnosticism suite passes.
- When a compiler or Bikeshed change implies changes to authored `.bs` markup or prose, exercise it in at least one real specification—ideally two real specifications in addition to a foundational data-structure spec (such as WHATWG Infra, whose low-level phrasing is atypical)—so both tests and reviewers have concrete examples to evaluate, and run a review with [`bikeshed2lean-review`](../bikeshed2lean-review/SKILL.md).
