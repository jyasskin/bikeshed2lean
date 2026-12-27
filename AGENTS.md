---
description: "Contributor constraints for bikeshed2lean: strict spec-agnosticism, fail-closed compilation, strict mypy, Lean proof hygiene, and documentation rules."
---

# `bikeshed2lean` Contributor Guidelines

## Hard Gates

- **Strict spec-agnosticism:** Never put specification-specific identifiers, heuristics, or special cases in `b2l/`, `lean/`, or unit tests (enforced by the automated spec-agnosticism unit test on compiler code, runtime Lean, and manual tests).
  Never add compiler support for narrow phrasing that appears in only 1–2 call sites across web specifications: 1–2-caller phrasing is an untestable form of spec-specific heuristic and belongs in rewritten spec prose or manual Lean instead.
  Code comments and documentation may cite examples from real specifications (keeping documentation instructions generic), while compiler code, runtime Lean, and tests must use synthetic domains (such as `Widget` or `Gadget`).
  Extend the automated spec-agnosticism forbidden-pattern list whenever you encounter a new spec-specific construct.
- **Small compiler, direct translation:** Prefer minimizing compiler complexity and translating specification prose directly into Lean over adding Lean-simplifying rewrites.
  Do not add Python compiler complexity solely to shorten downstream Lean proofs.
  Remove dead code after refactors, and undo a compiler simplification if it does not actually save code.
- **Fail closed:** Never silently ignore unrecognized prose, `Assert:` steps, conditional parentheticals in theorem patterns, cyclic invariant groups, missing `, then` in conditionals or theorems, unlinked bare `equals`, or missing `Termination:` notes.
  Raise `CompileError` with source file/line and add negative unit tests.
  Never add `.bs` syntax that exists solely for unit tests.

## Python & Bikeshed Standards

- **Patched `bikeshed` prerequisite:** Development requires a patched `bikeshed` checkout providing `bikeshed.lean` (currently `https://github.com/jyasskin/bikeshed`, branch `bikeshed2lean`).
  Verify `python -c "import bikeshed.lean"` succeeds before editing or running tests.
  If the environment has an unpatched `bikeshed`, do not work around missing `bikeshed.lean` support in `b2l/`; stop and report how to install the patched checkout alongside `bikeshed2lean` (`pip install --config-settings editable_mode=compat -e /path/to/patched-bikeshed -e .`) or pass `--bikeshed-dir <path>`.
  Ensure the CLI entrypoint emits that actionable error at runtime.
- **Reuse patched `bikeshed`:** Use `bikeshed.Spec` and Bikeshed APIs rather than duplicating markup parsing in `b2l/`.
  Validate Lean attributes/metadata cleanly in Bikeshed and reflect only the public `data-lean-*` contract onto published HTML (zero raw `lean-*` or internal attribute leaks, and zero `data-lean-*` on `.theorem` blocks).
- **Strict `mypy`:** Keep `mypy b2l bikeshed2lean.py tests` (with `MYPYPATH` pointing to the patched Bikeshed checkout when installed standalone) passing with **0 errors**, **0** `type: ignore`, and **0** `cast(Any)`.
- **Readability:** Name variables, parameters, helpers, and types so they fully explain what is happening to readers who are moderately familiar with Bikeshed source and web specifications, but not Lean or this project's conventions.
  Only use short names where they match unpatched Bikeshed's existing conventions (for example, `el`, `doc`, `dfn`, `tag`, `cls`, `attr`, `lt`, `ref`, `spec`, `node`, `text`, `pos`, `idx`, `cur`, `env`).

## Lean Output & Runtime Standards

- **Readability for spec editors:** Optimize generated `Generated.lean` and `Challenge.lean` for human specification editors (descriptive names instead of single-letter, `h`-prefixed, or numbered names, or `fuel`; `Loop` rather than `Aux`; `.continue_` rather than `.next`/`.cont`; `"parse tree"` / `ParseTree` rather than `"derivation"`; sentence-style theorem names).
- **Proof & type hygiene:** Keep `warningAsError = true`; never emit or introduce `sorry`, `admit`, `native_decide`, or `partial` outside `*Challenge.lean`.
  Do not derive `DecidableEq` by default on generated `structure`s; keep proof-only `DecidableEq` instances in downstream proof modules.
- **Exact semantics:** Map only `nonnegative integer` (not bare `number` or `integer`) to `Nat`.
  Compile `is`/`identical to` via `Bikeshed2Lean.isIdentical` (`ValueIdentity`) and linked `equals` via `BEq`.
  Keep every `public theorem` generated into `*Challenge.lean` sourced from `.bs` `.theorem` blocks (or auto-emitted state-machine assertion witnesses), with zero bespoke proof-signature hacks.

## Documentation & Tests

- Record architectural decisions in `docs/decisions/` (one decision per ADR).
- Document spec-authoring rules in `docs/AUTHORING.md` without referencing any terms internal to the compiler or duplicating option lists.
- Keep `README.md` free of assumed sibling directory layouts.
- Verify changes before submitting with `lake --dir lean build`, `mypy b2l bikeshed2lean.py tests`, and `python -m unittest discover -s tests`.
