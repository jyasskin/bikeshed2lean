# `bikeshed2lean` Testing

This directory contains `bikeshed2lean`'s unit tests and golden manual specification tests.
All test fixtures are strictly specification-agnostic (using synthetic domain vocabularies) and are mechanically typechecked against Lean 4 (`Bikeshed2Lean`) with `-DwarningAsError=true`.

## Layout

- [`test_bikeshed2lean.py`](test_bikeshed2lean.py) — Python `unittest` suite exercising compiler subsystems, CLI packaging/resolution, end-to-end pipelines, fail-closed diagnostics, and the automated spec-agnosticism check (`TestStrictSpecAgnosticism`).
- [`test_manual.py`](test_manual.py) — Golden manual-test runner (compatible with both `python3 -m unittest discover -s tests` and direct CLI invocation `./tests/test_manual.py`).
- [`manual/`](manual/) — Focused hand-written Bikeshed specifications, one folder per feature (`<name>/<name>.bs`).

## Running Tests

From the `bikeshed2lean` repository root (with `.venv` activated):

```bash
# Run both unit tests and all manual golden tests
python -m unittest discover -s tests

# Run only the manual golden tests via the CLI runner
./tests/test_manual.py

# Filter manual tests by case-insensitive substring(s)
./tests/test_manual.py --filter grammars001 state-machine

# Skip Lean 4 typechecking for fast iteration on codegen/manifest diffs
./tests/test_manual.py --no-lean
```

## Judging Manual Tests

Each test lives in `tests/manual/<name>/` and contains `<name>.bs`, plus optional:

- `imports/*.lean-manifest.json` — Upstream or hand-authored external manifests automatically loaded as `--import-manifest` in sorted order.
- `<name>-files/*.lean` — Support Lean modules pre-compiled into a temporary build directory on `LEAN_PATH` before typechecking `<name>.lean`.
  When `<name>-files/<Lean-Namespace>/Prelude.lean` exists (with dotted namespaces mapped to subdirectories), the runner passes `include_prelude_module=True` to `SpecCompiler`, mirroring the CLI's automatic sibling `Prelude.lean` import (`public import <Lean-Namespace>.Prelude`) without requiring `Lean-Import`.

Tests are judged byte-for-byte:

- **Positive tests** (containing `<name>.lean` and `<name>.lean-manifest.json`):
  1. Compiled Lean output must match `<name>.lean` byte-for-byte.
  2. Emitted manifest JSON must match `<name>.lean-manifest.json` byte-for-byte.
  3. Rendered HTML must contain only the 16 public `data-lean-*` attributes on `<dfn>`, heading-hosted `<hN dfn>`, and anonymous `<div algorithm>` elements, matching the manifest 1-to-1 with zero leaked internal or non-definition attributes.
  4. Generated Lean must typecheck cleanly with `lake --dir lean env lean -DwarningAsError=true` (unless `--no-lean` is passed).
- **Negative tests** (containing `<name>.error.txt` instead of `<name>.lean`):
  Compilation must fail closed with a `CompileError` matching `<name>.error.txt` byte-for-byte (compiled with relative `source_name="<name>.bs"` so diagnostics never embed machine-specific paths).

## Rebasing Golden Files

When an intentional compiler change updates generated Lean, manifest JSON, or error messages, regenerate golden files with `--rebase`:

```bash
./tests/test_manual.py --rebase
./tests/test_manual.py --rebase --filter structs-and-fields001
```

Unless `--no-lean` is passed, `--rebase` still mechanically typechecks every rebased positive `.lean` file so broken output is never accepted silently.

## Creating New Manual Tests

1. Create `tests/manual/<feature>001/<feature>001.bs` using only synthetic, spec-agnostic terminology (no real-world specification terms).
2. Add any needed upstream manifests under `imports/*.lean-manifest.json` and support Lean modules under `<feature>001-files/*.lean`.
3. For a negative test, create an empty `<feature>001.error.txt` (or name the folder `error-<feature>001`).
4. Run `./tests/test_manual.py --rebase --filter <feature>001`, inspect the generated golden files carefully, and run `python3 -m unittest discover -s tests` to confirm everything passes including `TestStrictSpecAgnosticism`.
