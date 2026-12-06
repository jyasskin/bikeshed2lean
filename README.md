# `bikeshed2lean`

`bikeshed2lean` is a compiler from Bikeshed (`.bs`) specifications to [Lean 4](https://lean-lang.org/) definitions and per-spec JSON symbol manifests.
It pairs a patched [Bikeshed fork](https://github.com/jyasskin/bikeshed/tree/bikeshed2lean) (adding first-class `lean-*` attributes, `Lean-*` metadata keys, `data-lean-*` HTML normalization, and `Invariant:` / `Theorem:` blocks) with the `b2l` Python compiler and the `Bikeshed2Lean` Lean 4 support library (`lean/`).

For architecture decisions, manifest design, and living ADRs, see [docs/decisions/README.md](docs/decisions/README.md).

## Prerequisites

- **Python 3.12+** with `venv` and `pip`.
- **Lean 4** managed via `elan` / `lake` (toolchain pinned in [`lean/lean-toolchain`](lean/lean-toolchain)).
- **A patched Bikeshed checkout** (`https://github.com/jyasskin/bikeshed`, branch `bikeshed2lean`), because upstream Bikeshed rejects `Lean-*` metadata keys and `lean-*` attributes.

## Setup

From a parent `workspace/` directory, clone the patched Bikeshed fork and `bikeshed2lean` side by side, create `workspace/.venv`, and install both in editable mode:

```bash
git clone -b bikeshed2lean https://github.com/jyasskin/bikeshed.git bikeshed
git clone -b bikeshed2lean https://github.com/jyasskin/bikeshed2lean.git bikeshed2lean

python3 -m venv .venv
source .venv/bin/activate
pip install --config-settings editable_mode=compat -e bikeshed -e bikeshed2lean
bikeshed update
```

Both executables are then on `PATH`; `bikeshed2lean` errors if it finds an unpatched `bikeshed`.

## Usage

See [docs/AUTHORING.md](docs/AUTHORING.md) for end-to-end authoring and build instructions:

- [§1.2 Metadata, Lake Package Layout, and File Lifecycle](docs/AUTHORING.md#12-metadata-lake-package-layout-and-file-lifecycle) — `Lean-*` metadata, `lakefile.toml`, pinned `lake-manifest.json`, and local overrides.
- [§1.4 Copy-Pasteable Minimal Recipes](docs/AUTHORING.md#14-copy-pasteable-minimal-recipes) — standalone and cross-spec starter templates.
- [§1.5 Compilation, Built-In Checks, CI, and Failure-Mode Triage](docs/AUTHORING.md#15-compilation-built-in-checks-ci-and-failure-mode-triage) — `bikeshed2lean --input`, `--check`, `lake build`, and `lake comparator`.

## Development and Testing

With `workspace/.venv` activated, from the `bikeshed2lean/` repo root:

```bash
# Build the Bikeshed2Lean Lean 4 support library
lake --dir lean build

# Run all unit tests and golden manual specification tests (see tests/README.md)
python -m unittest discover -s tests

# Run strict static type checking
mypy
```

If your editable Bikeshed install uses setuptools' default PEP 660 dynamic finder rather than `--config-settings editable_mode=compat`, run `mypy` with:

```bash
MYPYPATH=../bikeshed mypy
```
