# `bikeshed2lean`

`bikeshed2lean` is a compiler from Bikeshed (`.bs`) specifications to total Lean 4 definitions and per-spec JSON symbol manifests.
It pairs a Bikeshed checkout with the Lean patch applied (adding first-class `lean-*` attributes, `Lean-*` metadata keys, `data-lean-*` HTML normalization, and `Invariant:` / `Theorem:` blocks) with the `b2l` Python compiler and the `Bikeshed2Lean` Lean 4 support library (`lean/`).

For a step-by-step specification author's guide covering all 14 `lean-kind`s, the 19 author input attributes, the 15 public reflected `data-lean-*` attributes, prose/DOM inference rules, `Termination:` notes, `Invariant:` / `Theorem:` blocks, and `lean-manual` bindings, see [docs/AUTHORING.md](docs/AUTHORING.md).
For architecture decisions, manifest design, and living ADRs, see [docs/decisions/README.md](docs/decisions/README.md).

## Prerequisites

- **Python 3.12+** with `venv` and `pip`.
- **Lean 4** managed via `elan` / `lake` (toolchain pinned in [`lean/lean-toolchain`](lean/lean-toolchain)).
- **A Bikeshed checkout with the Lean patch applied** (providing `bikeshed.lean`).

## Setup

Create a virtual environment and install both the patched Bikeshed checkout and `bikeshed2lean` in editable mode:

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install --config-settings editable_mode=compat -e /path/to/patched-bikeshed -e .
bikeshed update
```

Installing both packages into `.venv` puts the patched `bikeshed` and `bikeshed2lean` executables directly on `PATH` inside the activated environment:

- No `PYTHONPATH` overrides or `--bikeshed-dir` flags are needed.
- Your global Python and `pipx` installations stay untouched.
- `b2l/cli.py` detects the patched `bikeshed` package directly from the active environment without mutating `sys.path`.
  If you accidentally invoke `bikeshed2lean` inside an environment containing an unpatched upstream `bikeshed`, it exits with an error directing you to install the patched checkout or pass `--bikeshed-dir`.
- Passing `--config-settings editable_mode=compat` lets `mypy` discover the editable Bikeshed checkout automatically;
  if `bikeshed` was installed with setuptools' default PEP 660 dynamic finder instead, pass `MYPYPATH=/path/to/patched-bikeshed` when invoking `mypy`.

If you are working offline and already have Bikeshed's spec data cached locally, omit `bikeshed update` and pass `--no-update` when invoking `bikeshed`.

## Usage

### Annotating a Bikeshed Specification

Add `Lean-Namespace` (and any `Lean-Import` entries for upstream compiled specs) to `<pre class="metadata">`, then opt in sections, headings, definitions, algorithms, tables, or grammars with `lean-*` attributes.
See [docs/AUTHORING.md](docs/AUTHORING.md) for practical examples of every `lean-kind`,
and [docs/decisions/README.md](docs/decisions/README.md) or the `Lean Annotations` section of the patched Bikeshed documentation for the complete reference of the 2 `Lean-*` metadata keys, 19 `lean-*` input attributes, 15 public `data-lean-*` HTML attributes, and `Invariant:` / `Theorem:` blocks.

### Compiling a Standalone Specification

With `.venv` activated:

```bash
bikeshed2lean \
  --input path/to/spec.bs \
  --output path/to/Spec/Generated.lean \
  --manifest-out path/to/spec.lean-manifest.json
```

If a sibling `Prelude.lean` file exists next to `--output`, `bikeshed2lean` automatically emits `public import <Lean-Namespace>.Prelude` in `Generated.lean` without requiring an explicit `Lean-Import` entry.
Generated files use Lean 4's `module` system (`module`, `public import ...`, `@[expose] public section`) and fit into the 5-layer specification package layout (`Prelude` → `Generated` → `Spec` → `Proofs/` + `Solution` → `<Namespace>`).

### Compiling a Downstream Specification

When a specification links to definitions in one or more upstream compiled specifications, pass repeatable `--import-manifest` flags:

```bash
bikeshed2lean \
  --input path/to/downstream.bs \
  --output path/to/Downstream/Generated.lean \
  --manifest-out path/to/downstream.lean-manifest.json \
  --import-manifest path/to/upstream.lean-manifest.json
```

### Checking Generated Files in CI or Makefiles

Pass `--check` to verify that the generated Lean file and JSON manifest on disk match a fresh compilation without modifying disk (exits `1` with a unified diff on drift):

```bash
bikeshed2lean \
  --input path/to/spec.bs \
  --output path/to/Spec/Generated.lean \
  --manifest-out path/to/spec.lean-manifest.json \
  --check
```

The `./bikeshed2lean.py` wrapper accepts the exact same flags if you prefer invoking the script path directly.

### Linking a Specification's Lean 4 Project

Depend on the `Bikeshed2Lean` Lake package from your specification's `lakefile.toml`:

```toml
[[require]]
name = "Bikeshed2Lean"
path = "/path/to/bikeshed2lean/lean"
```

Generated modules automatically emit `module`, `public import Bikeshed2Lean`, `@[expose] public section`, and `open Bikeshed2Lean`.

### Building HTML with the Patched `bikeshed` CLI

With `.venv` activated, `bikeshed` resolves to the installed patched checkout and emits normalized public `data-lean-*` attributes matching the JSON manifest:

```bash
bikeshed spec path/to/spec.bs path/to/spec.html
```

## Development and Testing

With `.venv` activated from the `bikeshed2lean` repository root:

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
MYPYPATH=/path/to/patched-bikeshed mypy
```
