# `bikeshed2lean`

`bikeshed2lean` is a compiler from Bikeshed (`.bs`) specifications to total Lean 4 definitions and per-spec JSON symbol manifests.
It pairs a Bikeshed checkout with the Lean patch applied (adding first-class `lean-*` attributes, `Lean-*` metadata keys, `data-lean-*` HTML normalization, and `Invariant:` / `Theorem:` blocks) with the `b2l` Python compiler and the `Bikeshed2Lean` Lean 4 support library (`lean/`).

For a step-by-step specification author's guide covering all 14 `lean-kind`s, the 20 author input attributes, the 15 public reflected `data-lean-*` attributes, prose/DOM inference rules, `Termination:` notes, `Invariant:` / `Theorem:` blocks, `lake comparator` verification, and `lean-manual` bindings, see [docs/AUTHORING.md](docs/AUTHORING.md).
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

Add `Lean-Namespace`, optional `Lean-Root` (default `lean`), and any `Lean-Import: <Namespace> <git-url> [<rev> [<subDir>]]` entries for normatively cited upstream compiled specs to `<pre class="metadata">`, then opt in sections, headings, definitions, algorithms, tables, or grammars with `lean-*` attributes.
See [docs/AUTHORING.md](docs/AUTHORING.md) for practical examples of every `lean-kind`,
and [docs/decisions/README.md](docs/decisions/README.md) or the `Lean Annotations` section of the patched Bikeshed documentation for the complete reference of the 3 `Lean-*` metadata keys, 20 `lean-*` input attributes, 15 public `data-lean-*` HTML attributes, and `Invariant:` / `Theorem:` blocks.

### Compiling a Standalone Specification

With `.venv` activated:

```bash
bikeshed2lean \
  --input path/to/spec.bs \
  --output path/to/lean/Spec/Generated.lean \
  --manifest-out path/to/lean/spec.lean-manifest.json
```

If a sibling `Prelude.lean` file exists next to `--output`, `bikeshed2lean` automatically emits `public import <Lean-Namespace>.Prelude` in `Generated.lean` without requiring an explicit `Lean-Import` entry.
Generated files use Lean 4's `module` system (`module`, `public import ...`, `@[expose] public section`) and fit into the 5-layer specification package layout (`Prelude` → `Generated` → `Spec` → `Proofs/` + `Solution` → `<Namespace>`).

### Compiling a Downstream Specification and Syncing `lakefile.toml`

When a specification declares `Lean-Import: <Namespace> <git-url> [<rev> [<subDir>]]` (which must also appear in Bikeshed's normative bibliography), invoke `bikeshed2lean` through `lake env` so upstream `*.lean-manifest.json` files are discovered automatically from resolved Lake packages via `LEAN_SRC_PATH` (or from `lake-manifest.json` + `.lake/package-overrides.json`):

```bash
lake --dir path/to/lean env bikeshed2lean \
  --input path/to/downstream.bs \
  --output path/to/lean/Downstream/Generated.lean \
  --manifest-out path/to/lean/downstream.lean-manifest.json
```

Pass repeatable `--import-manifest` flags only for additional hand-authored or non-Lean external manifests (such as external algorithm or IDL oracle manifests).

When `<output>/../../lakefile.toml` exists (or `--lakefile <path>` is passed explicitly), `bikeshed2lean` synchronizes the `[[require]]` entries inside `# BEGIN bikeshed2lean-deps` … `# END bikeshed2lean-deps` from `Lean-Import:` while leaving everything outside the markers (such as `Bikeshed2Lean`, `[[lean_lib]]`, and `defaultTargets`) untouched.

### Checking Generated Files, HTML Parity, and Proofs in CI or Makefiles

Every `bikeshed2lean` run automatically checks serialized HTML reflection parity (verifying zero leaked `lean*`/`bs-lean*` attributes, zero `data-lean-*` on `.theorem` blocks, and exact 1-to-1 parity between HTML `data-lean-*` attributes and the JSON manifest).
Pass `--check` to verify that `Generated.lean`, the JSON manifest, optional `Challenge.lean` (`--challenge-out`) and `comparator.json` (`--comparator-out`), and the managed `lakefile.toml` dependency block on disk match a fresh compilation without modifying disk (exits `1` with a unified diff on drift, including extra undeclared dependencies or missing markers in `lakefile.toml`):

```bash
lake --dir path/to/lean env bikeshed2lean \
  --input path/to/spec.bs \
  --output path/to/lean/Spec/Generated.lean \
  --manifest-out path/to/lean/spec.lean-manifest.json \
  --challenge-out path/to/lean/Spec/Challenge.lean \
  --comparator-out path/to/lean/comparator.json \
  --check
```

Then build the Lean package (with `warningAsError = true`) and verify `Solution.lean` against `Challenge.lean` with `lake comparator`:

```bash
lake --dir path/to/lean build
(cd path/to/lean && lake comparator)
```

Generated `Challenge.lean` modules emit `set_option warn.sorry false` so package-level `warningAsError = true` allows intentional challenge `sorry` obligations while still catching all other warnings and keeping `Solution.lean` strictly warning- and `sorry`-free.
The `./bikeshed2lean.py` wrapper accepts the exact same flags if you prefer invoking the script path directly.

### Linking a Specification's Lean 4 Project

Enable `warningAsError = true` and depend on the `Bikeshed2Lean` Lake package outside `# BEGIN/END bikeshed2lean-deps` in your specification's `lakefile.toml`:

```toml
name = "spec"
defaultTargets = ["Spec"]
leanOptions = { warningAsError = true }

[[require]]
name = "Bikeshed2Lean"
git = "https://github.com/jyasskin/bikeshed2lean"
rev = "bikeshed2lean"
subDir = "lean"

# BEGIN bikeshed2lean-deps
# END bikeshed2lean-deps

[[lean_lib]]
name = "Spec"
```

For offline or multi-repo local development without touching `lakefile.toml`, copy `package-overrides.example.json` to the gitignored `.lake/package-overrides.json` inside `lean/` (keeping a `lake-manifest.json` file alongside `lakefile.toml`; in Lake v5.0.0, each local override `"dir"` resolves relative to `lean/` and requires `"inherited": false`).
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
