# `bikeshed2lean`

`bikeshed2lean` is a compiler from Bikeshed (`.bs`) specifications to [Lean 4](https://lean-lang.org/) definitions and per-spec JSON symbol manifests.
It pairs a patched [Bikeshed fork](https://github.com/jyasskin/bikeshed/tree/bikeshed2lean) (adding first-class `lean-*` attributes, `Lean-*` metadata keys, `data-lean-*` HTML normalization, and `Invariant:` / `Theorem:` blocks) with the `b2l` Python compiler and the `Bikeshed2Lean` Lean 4 support library (`lean/`).

For a step-by-step specification author's guide covering every `lean-kind`, author input and reflected `data-lean-*` attributes, prose/DOM inference rules, `Termination:` notes, `Invariant:` / `Theorem:` blocks, `lake comparator` verification, file lifecycles, and `lean-manual` bindings, see [docs/AUTHORING.md](docs/AUTHORING.md).
For architecture decisions, manifest design, and living ADRs, see [docs/decisions/README.md](docs/decisions/README.md).

## Prerequisites

- **Python 3.12+** with `venv` and `pip`.
- **Lean 4** managed via `elan` / `lake` (toolchain pinned in [`lean/lean-toolchain`](lean/lean-toolchain), currently `leanprover/lean4:v4.36.0`).
- **A patched Bikeshed checkout** (`https://github.com/jyasskin/bikeshed`, branch `bikeshed2lean`), because upstream Bikeshed rejects `Lean-*` metadata keys and `lean-*` attributes.

## Setup

From a parent `workspace/` directory, clone the patched Bikeshed fork and `bikeshed2lean` side by side, create a virtual environment, and install both in editable mode:

```bash
git clone -b bikeshed2lean https://github.com/jyasskin/bikeshed.git bikeshed
git clone -b bikeshed2lean https://github.com/jyasskin/bikeshed2lean.git bikeshed2lean
cd bikeshed2lean

python3 -m venv .venv
source .venv/bin/activate
pip install --config-settings editable_mode=compat -e ../bikeshed -e .
bikeshed update
```

Installing both packages into `.venv` puts the patched `bikeshed` and `bikeshed2lean` executables directly on `PATH` inside the activated environment:

- No `PYTHONPATH` overrides or `--bikeshed-dir` flags are needed.
- Your global Python and `pipx` installations stay untouched.
- `b2l/cli.py` detects the patched `bikeshed` package directly from the active environment without mutating `sys.path`.
  If you accidentally invoke `bikeshed2lean` inside an environment containing an unpatched upstream `bikeshed`, it exits with an error directing you to install the patched checkout or pass `--bikeshed-dir`.
- Passing `--config-settings editable_mode=compat` lets `mypy` discover the editable Bikeshed checkout automatically;
  if `bikeshed` was installed with setuptools' default PEP 660 dynamic finder instead, pass `MYPYPATH=../bikeshed` when invoking `mypy`.

If you are working offline and already have Bikeshed's spec data cached locally, omit `bikeshed update` and pass `--no-update` when invoking `bikeshed`.

## Usage

### Annotating a Bikeshed Specification

Add `Lean-Namespace`, optional `Lean-Root` (default `lean`), and any `Lean-Import: <Namespace> <git-url> [<rev> [<subDir>]]` entries for normatively cited upstream compiled specs to `<pre class="metadata">`, then opt in sections, headings, definitions, algorithms, tables, or grammars with `lean-*` attributes.
See [docs/AUTHORING.md](docs/AUTHORING.md) for practical examples of every `lean-kind`,
and [docs/decisions/README.md](docs/decisions/README.md) or the `Lean Annotations` section of the [patched Bikeshed documentation](https://github.com/jyasskin/bikeshed/blob/bikeshed2lean/docs/index.bs) for the full attribute and metadata reference.

### Compiling a Specification

With `.venv` activated, run `bikeshed2lean` through `lake env` whenever the spec has a `lean/` Lake project (so upstream `*.lean-manifest.json` files are discovered automatically from resolved Lake packages):

```bash
lake --dir path/to/lean env bikeshed2lean --input path/to/spec.bs
```

When `--output` is omitted, `bikeshed2lean` derives default paths relative to `--input` from `Lean-Root` (default `lean`), `Lean-Namespace`, and `Shortname`:

- `<Lean-Root>/<Lean-Namespace>/Generated.lean` (override with `--output`)
- `<Lean-Root>/<Shortname>.lean-manifest.json` (override with `--manifest-out`)
- `<Lean-Root>/<Lean-Namespace>/Challenge.lean` and `<Lean-Root>/comparator.json` whenever the spec has opted-in `.theorem` blocks or those files already exist (override with `--challenge-out` and `--comparator-out`)

Standalone specs without `Lean-Import` entries can also invoke `bikeshed2lean --input path/to/spec.bs` directly without `lake env`.
If a sibling `Prelude.lean` file exists next to `Generated.lean`, `bikeshed2lean` automatically adds `public import <Lean-Namespace>.Prelude` to `Generated.lean` without requiring an explicit `Lean-Import` entry.
Generated files use Lean 4's `module` system (`module`, `public import ...`, `@[expose] public section`) and fit into the 5-layer specification package layout (`Prelude` → `Generated` → `Spec` → `Proofs/` + `Solution` → `<Namespace>`).

Pass repeatable `--import-manifest` flags only for additional hand-authored or non-Lean external manifests (such as external algorithm or IDL oracle manifests; see [ADR 0003](docs/decisions/0003-cross-spec-symbol-manifest-and-resolution.md)).
When `<Lean-Root>/lakefile.toml` (or `<output>/../../lakefile.toml`, or `--lakefile <path>`) exists, `bikeshed2lean` synchronizes the `[[require]]` entries inside `# BEGIN bikeshed2lean-deps` … `# END bikeshed2lean-deps` from `Lean-Import:` while leaving everything outside the markers untouched.

### Checking Generated Files, HTML Parity, and Proofs in CI or Makefiles

Every `bikeshed2lean` run invokes patched Bikeshed in-process and checks serialized HTML reflection parity in memory (writing no HTML file; verifying zero leaked internal `lean*` attributes, zero `data-lean-*` on `.theorem` blocks, and exact 1-to-1 parity between HTML `data-lean-*` attributes and the JSON manifest).
Pass `--check` to verify that `Generated.lean`, the JSON manifest, optional `Challenge.lean` and `comparator.json`, and the managed `lakefile.toml` dependency block on disk match a fresh compilation without modifying disk (exits `1` with a unified diff on drift, including extra undeclared dependencies or missing markers in `lakefile.toml`):

```bash
lake --dir path/to/lean env bikeshed2lean --input path/to/spec.bs --check
```

Then build the Lean package (with `warningAsError = true`) and verify `Solution.lean` against `Challenge.lean` with [`lake comparator`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator):

```bash
lake --dir path/to/lean build
(cd path/to/lean && lake comparator)
```

Generated `Challenge.lean` modules emit `set_option warn.sorry false` so package-level `warningAsError = true` allows intentional challenge `sorry` obligations while still catching all other warnings and keeping `Solution.lean` strictly warning- and `sorry`-free.
The `./bikeshed2lean.py` wrapper accepts the exact same flags if you prefer invoking the script path directly.

### Linking a Specification's Lean 4 Project

Enable `warningAsError = true` and depend on the `Bikeshed2Lean` Lake package outside `# BEGIN/END bikeshed2lean-deps` in your specification's `lean/lakefile.toml` (and add `/lean/.lake/` to `.gitignore`):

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

Run `lake --dir path/to/lean update` (or the first `lake --dir path/to/lean build`) to generate [`lake-manifest.json`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#--tech-term-manifest) and commit it (`lake comparator` exits `2` without it).
For offline or multi-repo local development without editing `lakefile.toml`, configure [`lean/.lake/package-overrides.json`](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#package-overrides) (see [docs/AUTHORING.md Appendix A](docs/AUTHORING.md#appendix-a-offline-and-local-multi-repo-lake-setup) for a copy-pasteable example and offline manifest details).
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
MYPYPATH=../bikeshed mypy
```
