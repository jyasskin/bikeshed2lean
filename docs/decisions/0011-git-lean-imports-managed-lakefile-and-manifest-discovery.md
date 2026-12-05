# 11. Git-based `Lean-Import`, `Lean-Root`, managed `lakefile.toml`, and Lake manifest discovery

Date: 2026-12-05

## Context

Previously, specification `lakefile.toml` files and `Makefile`s hardcoded relative sibling paths (`../../infra/lean`, `../infra/lean/infra.lean-manifest.json`),
`Lean-Import` accepted only a bare Lean module name without repository coordinates,
and nothing verified that every `Lean-Import` specification was normatively cited by the Bikeshed document or matched the dependencies declared in `lakefile.toml`.
Relative sibling paths fail in single-repository checkouts and sandboxed builds (`bwrap`),
while manual `Makefile` manifest wiring drifts easily from `lakefile.toml` and `.bs` metadata.

## Considered Options

- **Keep relative sibling paths in `lakefile.toml` and `Makefile`s**:
  Simple for a single multi-repo workspace,
  but breaks standalone clones, CI, and single-repo sandboxes.
- **Require git URLs in `Lean-Import`, add `Lean-Root`, manage a delimited `lakefile.toml` dependency block, enforce normative references, and auto-discover manifests from Lake**:
  Makes the `.bs` document the single source of truth for upstream specification dependencies,
  keeps `lakefile.toml` standalone and cloneable via Git while supporting offline multi-repo local development via Lake's `.lake/package-overrides.json`,
  and removes hardcoded sibling manifest paths from downstream `Makefile`s.

## Decision

1. **`Lean-Root` metadata key**:
   Bikeshed adds `Lean-Root` (default `"lean"`), naming the Lean package directory relative to the spec's `Repository`, and emits `<meta name="lean-root" content="...">` whenever `Lean-Namespace` is set.
2. **Git-based `Lean-Import` syntax**:
   Bikeshed requires 2–4 whitespace-separated tokens: `Lean-Import: <Namespace> <git-url> [<rev> [<subDir>]]`.
   Bare single-token `Lean-Import: <Namespace>` is rejected via `m.die` (with no test-only bypass syntax).
   Omitting `<rev>` tracks the upstream default branch; `<subDir>` defaults to `"lean"`, and `.` denotes the repository root (omitting `subDir` in `lakefile.toml`).
3. **Normative bibliography enforcement**:
   `bikeshed2lean` checks every declared `Lean-Import` (matched by loaded manifest `spec` shortname or `base_urls`, falling back to lowercased package name) against Bikeshed's `normativeRefs` and fails closed with `CompileError` if any imported spec is omitted or cited only informatively.
4. **Managed `lakefile.toml` dependency block**:
   When `<output>/../../lakefile.toml` exists (or `--lakefile <path>` is passed explicitly), `bikeshed2lean` synchronizes `# BEGIN bikeshed2lean-deps` … `# END bikeshed2lean-deps` with exact `[[require]]` entries for `Lean-Import` while preserving everything outside the markers (`Bikeshed2Lean`, `[[lean_lib]]`, `defaultTargets`).
   Under `--check`, missing markers, mismatched entries, or extra undeclared dependencies inside the markers fail with a unified diff.
5. **Automatic Lake manifest discovery and local overrides**:
   `bikeshed2lean` automatically discovers upstream `*.lean-manifest.json` files for `Lean-Import` packages from `LEAN_SRC_PATH` (set by `lake --dir <root> env bikeshed2lean ...`) or from `lake-manifest.json` + `.lake/package-overrides.json`, while keeping `--import-manifest` for explicit/non-Lean external manifests.
   Verified empirically on Lake v5.0.0 (`Lean v4.36.0`):
   - `"dir"` in `.lake/package-overrides.json` resolves relative to the Lake project directory (`lean/`), not `.lake/`.
   - Each local `"type": "path"` override entry requires `"inherited": false`.
   - A `lake-manifest.json` file must exist alongside `lakefile.toml` (even with `"packages": []` or pinned entries) so Lake merges `.lake/package-overrides.json` offline without attempting a network `git fetch`.
   Specification repositories check in `lean/package-overrides.example.json` as a template and keep local `lean/.lake/package-overrides.json` gitignored.

## Consequences

- Downstream specification `Makefile`s invoke `lake --dir lean env bikeshed2lean ...` with zero hardcoded `../<upstream>` sibling paths.
- `lakefile.toml` works out-of-the-box in standalone clones via Git URLs while local multi-repo workspaces override dependencies cleanly in `.lake/package-overrides.json`.
- Missing normative citations or out-of-sync `lakefile.toml` spec dependencies are caught automatically by `--check`.
