# 1. Record architecture decisions

Date: 2026-12-03
Updated: 2026-12-05

## Context

`bikeshed2lean` spans four coupled components: a modified Bikeshed processor, a spec-agnostic prose-to-Lean compiler, a reusable Lean 4 runtime/dialect package (`Bikeshed2Lean`), and multiple downstream specifications (`infra.bs`, `encoding.bs`, `url.bs`).
Multiple engineers and reviewers collaborate asynchronously across these boundaries, and architectural choices about Bikeshed syntax, HTML normalization, symbol manifests, and Lean dialect types constrain downstream specs and proof suites.

## Considered Options

- **Living Markdown ADRs in `docs/decisions/`**: Store one active ADR per independent architectural decision in `bikeshed2lean/docs/decisions/NNNN-kebab-case-title.md`, indexed in `README.md`, encoding lifecycle strictly via directory path (`draft/`, root, `obsolete/`) and updating decisions in place rather than chaining immutable `Superseded by` files.
- **Single flat decision log**: Keep all architectural and tactical decisions together in one long file at the workspace root.
- **Monolithic design doc and inline comments only**: Rely solely on a single design document and code comments without recording rejected alternatives or revision rationale.

## Decision

We adopt living Markdown ADRs under `bikeshed2lean/docs/decisions/` using lightweight headings (`# N. Title`, `Date:`, `## Context`, `## Considered Options`, `## Decision`, optional `## Consequences`) and semantic line breaks.
Each independent architectural decision gets its own ADR, updated in place when direction changes (moving prior decisions into `## Considered Options` and adding `Updated:`), while practical spec-author guidance lives in [`docs/AUTHORING.md`](../AUTHORING.md) and unanswered workspace-level design questions live in root `OPEN_QUESTIONS.md`.
