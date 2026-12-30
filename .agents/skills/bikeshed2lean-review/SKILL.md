---
name: bikeshed2lean-review
description: >-
  Load when reviewing bikeshed2lean compiler or Bikeshed changes,
  evaluating specification prose changes proposed to simplify the compiler,
  auditing generated Lean or Python readability,
  or reviewing Bikeshed Lean and authoring documentation.
---

# Reviewing `bikeshed2lean`, Companion Specs, and Documentation

Use fresh, independent subagents rather than having the author agent review its own work.
Four specialized reviewer personas live alongside this skill in [`../../agents/`](../../agents/):

- [`docs-first-time-reader.md`](../../agents/docs-first-time-reader.md) (`docs-first-time-reader`) — Experienced W3C/WHATWG spec editor reading project docs for the first time against standard Bikeshed, ReSpec, and WHATWG baseline docs.
- [`spec-prose-reviewer.md`](../../agents/spec-prose-reviewer.md) (`spec-prose-reviewer`) — Experienced W3C/WHATWG spec editor empirically benchmarking prose changes and reviewing spec diffs.
- [`lean-readability-reviewer.md`](../../agents/lean-readability-reviewer.md) (`lean-readability-reviewer`) — Spec editor unfamiliar with Lean explaining spec-facing Lean code without reading `.bs`/`.py`/`Proofs/`.
- [`adversarial-critic.md`](../../agents/adversarial-critic.md) (`adversarial-critic`) — Strictly read-only verifier checking spec-agnosticism, soundness, HTML/manifest contracts, and independent test execution.

In Jetski, invoke each custom agent directly via `invoke_subagent` with its `name` above (custom agents with `inheritCustomizations: false` enforce strict context isolation).
In other coding harnesses, pass the linked Markdown file directly as the prompt template for a fresh read-only subagent.

## 1. First-Time-Reader Documentation Review (`docs-first-time-reader`)

- Provide local `/tmp` snapshots of upstream Bikeshed docs (`https://raw.githubusercontent.com/speced/bikeshed/refs/heads/main/docs/index.bs`), ReSpec docs (`https://respec.org/docs/`), and upstream WHATWG Infra (`https://raw.githubusercontent.com/whatwg/infra/refs/heads/main/infra.bs`) when available (removing `/tmp` files after the review completes), or let the reviewer fetch them read-only.
- Spawn **separate** fresh `docs-first-time-reader` subagents for each standalone entry-point document (for example, Bikeshed's documentation vs. `bikeshed2lean`'s authoring guide), because real editors may start with any entry point first.
  For incremental documentation edits, direct the reviewer to focus on the changed sections with surrounding context rather than re-auditing the whole document.
- Use a strong cross-family model when available, and spawn brand-new first-time readers on every subsequent review round.

## 2. Spec-Prose Regularization & Spec-Diff Review (`spec-prose-reviewer`)

- When evaluating prose changes proposed to simplify the compiler or reduce `lean-*` / manual Lean (or reviewing spec diffs), run independent WHATWG and W3C/CSSWG `spec-prose-reviewer` passes (and a cross-family pass when available).
- Benchmark against a multi-spec external corpus (see [`spec-prose-reviewer.md`](../../agents/spec-prose-reviewer.md)).
- Always surface a reviewer's wording improvements on user-suggested prose unless the user already considered and rejected that exact wording.

## 3. Generated & Spec-Facing Lean Readability (`lean-readability-reviewer`)

- For routine changes, ask `lean-readability-reviewer` to explain a **representative sample of changed functions and types**.
  When doing a full readability sweep, or when the user explicitly requests one, ask it to review every generated function.
- Compare the reviewer's plain-English explanations against the actual specification semantics to catch subtle misinterpretations caused by confusing Lean output.
- Fix one-off naming/comment/codegen issues directly; move unavoidable recurring Lean constructs into the `docs/AUTHORING.md` "Reading Generated and Hand-Written Lean Code" guide rather than repeating explanations inline.

## 4. Python Naming & Adversarial Verification

- **Python naming readability:** For significant changes in `b2l/` or companion Bikeshed Python code, ask a fresh subagent moderately familiar with Bikeshed source and web specifications (not Lean or project conventions) to inspect representative 80–120-line slices and flag any names that are not self-explanatory (outside existing conventions in unpatched Bikeshed).
- **Adversarial verification (`adversarial-critic`):** Run `adversarial-critic` on significant compiler, runtime, Bikeshed, or multi-spec changes to independently execute checks rather than trusting implementer summaries.
- **Read-only reviewer verification:** Build `lean/.lake/build/` (and any downloaded test caches) in a writable workspace before spawning read-only reviewers that execute commands.
  If a read-only reviewer hits errors due to a read-only workspace (or to avoid writing caches, bytecode, or rendered HTML into the repository tree),
  have it use:
  - `PYTHONDONTWRITEBYTECODE=1` (or `-B` for `python`),
  - `--no-incremental --cache-dir=/dev/null` for `mypy` (keeping `MYPYPATH` pointing to the patched Bikeshed checkout when needed),
  - `--no-build` for `lake`, and
  - an output path inside `${TMPDIR:-/tmp}` (or `/dev/null`) for `bikeshed`.
