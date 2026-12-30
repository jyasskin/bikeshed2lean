# Architecture Decision Records

This directory holds living Architecture Decision Records (ADRs) for `bikeshed2lean` and its Bikeshed integration.
Active decisions live directly in this directory; unapproved proposals belong in `draft/`, and retired records belong in `obsolete/`.

## Active Decisions

- [0001 — Record architecture decisions](0001-record-architecture-decisions.md)
- [0002 — First-class Bikeshed `lean-*` syntax and `data-lean-*` HTML emission](0002-bikeshed-lean-syntax-and-data-lean-emission.md)
- [0003 — Per-spec JSON symbol manifests and cross-spec anchor resolution](0003-cross-spec-symbol-manifest-and-resolution.md)
- [0004 — Polymorphic parser and state-machine dialect in `Bikeshed2Lean`](0004-polymorphic-state-machine-and-parser-dialect.md)
- [0006 — Lean representations of WHATWG code points, strings, and byte sequences](0006-whatwg-code-point-and-byte-sequence-representation.md)
- [0008 — Proof-carrying refinement structures and Assert preconditions](0008-proof-carrying-refinement-types.md)
- [0009 — Prose sum types, `.invariant` blocks, and fail-closed `Assert:` proofs](0009-prose-sum-types-invariants-and-assert-proofs.md)
- [0010 — Lean `module` migration and 5-layer specification package layout](0010-lean-module-five-layer-package-layout.md)
- [0011 — Git-based `Lean-Import`, `Lean-Root`, managed `lakefile.toml`, and Lake manifest discovery](0011-git-lean-imports-managed-lakefile-and-manifest-discovery.md)
- [0012 — Value identity (`ValueIdentity`), structural equality (`BEq`), and future `Store` monad](0012-value-identity-equality-and-future-store-monad.md)
- [0013 — Lean-side proof discharge (`Bikeshed2Lean.Tactics`), `@[b2l_*]` attributes, and `autoParam` preconditions](0013-lean-side-proof-discharge-and-autoparam.md)

## Obsolete Decisions

- [0005 — Offline Bikeshed spec-data boilerplate fallback](obsolete/0005-offline-bikeshed-spec-data-fallback.md)
- [0007 — Sum-type variant predicates and return wrappers](obsolete/0007-sum-type-variant-predicates-and-return-wrappers.md)
