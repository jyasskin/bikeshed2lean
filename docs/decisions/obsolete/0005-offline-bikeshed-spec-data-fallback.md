# 5. Offline Bikeshed spec-data boilerplate fallback

Date: 2026-12-03

## Context

In a clean checkout of Bikeshed (`bikeshed2lean/bikeshed/`) where `bikeshed update` has not run, only `bikeshed/spec-data/readonly/` exists on disk.
While `DataFileRequester.fetch()` falls back to `self.fallback` (`readonly`), `retrieveBoilerplateFile()` in `bikeshed/retrieve.py` calls `dataFile.path("boilerplate", ...)` directly without walking `self.fallback`.
As a result, offline `bikeshed spec` builds fail immediately on missing boilerplate files even though valid fallback files exist in `spec-data/readonly/boilerplate/`.

## Considered Options

- **Mutate or copy into `bikeshed/spec-data/`**: Breaks clean checkout reproducibility and risks modifying or conflicting with Bikeshed's golden test snapshots in `spec-data/readonly/`.
- **Force `fileType="readonly"` unconditionally**: Ignores updated `spec-data/` files on developer machines that have run `bikeshed update`.
- **Walk the `DataFileRequester` fallback chain in `retrieveBoilerplateFile()` and honor optional `BIKESHED_DATA_DIR`**: Checks `dataFile` first (`latest`, or `BIKESHED_DATA_DIR` if explicitly configured) and falls back to `dataFile.fallback` (`readonly`) when a boilerplate file is absent, leaving `spec-data/readonly/` untouched.

## Decision

We update `retrieveBoilerplateFile()` in `bikeshed/retrieve.py` to walk `dataFile` through its `fallback` chain and honor an optional `BIKESHED_DATA_DIR` environment variable when set.
We leave `spec-data/readonly/` completely unmodified.

## Consequences

Existing Bikeshed golden tests remain intact.
Offline builds against `spec-data/readonly/` succeed without network access; specifications whose metadata omits legacy macros still present in `readonly/` boilerplate (such as `[TWITTER]` in `org-whatwg/computed-metadata.include`) can supply `--md-Text-Macro` on the command line or point `BIKESHED_DATA_DIR` at an updated `spec-data` directory.
