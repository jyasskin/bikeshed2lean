"""Lake integration: managed `lakefile.toml` dependency blocks, manifest coherence checks, and automatic manifest discovery."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
import json
import os
from pathlib import Path
import tomllib

from bikeshed.metadata.parsers import LeanImport

from .dom import CompileError

BEGIN_DEPS_MARKER = "# BEGIN bikeshed2lean-deps"
END_DEPS_MARKER = "# END bikeshed2lean-deps"


def resolve_lakefile_path(
    output_path: Path | None,
    explicit_lakefile: Path | None,
    *,
    lean_root_dir: Path | None = None,
) -> Path | None:
    """Resolve `lakefile.toml` from explicit `--lakefile`, `<output>/../../lakefile.toml`, or `<lean_root_dir>/lakefile.toml`."""
    if explicit_lakefile is not None:
        return explicit_lakefile.resolve()
    if output_path is not None:
        candidate = output_path.resolve().parent.parent / "lakefile.toml"
        if candidate.is_file():
            return candidate
    if lean_root_dir is not None:
        candidate = lean_root_dir.resolve() / "lakefile.toml"
        if candidate.is_file():
            return candidate
    return None


def _unique_lake_deps(
    lean_imports: Sequence[LeanImport],
    *,
    source_name: str,
) -> list[tuple[str, LeanImport]]:
    """Deduplicate `LeanImport` entries by top-level Lake package name, rejecting conflicting coordinates."""
    seen: dict[str, LeanImport] = {}
    ordered: list[tuple[str, LeanImport]] = []
    for lean_import in lean_imports:
        package = lean_import.module.split(".", 1)[0]
        previous = seen.get(package)
        if previous is None:
            seen[package] = lean_import
            ordered.append((package, lean_import))
        elif (previous.git, previous.rev, previous.subDir) != (lean_import.git, lean_import.rev, lean_import.subDir):
            raise CompileError(
                f"Conflicting Lean-Import declarations for package '{package}': "
                f"({previous.git!r}, rev={previous.rev!r}, subDir={previous.subDir!r}) vs "
                f"({lean_import.git!r}, rev={lean_import.rev!r}, subDir={lean_import.subDir!r}).",
                source=source_name,
            )
    return ordered


def render_deps_block(
    lean_imports: Sequence[LeanImport],
    *,
    source_name: str,
) -> str:
    """Render the managed `# BEGIN bikeshed2lean-deps` ... `# END bikeshed2lean-deps` TOML block."""
    dependencies = _unique_lake_deps(lean_imports, source_name=source_name)
    lines: list[str] = [BEGIN_DEPS_MARKER]
    for idx, (package, lean_import) in enumerate(dependencies):
        if idx > 0:
            lines.append("")
        lines.append("[[require]]")
        lines.append(f"name = {json.dumps(package)}")
        lines.append(f"git = {json.dumps(lean_import.git)}")
        if lean_import.rev is not None:
            lines.append(f"rev = {json.dumps(lean_import.rev)}")
        if lean_import.subDir is not None:
            lines.append(f"subDir = {json.dumps(lean_import.subDir)}")
    lines.append(END_DEPS_MARKER)
    return "\n".join(lines)


def update_lakefile_text(
    existing_text: str,
    lean_imports: Sequence[LeanImport],
    *,
    lakefile_path: Path,
    source_name: str,
) -> tuple[str, bool]:
    """Update the managed dependency block in `lakefile.toml`.

    Returns `(updated_text, missing_block)` where `missing_block` is True when
    `lean_imports` is non-empty and the existing file lacked the managed markers.
    """
    lines = existing_text.splitlines()
    begin_indices = [i for i, line in enumerate(lines) if line.strip() == BEGIN_DEPS_MARKER]
    end_indices = [i for i, line in enumerate(lines) if line.strip() == END_DEPS_MARKER]

    if len(begin_indices) > 1 or len(end_indices) > 1:
        raise CompileError(
            f"Duplicate '{BEGIN_DEPS_MARKER}' / '{END_DEPS_MARKER}' markers in '{lakefile_path}'.",
            source=source_name,
        )
    if bool(begin_indices) != bool(end_indices):
        raise CompileError(
            f"Unmatched '{BEGIN_DEPS_MARKER}' / '{END_DEPS_MARKER}' marker in '{lakefile_path}'.",
            source=source_name,
        )
    if begin_indices and end_indices and end_indices[0] < begin_indices[0]:
        raise CompileError(
            f"'{END_DEPS_MARKER}' appears before '{BEGIN_DEPS_MARKER}' in '{lakefile_path}'.",
            source=source_name,
        )

    if not begin_indices:
        if not lean_imports:
            return existing_text, False
        block_lines = render_deps_block(lean_imports, source_name=source_name).splitlines()
        insert_at = next(
            (i for i, line in enumerate(lines) if line.strip() in ("[[lean_lib]]", "[[lean_exe]]")),
            len(lines),
        )
        before = lines[:insert_at]
        after = lines[insert_at:]
        while before and before[-1] == "":
            before.pop()
        while after and after[0] == "":
            after.pop(0)
        new_lines: list[str] = []
        if before:
            new_lines.extend(before)
            new_lines.append("")
        new_lines.extend(block_lines)
        if after:
            new_lines.append("")
            new_lines.extend(after)
        return "\n".join(new_lines) + "\n", True

    block_lines = render_deps_block(lean_imports, source_name=source_name).splitlines()
    new_lines = lines[: begin_indices[0]] + block_lines + lines[end_indices[0] + 1 :]
    trailing_newline = "\n" if existing_text.endswith("\n") or not existing_text else ""
    return "\n".join(new_lines) + trailing_newline, False


def _load_json_object(path: Path) -> dict[str, object] | None:
    if not path.is_file():
        return None
    try:
        raw: object = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None
    if not isinstance(raw, dict):
        return None
    return {str(k): v for k, v in raw.items()}


def _merged_lake_package_entries(
    lake_dir: Path,
) -> tuple[str, dict[str, dict[str, object]], set[str], bool]:
    """Read `lake-manifest.json` and `.lake/package-overrides.json`, returning
    `(packages_dir, entries_by_name, overridden_names, manifest_has_packages)`."""
    manifest_obj = _load_json_object(lake_dir / "lake-manifest.json")
    overrides_obj = _load_json_object(lake_dir / ".lake" / "package-overrides.json")

    packages_dir = ".lake/packages"
    if manifest_obj is not None and isinstance(manifest_obj.get("packagesDir"), str):
        packages_dir = str(manifest_obj["packagesDir"])
    elif overrides_obj is not None and isinstance(overrides_obj.get("packagesDir"), str):
        packages_dir = str(overrides_obj["packagesDir"])

    entries: dict[str, dict[str, object]] = {}
    manifest_has_packages = False
    if manifest_obj is not None:
        raw_packages = manifest_obj.get("packages")
        if isinstance(raw_packages, list) and raw_packages:
            manifest_has_packages = True
            for item in raw_packages:
                if isinstance(item, dict) and isinstance(item.get("name"), str):
                    entries[str(item["name"])] = {str(k): v for k, v in item.items()}

    overridden: set[str] = set()
    if overrides_obj is not None:
        raw_overrides = overrides_obj.get("packages")
        if isinstance(raw_overrides, list):
            for item in raw_overrides:
                if isinstance(item, dict) and isinstance(item.get("name"), str):
                    name = str(item["name"])
                    entries[name] = {str(k): v for k, v in item.items()}
                    overridden.add(name)

    return packages_dir, entries, overridden, manifest_has_packages


def _normalize_git_url(url: str) -> str:
    s = url.strip().rstrip("/")
    if s.endswith(".git"):
        s = s[:-4]
    return s


def check_lake_manifest_coherence(
    lakefile_path: Path,
    lean_imports: Sequence[LeanImport],
    *,
    source_name: str,
) -> list[str]:
    """Return non-fatal warnings if `lake-manifest.json` / `.lake/package-overrides.json` drift from `Lean-Import`."""
    if not lean_imports:
        return []
    lake_dir = lakefile_path.resolve().parent
    if not (lake_dir / "lake-manifest.json").is_file() and not (lake_dir / ".lake" / "package-overrides.json").is_file():
        return []

    _, entries, overridden, manifest_has_packages = _merged_lake_package_entries(lake_dir)
    entries_lower = {k.lower(): (k, v) for k, v in entries.items()}
    warnings: list[str] = []

    for package, lean_import in _unique_lake_deps(lean_imports, source_name=source_name):
        entry = entries.get(package)
        matched_key = package
        if entry is None and package.lower() in entries_lower:
            matched_key, entry = entries_lower[package.lower()]
        if entry is None:
            if manifest_has_packages:
                warnings.append(
                    f"Warning: '{package}' from Lean-Import is missing from '{lake_dir / 'lake-manifest.json'}' "
                    "and '.lake/package-overrides.json'."
                )
            continue
        if matched_key in overridden:
            if entry.get("type") == "path" and isinstance(entry.get("dir"), str):
                override_dir = (lake_dir / str(entry["dir"])).resolve()
                if not override_dir.is_dir():
                    warnings.append(
                        f"Warning: local package override for '{package}' points to missing directory '{override_dir}'."
                    )
            continue
        if entry.get("type") == "git":
            manifest_url = str(entry.get("url") or "")
            raw_sub_dir = entry.get("subDir")
            manifest_sub_dir = str(raw_sub_dir) if isinstance(raw_sub_dir, str) and raw_sub_dir else None
            if manifest_url and _normalize_git_url(manifest_url) != _normalize_git_url(lean_import.git):
                warnings.append(
                    f"Warning: lake-manifest.json URL for '{package}' ({manifest_url!r}) differs from Lean-Import ({lean_import.git!r}); "
                    "run 'lake update' to refresh."
                )
            if manifest_sub_dir != lean_import.subDir:
                warnings.append(
                    f"Warning: lake-manifest.json subDir for '{package}' ({manifest_sub_dir!r}) differs from Lean-Import ({lean_import.subDir!r}); "
                    "run 'lake update' to refresh."
                )
    return warnings


def _read_lakefile_package_name(package_dir: Path) -> str | None:
    lakefile = package_dir / "lakefile.toml"
    if not lakefile.is_file():
        return None
    try:
        data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError):
        return None
    name = data.get("name")
    return str(name) if isinstance(name, str) and name else None


def _manifest_matches_wanted(
    manifest_path: Path,
    package_dir_name: str | None,
    wanted_packages: set[str],
) -> bool:
    wanted_lower = {wanted.lower() for wanted in wanted_packages}
    if package_dir_name is not None and (package_dir_name in wanted_packages or package_dir_name.lower() in wanted_lower):
        return True
    manifest_obj = _load_json_object(manifest_path)
    if manifest_obj is None:
        return False
    for key in ("namespace", "module"):
        val = manifest_obj.get(key)
        if isinstance(val, str) and val:
            top_level = val.split(".", 1)[0]
            if top_level in wanted_packages or top_level.lower() in wanted_lower:
                return True
    return False


def discover_lake_manifests(
    lean_imports: Sequence[LeanImport],
    *,
    lakefile_path: Path | None,
    output_path: Path | None,
    env: Mapping[str, str] | None = None,
) -> list[Path]:
    """Discover upstream `*.lean-manifest.json` files for `Lean-Import` packages via `LEAN_SRC_PATH`
    or `lake-manifest.json` + `.lake/package-overrides.json`."""
    if not lean_imports:
        return []

    wanted_packages = {lean_import.module.split(".", 1)[0] for lean_import in lean_imports}
    wanted_lower = {wanted.lower() for wanted in wanted_packages}
    current_package_dir: Path | None = None
    if lakefile_path is not None:
        current_package_dir = lakefile_path.resolve().parent
    elif output_path is not None:
        current_package_dir = output_path.resolve().parent.parent

    candidate_dirs: list[Path] = []
    seen_dirs: set[Path] = set()

    def add_dir(directory: Path) -> None:
        try:
            resolved_dir = directory.resolve()
        except OSError:
            return
        if resolved_dir == current_package_dir or resolved_dir in seen_dirs or not resolved_dir.is_dir():
            return
        seen_dirs.add(resolved_dir)
        candidate_dirs.append(resolved_dir)

    # 1. Resolved package directories from `LEAN_SRC_PATH` (set by `lake --dir <root> env ...`).
    active_env = env if env is not None else os.environ
    raw_src_path = active_env.get("LEAN_SRC_PATH", "")
    if raw_src_path:
        for entry_str in raw_src_path.split(os.pathsep):
            if entry_str.strip():
                add_dir(Path(entry_str))

    # 2. Fallback / complement: resolve from `lake-manifest.json` + `.lake/package-overrides.json`.
    if lakefile_path is not None:
        lake_dir = lakefile_path.resolve().parent
        packages_dir, entries, _, _ = _merged_lake_package_entries(lake_dir)
        entries_lower = {k.lower(): v for k, v in entries.items()}
        for package in wanted_packages:
            entry = entries.get(package) or entries_lower.get(package.lower())
            if entry is None:
                continue
            entry_type = entry.get("type")
            if entry_type == "path" and isinstance(entry.get("dir"), str):
                # Verified empirically on Lake v5.0.0: `"dir"` resolves relative to the project dir (`lake_dir`).
                add_dir(lake_dir / str(entry["dir"]))
            elif entry_type == "git" and isinstance(entry.get("name"), str):
                package_root = lake_dir / packages_dir / str(entry["name"])
                sub_dir = entry.get("subDir")
                if isinstance(sub_dir, str) and sub_dir and sub_dir != ".":
                    package_root = package_root / sub_dir
                add_dir(package_root)

    found: list[Path] = []
    seen_manifests: set[Path] = set()
    for package_dir in candidate_dirs:
        manifests = sorted(package_dir.glob("*.lean-manifest.json"))
        if not manifests:
            continue
        package_name = _read_lakefile_package_name(package_dir)
        for manifest_path in manifests:
            resolved_manifest = manifest_path.resolve()
            if resolved_manifest in seen_manifests:
                continue
            if _manifest_matches_wanted(resolved_manifest, package_name, wanted_packages):
                seen_manifests.add(resolved_manifest)
                found.append(resolved_manifest)
            elif package_dir.name.lower() in wanted_lower:
                seen_manifests.add(resolved_manifest)
                found.append(resolved_manifest)
    return found
