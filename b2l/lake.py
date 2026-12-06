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
        cand = output_path.resolve().parent.parent / "lakefile.toml"
        if cand.is_file():
            return cand
    if lean_root_dir is not None:
        cand = lean_root_dir.resolve() / "lakefile.toml"
        if cand.is_file():
            return cand
    return None


def _unique_lake_deps(
    lean_imports: Sequence[LeanImport],
    *,
    source_name: str,
) -> list[tuple[str, LeanImport]]:
    """Deduplicate `LeanImport` entries by top-level Lake package name, rejecting conflicting coordinates."""
    seen: dict[str, LeanImport] = {}
    ordered: list[tuple[str, LeanImport]] = []
    for imp in lean_imports:
        pkg = imp.module.split(".", 1)[0]
        prev = seen.get(pkg)
        if prev is None:
            seen[pkg] = imp
            ordered.append((pkg, imp))
        elif (prev.git, prev.rev, prev.subDir) != (imp.git, imp.rev, imp.subDir):
            raise CompileError(
                f"Conflicting Lean-Import declarations for package '{pkg}': "
                f"({prev.git!r}, rev={prev.rev!r}, subDir={prev.subDir!r}) vs "
                f"({imp.git!r}, rev={imp.rev!r}, subDir={imp.subDir!r}).",
                source=source_name,
            )
    return ordered


def render_deps_block(
    lean_imports: Sequence[LeanImport],
    *,
    source_name: str,
) -> str:
    """Render the managed `# BEGIN bikeshed2lean-deps` ... `# END bikeshed2lean-deps` TOML block."""
    deps = _unique_lake_deps(lean_imports, source_name=source_name)
    lines: list[str] = [BEGIN_DEPS_MARKER]
    for idx, (pkg, imp) in enumerate(deps):
        if idx > 0:
            lines.append("")
        lines.append("[[require]]")
        lines.append(f"name = {json.dumps(pkg)}")
        lines.append(f"git = {json.dumps(imp.git)}")
        if imp.rev is not None:
            lines.append(f"rev = {json.dumps(imp.rev)}")
        if imp.subDir is not None:
            lines.append(f"subDir = {json.dumps(imp.subDir)}")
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
    begin_idxs = [i for i, ln in enumerate(lines) if ln.strip() == BEGIN_DEPS_MARKER]
    end_idxs = [i for i, ln in enumerate(lines) if ln.strip() == END_DEPS_MARKER]

    if len(begin_idxs) > 1 or len(end_idxs) > 1:
        raise CompileError(
            f"Duplicate '{BEGIN_DEPS_MARKER}' / '{END_DEPS_MARKER}' markers in '{lakefile_path}'.",
            source=source_name,
        )
    if bool(begin_idxs) != bool(end_idxs):
        raise CompileError(
            f"Unmatched '{BEGIN_DEPS_MARKER}' / '{END_DEPS_MARKER}' marker in '{lakefile_path}'.",
            source=source_name,
        )
    if begin_idxs and end_idxs and end_idxs[0] < begin_idxs[0]:
        raise CompileError(
            f"'{END_DEPS_MARKER}' appears before '{BEGIN_DEPS_MARKER}' in '{lakefile_path}'.",
            source=source_name,
        )

    if not begin_idxs:
        if not lean_imports:
            return existing_text, False
        block_lines = render_deps_block(lean_imports, source_name=source_name).splitlines()
        insert_at = next(
            (i for i, ln in enumerate(lines) if ln.strip() in ("[[lean_lib]]", "[[lean_exe]]")),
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
    new_lines = lines[: begin_idxs[0]] + block_lines + lines[end_idxs[0] + 1 :]
    trailing_nl = "\n" if existing_text.endswith("\n") or not existing_text else ""
    return "\n".join(new_lines) + trailing_nl, False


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
        raw_pkgs = manifest_obj.get("packages")
        if isinstance(raw_pkgs, list) and raw_pkgs:
            manifest_has_packages = True
            for item in raw_pkgs:
                if isinstance(item, dict) and isinstance(item.get("name"), str):
                    entries[str(item["name"])] = {str(k): v for k, v in item.items()}

    overridden: set[str] = set()
    if overrides_obj is not None:
        raw_ov = overrides_obj.get("packages")
        if isinstance(raw_ov, list):
            for item in raw_ov:
                if isinstance(item, dict) and isinstance(item.get("name"), str):
                    nm = str(item["name"])
                    entries[nm] = {str(k): v for k, v in item.items()}
                    overridden.add(nm)

    return packages_dir, entries, overridden, manifest_has_packages


def _norm_git_url(url: str) -> str:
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

    for pkg, imp in _unique_lake_deps(lean_imports, source_name=source_name):
        entry = entries.get(pkg)
        matched_key = pkg
        if entry is None and pkg.lower() in entries_lower:
            matched_key, entry = entries_lower[pkg.lower()]
        if entry is None:
            if manifest_has_packages:
                warnings.append(
                    f"Warning: '{pkg}' from Lean-Import is missing from '{lake_dir / 'lake-manifest.json'}' "
                    "and '.lake/package-overrides.json'."
                )
            continue
        if matched_key in overridden:
            if entry.get("type") == "path" and isinstance(entry.get("dir"), str):
                ov_dir = (lake_dir / str(entry["dir"])).resolve()
                if not ov_dir.is_dir():
                    warnings.append(
                        f"Warning: local package override for '{pkg}' points to missing directory '{ov_dir}'."
                    )
            continue
        if entry.get("type") == "git":
            m_url = str(entry.get("url") or "")
            raw_sub = entry.get("subDir")
            m_sub = str(raw_sub) if isinstance(raw_sub, str) and raw_sub else None
            if m_url and _norm_git_url(m_url) != _norm_git_url(imp.git):
                warnings.append(
                    f"Warning: lake-manifest.json URL for '{pkg}' ({m_url!r}) differs from Lean-Import ({imp.git!r}); "
                    "run 'lake update' to refresh."
                )
            if m_sub != imp.subDir:
                warnings.append(
                    f"Warning: lake-manifest.json subDir for '{pkg}' ({m_sub!r}) differs from Lean-Import ({imp.subDir!r}); "
                    "run 'lake update' to refresh."
                )
    return warnings


def _read_lakefile_package_name(pkg_dir: Path) -> str | None:
    lf = pkg_dir / "lakefile.toml"
    if not lf.is_file():
        return None
    try:
        data = tomllib.loads(lf.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError):
        return None
    nm = data.get("name")
    return str(nm) if isinstance(nm, str) and nm else None


def _manifest_matches_wanted(
    manifest_path: Path,
    pkg_dir_name: str | None,
    wanted_pkgs: set[str],
) -> bool:
    wanted_lower = {w.lower() for w in wanted_pkgs}
    if pkg_dir_name is not None and (pkg_dir_name in wanted_pkgs or pkg_dir_name.lower() in wanted_lower):
        return True
    obj = _load_json_object(manifest_path)
    if obj is None:
        return False
    for key in ("namespace", "module"):
        val = obj.get(key)
        if isinstance(val, str) and val:
            top = val.split(".", 1)[0]
            if top in wanted_pkgs or top.lower() in wanted_lower:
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

    wanted_pkgs = {imp.module.split(".", 1)[0] for imp in lean_imports}
    wanted_lower = {w.lower() for w in wanted_pkgs}
    current_pkg_dir: Path | None = None
    if lakefile_path is not None:
        current_pkg_dir = lakefile_path.resolve().parent
    elif output_path is not None:
        current_pkg_dir = output_path.resolve().parent.parent

    cand_dirs: list[Path] = []
    seen_dirs: set[Path] = set()

    def add_dir(d: Path) -> None:
        try:
            rd = d.resolve()
        except OSError:
            return
        if rd == current_pkg_dir or rd in seen_dirs or not rd.is_dir():
            return
        seen_dirs.add(rd)
        cand_dirs.append(rd)

    # 1. Resolved package directories from `LEAN_SRC_PATH` (set by `lake --dir <root> env ...`).
    active_env = env if env is not None else os.environ
    raw_src_path = active_env.get("LEAN_SRC_PATH", "")
    if raw_src_path:
        for entry_s in raw_src_path.split(os.pathsep):
            if entry_s.strip():
                add_dir(Path(entry_s))

    # 2. Fallback / complement: resolve from `lake-manifest.json` + `.lake/package-overrides.json`.
    if lakefile_path is not None:
        lake_dir = lakefile_path.resolve().parent
        packages_dir, entries, _, _ = _merged_lake_package_entries(lake_dir)
        entries_lower = {k.lower(): v for k, v in entries.items()}
        for pkg in wanted_pkgs:
            entry = entries.get(pkg) or entries_lower.get(pkg.lower())
            if entry is None:
                continue
            etype = entry.get("type")
            if etype == "path" and isinstance(entry.get("dir"), str):
                # Verified empirically on Lake v5.0.0: `"dir"` resolves relative to the project dir (`lake_dir`).
                add_dir(lake_dir / str(entry["dir"]))
            elif etype == "git" and isinstance(entry.get("name"), str):
                pkg_root = lake_dir / packages_dir / str(entry["name"])
                sub = entry.get("subDir")
                if isinstance(sub, str) and sub and sub != ".":
                    pkg_root = pkg_root / sub
                add_dir(pkg_root)

    found: list[Path] = []
    seen_manifests: set[Path] = set()
    for pkg_dir in cand_dirs:
        manifests = sorted(pkg_dir.glob("*.lean-manifest.json"))
        if not manifests:
            continue
        pkg_name = _read_lakefile_package_name(pkg_dir)
        for mpath in manifests:
            rm = mpath.resolve()
            if rm in seen_manifests:
                continue
            if _manifest_matches_wanted(rm, pkg_name, wanted_pkgs):
                seen_manifests.add(rm)
                found.append(rm)
            elif pkg_dir.name.lower() in wanted_lower:
                seen_manifests.add(rm)
                found.append(rm)
    return found
