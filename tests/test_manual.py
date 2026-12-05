#!/usr/bin/env python3
"""Golden manual test runner for `bikeshed2lean` (`tests/manual/<name>/<name>.bs`).

Supports both `python3 -m unittest discover -s tests` and direct CLI invocation:
  ./tests/test_manual.py [--rebase] [--filter PAT ...] [--no-lean]
"""

from __future__ import annotations

import argparse
from collections.abc import Callable
import difflib
from html.parser import HTMLParser
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any
import unittest

TESTS_DIR = Path(__file__).resolve().parent
B2L_DIR = TESTS_DIR.parent
BS_DIR = B2L_DIR.parent / "bikeshed"
LEAN_DIR = B2L_DIR / "lean"
MANUAL_DIR = TESTS_DIR / "manual"
LAKE_BIN = Path(shutil.which("lake") or (Path.home() / ".elan" / "bin" / "lake"))


def _env_has_patched_bikeshed() -> bool:
    spec = importlib.util.find_spec("bikeshed")
    return bool(
        spec is not None
        and spec.submodule_search_locations
        and any((Path(loc) / "lean.py").is_file() for loc in spec.submodule_search_locations)
    )


if not _env_has_patched_bikeshed() and str(BS_DIR) not in sys.path:
    sys.path.insert(0, str(BS_DIR))
if importlib.util.find_spec("b2l") is None and str(B2L_DIR) not in sys.path:
    sys.path.insert(0, str(B2L_DIR))

from bikeshed import lean as bs_lean  # noqa: E402
from b2l.compiler import SpecCompiler  # noqa: E402
from b2l.dom import CompileError  # noqa: E402

_LEAN_ENV_CACHE: tuple[str, str] | None = None


def _get_lean_env() -> tuple[str, str]:
    """Return cached `(lean_executable, base_lean_path)` from `lake --dir lean env`."""
    global _LEAN_ENV_CACHE
    if _LEAN_ENV_CACHE is not None:
        return _LEAN_ENV_CACHE
    res = subprocess.run(
        [str(LAKE_BIN), "--dir", str(LEAN_DIR), "env", "sh", "-c", 'printf "%s\\n%s" "$(command -v lean)" "$LEAN_PATH"'],
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    )
    lines = res.stdout.splitlines()
    if len(lines) < 2 or not lines[0].strip():
        raise RuntimeError(f"Failed to query Lean environment from lake: {res.stdout!r}\n{res.stderr}")
    _LEAN_ENV_CACHE = (lines[0].strip(), lines[1].strip())
    return _LEAN_ENV_CACHE


def discover_manual_tests(filters: list[str] | None = None) -> list[Path]:
    """Return sorted `<name>.bs` files under `tests/manual/<name>/` (ignoring `*-files/` and `imports/`)."""
    if not MANUAL_DIR.is_dir():
        return []
    found: list[Path] = []
    for entry in sorted(MANUAL_DIR.iterdir()):
        if not entry.is_dir():
            continue
        if entry.name == "imports" or entry.name.endswith("-files"):
            continue
        bs_path = entry / f"{entry.name}.bs"
        if not bs_path.is_file():
            continue
        if filters:
            low_name = entry.name.lower()
            if not any(f.lower() in low_name for f in filters):
                continue
        found.append(bs_path)
    return found


def _topo_sort_support_modules(files_dir: Path, lean_files: list[Path]) -> list[Path]:
    """Order `<name>-files/**/*.lean` modules so local `import <Mod>` dependencies compile first."""
    mod_to_path: dict[str, Path] = {}
    for p in lean_files:
        rel = p.relative_to(files_dir).with_suffix("")
        mod_name = ".".join(rel.parts)
        mod_to_path[mod_name] = p

    deps: dict[str, list[str]] = {}
    for mod_name, p in mod_to_path.items():
        text = p.read_text(encoding="utf-8")
        mod_deps: list[str] = []
        for m in re.finditer(
            r"^\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.']*)",
            text,
            flags=re.M,
        ):
            imp = m.group(1)
            if imp in mod_to_path and imp != mod_name and imp not in mod_deps:
                mod_deps.append(imp)
        deps[mod_name] = mod_deps

    ordered: list[Path] = []
    visited: set[str] = set()

    def visit(mod: str) -> None:
        if mod in visited:
            return
        visited.add(mod)
        for d in deps.get(mod, []):
            visit(d)
        ordered.append(mod_to_path[mod])

    for mod in sorted(mod_to_path):
        visit(mod)
    return ordered


def _typecheck_manual_lean(lean_code: str, *, test_dir: Path, name: str) -> None:
    """Compile any `<name>-files/*.lean` support modules and typecheck `lean_code` with `-DwarningAsError=true`."""
    lean_bin, base_lean_path = _get_lean_env()
    files_dir = test_dir / f"{name}-files"
    support_files = sorted(files_dir.rglob("*.lean")) if files_dir.is_dir() else []

    with tempfile.TemporaryDirectory(prefix=f"b2l_manual_{name}_") as tmp:
        tmp_path = Path(tmp)
        env = dict(os.environ)
        env["LEAN_PATH"] = f"{tmp_path}{os.pathsep}{base_lean_path}" if base_lean_path else str(tmp_path)

        if support_files:
            for src in _topo_sort_support_modules(files_dir, support_files):
                rel = src.relative_to(files_dir)
                olean_out = (tmp_path / rel).with_suffix(".olean")
                olean_out.parent.mkdir(parents=True, exist_ok=True)
                res = subprocess.run(
                    [lean_bin, "-DwarningAsError=true", "-R", str(files_dir), "-o", str(olean_out), str(src)],
                    capture_output=True,
                    text=True,
                    env=env,
                    timeout=120,
                )
                if res.returncode != 0:
                    raise AssertionError(
                        f"Support module {src} failed Lean typecheck (exit {res.returncode}):\n"
                        f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
                    )

        target = tmp_path / f"{name}.lean"
        target.write_text(lean_code, encoding="utf-8")
        res = subprocess.run(
            [lean_bin, "-DwarningAsError=true", str(target)],
            capture_output=True,
            text=True,
            env=env,
            timeout=120,
        )
        if res.returncode != 0:
            raise AssertionError(
                f"Manual test `{name}` failed Lean typecheck (exit {res.returncode}):\n"
                f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}\n"
                f"--- GENERATED LEAN ---\n{lean_code}"
            )


def _check_html_reflection_parity(html: str, manifest: dict[str, Any], *, name: str) -> None:
    """Assert serialized HTML reflects ONLY `PUBLIC_DATA_LEAN_ATTRS` on `<dfn>` / anonymous `<div algorithm>` and matches manifest."""
    html_by_id: dict[str, dict[str, str]] = {}
    leaks: list[str] = []

    class _Scanner(HTMLParser):
        def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
            ad = {k: ("" if v is None else v) for k, v in attrs}
            lean_keys = [
                k
                for k in ad
                if k in ("data-lean", "lean")
                or k.startswith("data-lean-")
                or k.startswith("lean-")
                or k.startswith("bs-lean")
            ]
            if not lean_keys:
                return
            is_heading_dfn = tag in ("h2", "h3", "h4", "h5", "h6") and "data-dfn-type" in ad
            is_anon_div = tag == "div" and "data-algorithm" in ad and "data-lean-name" in ad
            if tag != "dfn" and not is_heading_dfn and not is_anon_div:
                leaks.append(f"non-dfn <{tag} id={ad.get('id')!r}>: {lean_keys}")
            for k in lean_keys:
                if k not in bs_lean.PUBLIC_DATA_LEAN_ATTRS:
                    leaks.append(f"non-public attr {k!r} on <{tag} id={ad.get('id')!r}>")
            if ad.get("id"):
                html_by_id[ad["id"]] = {k: ad[k] for k in sorted(lean_keys)}

    _Scanner().feed(html)
    if leaks:
        raise AssertionError(f"Manual test `{name}` leaked internal/non-dfn HTML attrs:\n" + "\n".join(leaks))

    symbols = manifest.get("symbols") or {}
    for frag_id, sym in symbols.items():
        expected = sym.get("data_lean_attrs") or {}
        actual = html_by_id.get(frag_id, {})
        if actual != expected:
            raise AssertionError(
                f"Manual test `{name}` HTML vs manifest `data_lean_attrs` mismatch on #{frag_id}:\n"
                f"  HTML:     {actual!r}\n"
                f"  Manifest: {expected!r}"
            )
    for frag_id, actual in html_by_id.items():
        if frag_id not in symbols:
            raise AssertionError(
                f"Manual test `{name}` HTML emitted data-lean-* on #{frag_id} ({actual!r}) absent from manifest"
            )


def _format_diff(expected: str, actual: str, label: str) -> str:
    return "".join(
        difflib.unified_diff(
            expected.splitlines(keepends=True),
            actual.splitlines(keepends=True),
            fromfile=f"{label} (expected)",
            tofile=f"{label} (actual)",
        )
    )


def run_manual_test(bs_path: Path, *, rebase: bool = False, check_lean: bool = True) -> None:
    """Compile and verify (or rebase) one manual test folder."""
    test_dir = bs_path.parent
    name = test_dir.name
    lean_golden = test_dir / f"{name}.lean"
    manifest_golden = test_dir / f"{name}.lean-manifest.json"
    error_golden = test_dir / f"{name}.error.txt"

    imports_dir = test_dir / "imports"
    import_manifests = sorted(imports_dir.glob("*.lean-manifest.json")) if imports_dir.is_dir() else []

    content = bs_path.read_text(encoding="utf-8")
    source_name = f"{name}.bs"
    files_dir = test_dir / f"{name}-files"
    m_ns = re.search(r"^\s*Lean-Namespace\s*:\s*([A-Za-z_][A-Za-z0-9_.']*)\s*$", content, flags=re.M | re.I)
    ns = m_ns.group(1).strip() if m_ns else None
    include_prelude = bool(ns and (files_dir / Path(*ns.split(".")) / "Prelude.lean").is_file())
    is_negative = error_golden.exists() or (rebase and name.startswith("error-") and not lean_golden.exists())

    if is_negative:
        try:
            comp = SpecCompiler(
                content=content,
                source_name=source_name,
                import_manifests=import_manifests,
                include_prelude_module=include_prelude,
            )
            try:
                comp.compile()
            finally:
                comp.close()
        except CompileError as err:
            actual_err = f"{err}\n"
        else:
            raise AssertionError(f"Negative manual test `{name}` compiled unexpectedly without raising CompileError.")

        if rebase:
            error_golden.write_text(actual_err, encoding="utf-8")
            return
        expected_err = error_golden.read_text(encoding="utf-8")
        if actual_err != expected_err:
            raise AssertionError(f"Error mismatch for `{name}`:\n{_format_diff(expected_err, actual_err, error_golden.name)}")
        return

    comp = SpecCompiler(
        content=content,
        source_name=source_name,
        import_manifests=import_manifests,
        include_prelude_module=include_prelude,
    )
    try:
        lean_code, manifest = comp.compile()
        html = comp.loaded.spec.serialize() or ""
    finally:
        comp.close()

    manifest_text = json.dumps(manifest, indent=2, sort_keys=False) + "\n"
    _check_html_reflection_parity(html, manifest, name=name)

    if check_lean:
        _typecheck_manual_lean(lean_code, test_dir=test_dir, name=name)

    if rebase:
        lean_golden.write_text(lean_code, encoding="utf-8")
        manifest_golden.write_text(manifest_text, encoding="utf-8")
        return

    if not lean_golden.is_file():
        raise AssertionError(f"Missing golden Lean file: {lean_golden} (run with --rebase to create).")
    if not manifest_golden.is_file():
        raise AssertionError(f"Missing golden manifest file: {manifest_golden} (run with --rebase to create).")

    expected_lean = lean_golden.read_text(encoding="utf-8")
    if lean_code != expected_lean:
        raise AssertionError(f"Lean output mismatch for `{name}`:\n{_format_diff(expected_lean, lean_code, lean_golden.name)}")

    expected_manifest = manifest_golden.read_text(encoding="utf-8")
    if manifest_text != expected_manifest:
        raise AssertionError(
            f"Manifest JSON mismatch for `{name}`:\n{_format_diff(expected_manifest, manifest_text, manifest_golden.name)}"
        )


class TestManualSpecs(unittest.TestCase):
    """Dynamically populated with one test method per `tests/manual/<name>/<name>.bs` folder."""


def _register_unittest_methods() -> None:
    for bs_path in discover_manual_tests():
        name = bs_path.parent.name
        safe = re.sub(r"[^A-Za-z0-9_]", "_", name)

        def _make_test(p: Path) -> Callable[[unittest.TestCase], None]:
            def _test(self: unittest.TestCase) -> None:
                run_manual_test(p, rebase=False, check_lean=True)

            _test.__name__ = f"test_manual_{safe}"
            return _test

        setattr(TestManualSpecs, f"test_manual_{safe}", _make_test(bs_path))


_register_unittest_methods()


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Run or rebase `bikeshed2lean` golden manual tests (`tests/manual/`).")
    ap.add_argument("--rebase", action="store_true", help="Regenerate golden files for matching tests.")
    ap.add_argument("--filter", action="extend", nargs="+", default=None, metavar="PAT", help="Case-insensitive substring filter(s) on test folder names.")
    ap.add_argument("--no-lean", action="store_true", help="Skip Lean 4 typechecking (check golden diffs & HTML parity only).")
    args = ap.parse_args(argv)

    tests = discover_manual_tests(args.filter)
    if not tests:
        print("No manual tests matched.", file=sys.stderr)
        return 1

    failures = 0
    for bs_path in tests:
        name = bs_path.parent.name
        try:
            run_manual_test(bs_path, rebase=args.rebase, check_lean=not args.no_lean)
            verb = "REBASED" if args.rebase else "PASS"
            print(f"  {verb}: {name}")
        except AssertionError as e:
            failures += 1
            print(f"  FAIL: {name}\n{e}\n", file=sys.stderr)
        except Exception as e:
            failures += 1
            print(f"  ERROR: {name}\n{type(e).__name__}: {e}\n", file=sys.stderr)

    print(f"Manual tests: {len(tests) - failures}/{len(tests)} passed.")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
