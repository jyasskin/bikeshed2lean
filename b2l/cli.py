"""CLI entrypoint (`bikeshed2lean`) for the Bikeshed (`.bs`) -> Lean 4 compiler."""

from __future__ import annotations

import argparse
import importlib
import importlib.machinery
import importlib.util
from pathlib import Path
import sys


class BikeshedResolutionError(RuntimeError):
    """Raised when a patched `bikeshed` package (providing `bikeshed.lean`) cannot be resolved."""


def _spec_has_lean(spec: importlib.machinery.ModuleSpec | None) -> bool:
    if spec is None or not spec.submodule_search_locations:
        return False
    return any((Path(location) / "lean.py").is_file() for location in spec.submodule_search_locations)


def _resolve_bikeshed(
    bikeshed_dir: Path | None,
    *,
    package_root: Path | None = None,
) -> None:
    """Ensure a patched `bikeshed` package (with `bikeshed.lean`) is importable.

    Resolution order:
    1. If `--bikeshed-dir` is explicitly provided, validate it and prepend it to `sys.path`.
    2. Otherwise inspect `importlib.util.find_spec("bikeshed")` before importing:
       - If the active environment already provides patched `bikeshed`, do not mutate `sys.path`.
       - Else if `bikeshed` is not installed (`spec is None`) and a sibling `../bikeshed/bikeshed/lean.py`
         exists relative to the package root, prepend `../bikeshed` as an uninstalled-checkout fallback.
       - Otherwise raise `BikeshedResolutionError` with clear installation instructions.
    """
    if bikeshed_dir is not None:
        resolved = bikeshed_dir.resolve()
        if not (resolved / "bikeshed" / "lean.py").is_file():
            raise BikeshedResolutionError(
                f"--bikeshed-dir '{resolved}' does not contain a patched `bikeshed` package "
                "(expected 'bikeshed/lean.py')."
            )
        resolved_str = str(resolved)
        if resolved_str in sys.path:
            if sys.path[0] != resolved_str:
                sys.path.remove(resolved_str)
                sys.path.insert(0, resolved_str)
        else:
            sys.path.insert(0, resolved_str)
        importlib.invalidate_caches()
        return

    spec = importlib.util.find_spec("bikeshed")
    if _spec_has_lean(spec):
        return

    if spec is None:
        root = (package_root or Path(__file__).resolve().parent.parent).resolve()
        sibling = (root.parent / "bikeshed").resolve()
        if (sibling / "bikeshed" / "lean.py").is_file():
            sibling_str = str(sibling)
            if sibling_str not in sys.path:
                sys.path.insert(0, sibling_str)
                importlib.invalidate_caches()
            return
        raise BikeshedResolutionError(
            "Could not find a patched `bikeshed` package (with `bikeshed.lean`).\n"
            "Install a patched Bikeshed checkout and `bikeshed2lean` into a virtual environment:\n"
            "  pip install -e /path/to/patched-bikeshed -e .\n"
            "Or pass `--bikeshed-dir <path>` pointing to the patched Bikeshed checkout."
        )

    found_location = spec.origin or (
        next(iter(spec.submodule_search_locations), "<unknown>") if spec.submodule_search_locations else "<unknown>"
    )
    raise BikeshedResolutionError(
        f"The active Python environment provides an unpatched `bikeshed` without `bikeshed.lean` ({found_location}).\n"
        "Install a patched Bikeshed checkout and `bikeshed2lean` into your virtual environment:\n"
        "  pip install -e /path/to/patched-bikeshed -e .\n"
        "Or pass `--bikeshed-dir <path>` pointing to the patched Bikeshed checkout."
    )


def _parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        prog="bikeshed2lean",
        description="Compile opted-in Bikeshed (.bs) specifications to total Lean 4 and JSON symbol manifests.",
    )
    parser.add_argument("--input", required=True, type=Path, help="Path to input .bs specification.")
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help="Path to output Generated.lean file (defaults to <Lean-Root>/<Lean-Namespace>/Generated.lean relative to --input).",
    )
    parser.add_argument(
        "--manifest-out",
        type=Path,
        default=None,
        help="Path to write the per-spec JSON symbol manifest (defaults to <Lean-Root>/<Shortname>.lean-manifest.json when --output is omitted).",
    )
    parser.add_argument(
        "--challenge-out",
        type=Path,
        default=None,
        help="Path to write Challenge.lean (when --output is omitted, defaults to <Lean-Root>/<Lean-Namespace>/Challenge.lean if the spec has opted-in theorems or the file already exists).",
    )
    parser.add_argument(
        "--comparator-out",
        type=Path,
        default=None,
        help="Path to write comparator.json (when --output is omitted, defaults to <Lean-Root>/comparator.json if the spec has opted-in theorems or the file already exists).",
    )
    parser.add_argument(
        "--import-manifest",
        action="append",
        type=Path,
        default=[],
        help="Path to an upstream or hand-authored external JSON symbol manifest (repeatable; Lake package manifests are also discovered automatically).",
    )
    parser.add_argument(
        "--lakefile",
        type=Path,
        default=None,
        help="Optional path to lakefile.toml for managed `# BEGIN/END bikeshed2lean-deps` sync and Lake manifest discovery (auto-detects `<output>/../../lakefile.toml` or `<Lean-Root>/lakefile.toml` if present).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Check mode: print unified diff and exit 1 if output or manifest differs.",
    )
    parser.add_argument(
        "--bikeshed-dir",
        type=Path,
        default=None,
        help="Optional path to a local patched Bikeshed checkout (overrides active environment).",
    )
    parser.add_argument(
        "--text-macro",
        action="append",
        default=[],
        help="Extra Bikeshed Text Macro as 'KEY VALUE' or 'KEY=VALUE' (repeatable).",
    )
    return parser.parse_args(argv)


def _parse_text_macros(raw_macros: list[str]) -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    for item in raw_macros:
        s = item.strip()
        if not s:
            continue
        if "=" in s and (" " not in s or s.index("=") < s.index(" ")):
            k, v = s.split("=", 1)
        elif " " in s:
            k, v = s.split(None, 1)
        else:
            k, v = s, ""
        out.append((k.strip(), v.strip()))
    return out


def main(argv: list[str] | None = None) -> int:
    args = _parse_args(argv)
    try:
        _resolve_bikeshed(args.bikeshed_dir)
    except BikeshedResolutionError as e:
        print(f"Error: {e}", file=sys.stderr)
        return 1

    from .compiler import SpecCompiler, write_or_check
    from .dom import CompileError
    from .lake import resolve_lakefile_path

    if args.lakefile is not None and not args.lakefile.resolve().is_file():
        print(f"Error: --lakefile '{args.lakefile}' does not exist.", file=sys.stderr)
        return 1

    resolved_output = args.output.resolve() if args.output is not None else None
    lakefile_path = resolve_lakefile_path(resolved_output, args.lakefile)

    try:
        compiler = SpecCompiler(
            source_path=args.input.resolve(),
            import_manifests=[path.resolve() for path in args.import_manifest],
            extra_text_macros=_parse_text_macros(args.text_macro),
            output_path=resolved_output,
            lakefile_path=lakefile_path,
        )
        try:
            default_paths = compiler.default_output_paths() if args.output is None else None
            lean_code, manifest = compiler.compile()
            if default_paths is not None:
                default_out, default_manifest, default_challenge, default_comparator = default_paths
                output_path = default_out
                manifest_out = args.manifest_out if args.manifest_out is not None else default_manifest
                has_theorems = bool(compiler.compiled_theorems)
                challenge_out = (
                    args.challenge_out
                    if args.challenge_out is not None
                    else (default_challenge if (has_theorems or default_challenge.exists()) else None)
                )
                comparator_out = (
                    args.comparator_out
                    if args.comparator_out is not None
                    else (default_comparator if (has_theorems or default_comparator.exists()) else None)
                )
            else:
                assert args.output is not None
                output_path = args.output
                manifest_out = args.manifest_out
                challenge_out = args.challenge_out
                comparator_out = args.comparator_out
            challenge_lean = compiler.render_challenge() if challenge_out is not None else None
            comparator_config = compiler.build_comparator() if comparator_out is not None else None
        finally:
            compiler.close()
        return write_or_check(
            lean_code,
            manifest,
            output_path=output_path,
            manifest_out=manifest_out,
            check=args.check,
            challenge_out=challenge_out,
            challenge_lean=challenge_lean,
            comparator_out=comparator_out,
            comparator_config=comparator_config,
            lakefile_path=compiler.lakefile_path,
            lakefile_explicit=(args.lakefile is not None),
            lean_imports=compiler.lean_imports,
            source_name=compiler.source_name,
        )
    except CompileError as e:
        print(f"CompileError: {e}", file=sys.stderr)
        return 1
