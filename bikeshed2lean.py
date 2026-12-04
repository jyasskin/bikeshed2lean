#!/usr/bin/env python3
"""Executable wrapper invoking `b2l.cli:main`."""

from __future__ import annotations

import importlib.util
from pathlib import Path
import sys

if importlib.util.find_spec("b2l") is None:
    _HERE = str(Path(__file__).resolve().parent)
    if _HERE not in sys.path:
        sys.path.insert(0, _HERE)

from b2l.cli import main  # noqa: E402

if __name__ == "__main__":
    raise SystemExit(main())
