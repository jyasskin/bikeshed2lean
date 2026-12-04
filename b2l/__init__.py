"""Generic, spec-agnostic Bikeshed -> Lean 4 compiler package."""

from __future__ import annotations

from typing import Any

__all__ = ["CompileError"]


def __getattr__(name: str) -> Any:
    # Keep package import lazy so `b2l.cli` can resolve `bikeshed` before `b2l.dom` imports it.
    if name == "CompileError":
        from .dom import CompileError

        return CompileError
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
