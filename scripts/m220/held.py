"""Step M220: the held out requests. PROTOCOL.md says why these."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def load(name: str, path: Path) -> Any:
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    sys.path.pop(0)
    return module


Q212 = load("m212_falls", HERE.parent / "m212" / "falls.py")
M197 = Q212.M197
SLOW = tuple(f"held{i}" for i in range(5))
PLACES = ((3, 1), (6, 3), (12, 0), (16, 0), (16, 15))
"""The number of alternatives, and the ones before the expensive one."""
PAIRS = (("held1", "held5"), ("held1", "held3"), ("held2", "held5"), ("held4", "held5"), ("held1", "held4"))


def held() -> list[Any]:
    none = Q212.NONE
    out = [Q212.Query("held", f"held_{y}_{n}_{p}", (none,) * p + (y,) + (none,) * (n - 1 - p)) for y in SLOW for n, p in PLACES]
    out += [Q212.Query("pair", f"pair_{a}_{b}", (a, b) + (none,) * 6) for a, b in PAIRS]
    return [q.request() for q in out]


def more() -> list[Any]:
    """Added when the command turned out to search at most eight alternatives."""
    none = Q212.NONE
    return [Q212.Query("more", f"more_{y}_{n}_{p}", (none,) * p + (y,) + (none,) * (n - 1 - p)).request() for y in ("yes", *SLOW, "held5") for n, p in ((5, 2), (7, 3), (8, 3), (8, 5))]


def constructed() -> list[Any]:
    return list(Q212.requests())


def ordinary() -> list[Any]:
    return list(M197.Q.requests())
