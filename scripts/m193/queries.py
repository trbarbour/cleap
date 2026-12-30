"""Step M193: step M186's queries, and new ones where every alternative is excluded and one of them is expensive, at each place.

`trap`: step M175's trap with new numbers. `1 ≤ k · (a - 3b) ≤ 2` can't hold for `k` from 3 on, and the search finds that only in its second round. `held6` to `held11` are step M186's, there with 4 and 8 alternatives and at one place."""

from __future__ import annotations

import importlib.util
import random
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
SEED = 193
NEED = 6
"""An easy alternative asks for a number from `need` to 5, so it has none."""


def step186() -> Any:
    """Step M186's `measure` and `queries`."""
    found = {}
    mine = sys.modules.pop("queries", None)
    for file in ("queries", "measure"):
        spec = importlib.util.spec_from_file_location(file, HERE.parent / "m186" / f"{file}.py")
        assert spec and spec.loader
        found[file] = importlib.util.module_from_spec(spec)
        kept = sys.modules.get(file)
        sys.modules[file] = found[file]
        spec.loader.exec_module(found[file])
        if file == "measure":
            if kept:
                sys.modules[file] = kept
            else:
                del sys.modules[file]
    del sys.modules["queries"]
    if mine:
        sys.modules["queries"] = mine
    return found


@dataclass(frozen=True)
class Request:
    key: str
    group: str
    q: str
    declared: str
    asked: str
    right: str


def places(ways: int) -> list[int]:
    return [0, ways // 2, ways - 1]


def requests() -> list[Request]:
    old = step186()
    q186 = old["queries"]
    out = [Request(r.key, f"M186, {r.group}", r.q, r.declared, q186.asked(r.q, r.need), r.right) for r in old["measure"].requests()]
    dice = random.Random(SEED)
    for i in range(12):
        k, p, q, s = dice.choice((3, 4, 5, 7, 8, 9, 11, 13)), dice.randrange(10**9, 10**13), dice.randrange(10**9, 10**13), dice.randrange(10**9, 10**14)
        q186.GUARDS[f"trap{i}"] = f"{-p},{-q},0:{s};{k},{-3 * k},1:-3;0,0,-1:1;{-k},{3 * k},1:0"
        q186.ENDS[f"trap{i}"] = "no"
    for group, names in (("new, trap", [f"trap{i}" for i in range(12)]), ("new, long", [f"held{i}" for i in range(6, 12)])):
        for i, name in enumerate(names):
            assert q186.ENDS[name] == "no"
            ways = (3, 6)[i % 2]
            for p in places(ways):
                q = q186.Query(name, ways, (p,))
                out.append(Request(f"{q.name}({NEED})", group, q.name, q.declared(), q186.asked(q.name, NEED), "no"))
    assert len({r.key for r in out}) == len(out)
    return out
