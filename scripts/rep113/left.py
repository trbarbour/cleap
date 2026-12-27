#!/usr/bin/env python3
"""Step REP113: which small environments are of none of the kinds in Cleap/Bridge/REP113Programs.lean?

It takes the 1,161 environments of `scripts/rep103/narrow.py`, all of which step REP103's two conditions leave open, and
computes the new conditions on them. It shares no code with Lean.
"""

import importlib.util
import sys
from collections import Counter
from pathlib import Path
from types import ModuleType
from typing import Union

# As in narrow.py: a value, or a choice at a place with its two sides.
Tree = Union[bool, tuple[int, "Tree", "Tree"]]
Shown = Union[bool, tuple["Shown", "Shown"]]


def load() -> ModuleType:
    path = Path(__file__).resolve().parent.parent / "rep103" / "narrow.py"
    spec = importlib.util.spec_from_file_location("narrow", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["narrow"] = module
    spec.loader.exec_module(module)
    return module


def main() -> None:
    narrow = load()

    def before(x1: Tree, x2: Tree) -> Shown:
        """The values of `x2`, in the tree of `x2` and then `x1`."""
        if isinstance(x2, bool):
            return after_known(x1, x2)
        left, right = (before(narrow.settle(x1, x2[0], side), narrow.settle(x2, x2[0], side)) for side in (0, 1))
        return (left, right)

    def after_known(x1: Tree, value: bool) -> Shown:
        return value if isinstance(x1, bool) else (after_known(x1[1], value), after_known(x1[2], value))

    found: Counter[str] = Counter()
    open_narrow = 0
    for _, x1, x2 in narrow.environments():
        runs = narrow.runs(x2)
        firm = min(runs) > 0 and narrow.both(x1, x2) == before(x1, x2)
        if sum(runs) <= 3:
            kind = "at most three runs"
        elif max(runs) <= 2:
            kind = "each value at most twice"
        elif firm:
            kind = "both values, one order"
        elif min(runs) > 0:
            kind = "OPEN: one value three times, another order"
        else:
            kind = "OPEN: one value, four runs"
        found[kind] += 1
        open_narrow += kind.startswith("OPEN") and narrow.narrow(x1, x2)
    for kind, n in sorted(found.items()):
        print(f"{n:5}  {kind}")
    print(f"{open_narrow:5}  open ones in which the ends can be too few")
    assert sum(found.values()) == 1161


if __name__ == "__main__":
    main()
