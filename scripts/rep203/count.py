#!/usr/bin/env python3
"""Step REP203: the patterns of four absent lists that the five shapes exclude too, without Lean.

    lake env lean scripts/rep186/tables.lean | python3 scripts/rep203/count.py      # half a minute

Starts from what scripts/rep197a/left.py leaves, and prints that program's table first. Nothing in Lean relies on this.
"""
import sys
from itertools import permutations
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "rep197a")]
import left  # noqa: E402  (step REP197A's)
from write import SHAPES, shape  # noqa: E402


def shapes(p):
    """The letters of the shapes that three lists without some field have."""
    rows = [frozenset(x for x in range(7) if r >> x & 1) for r in left.rows(p)]
    found = set()
    for m in set(p):
        lists = [rows[j] for j in range(4) if not m >> j & 1]
        if len(lists) == 3:
            sizes = {shape(o) for o in permutations(lists)}
            found |= {name for name, sh in SHAPES.items() if sh in sizes}
    return found


def main():
    kept = {}
    show = left.both.show

    def keep(name, classes, size):
        kept[name] = set(classes), size
        show(name, classes, size)
    left.both.show = keep
    left.both.main()
    classes, size = kept["together"]
    classes = {c for c in classes if not left.starry(c)}

    def say(text, cs):
        two = [c for c in cs if c.count(15) >= 2]
        print(f"{text}: {sum(size[c] for c in cs)} patterns, {len(cs)} classes; with two fields in all lists "
              f"{sum(size[c] for c in two)}, {len(two)}")
    say("step REP197A leaves", classes)
    for name in SHAPES:
        say(f"  shape {name}", [c for c in classes if name in shapes(c)])
    say("left", [c for c in classes if not shapes(c)])


if __name__ == "__main__":
    main()
