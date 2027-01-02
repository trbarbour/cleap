#!/usr/bin/env python3
"""Step REP215: which patterns of four absent lists the two tests exclude, and which orders have a table with four or five
fields. By program, without the kernel.

    lake env lean scripts/rep186/tables.lean > tables.txt
    python3 scripts/rep215/patterns.py tables.txt      # half a minute: what is left, class by class
    python3 scripts/rep215/patterns.py --small         # needs python-sat: orders with a table for four, five or six fields

Starts from what steps REP197A and REP203 leave. Nothing in Lean relies on this.
"""
import contextlib
import io
import sys
from collections import Counter
from itertools import permutations
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parents[1]
A, B, SAME = (4, 3, 3, 3, 3, 3, 3), (3, 3, 4, 3, 1, 1, 1), (3,) * 7


def has(c, sh):
    """Whether just three lists lack some field, and these lists have this shape."""
    for m in c:
        out = [i for i in range(4) if not m >> i & 1]
        if len(out) != 3:
            continue
        for o in permutations(out):
            p, q, r = ({n for n, x in enumerate(c) if x >> i & 1} for i in o)
            if (len(p), len(q), len(r), len(p & q), len(p & r), len(q & r), len(p & q & r)) == sh:
                return True
    return False


def small():
    sys.path[:0] = [str(HERE / d) for d in ("rep215", "rep214")]
    from triples import table
    from certificates import SHAPES, classes
    for name, sh in SHAPES.items():
        cs = classes(sh)[0]
        for n in range(len(set("".join(cs[0]))), 7):
            found = [(t, len(w)) for t in cs if (w := table("012345"[:n], t))]
            print(f"test {name}: {len(cs)} orders, {n} fields, {len(found)} have a table", *(f"{' '.join(t)} ({k} tails)" for t, k in found))


def main():
    sys.path[:0] = [str(HERE / d) for d in ("rep203", "rep197a")]
    import left
    from count import shapes
    kept = {}
    left.both.show = lambda name, cs, size: kept.__setitem__(name, (set(cs), size))
    sys.stdin = open(sys.argv[1])
    with contextlib.redirect_stdout(io.StringIO()):
        left.both.main()
    cs, size = kept["together"]
    now = {c for c in cs if not left.starry(c)}

    def say(text, cs): print(f"{text}: {sum(size[c] for c in cs)} patterns, {len(cs)} classes")
    say("step REP197A leaves", now)
    for c in sorted(c for c in now if has(c, A) or has(c, B)):
        print("   ", ["".join(str(x) for x in range(7) if r >> x & 1) for r in left.rows(c)], size[c],
              "omit 0" * has(c, A), "omit 3" * has(c, B), "REP203 too" if shapes(c) else "")
    now = {c for c in now if not shapes(c)}
    say("step REP203 leaves", now)
    now = {c for c in now if not has(c, SAME) and max(Counter(r for r in left.rows(c) if r.bit_count() == 3).values(), default=0) < 3}
    say("step REP214 leaves", now)
    say("left", [c for c in now if not has(c, A) and not has(c, B)])


if __name__ == "__main__":
    small() if sys.argv[1:] == ["--small"] else main()
