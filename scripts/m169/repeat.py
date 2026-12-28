#!/usr/bin/env python3
"""Step M169, rule R0: two runs of `run.sh` and `orders.sh` have the same counts and objects, and every ratio that a rule uses for `turns`, `seeds`, `edit` and `recast` is within 0.03.

    repeat.py DIR DIR"""
import lzma
import sys
from pathlib import Path

from evidence import NEW, RATES, RECAST, RULED, SETS, Time, Where, ratio, times
from orders import clocks_of

LIMIT = 0.03
PAIRS = [("names", "fresh"), ("names", "how"), ("once", "fresh"), *((w, o) for w in ("both", "regain", "shared", "kept", "rebuilt", *NEW) for o in ("names", "how", "both", "shared", "kept") if w != o)]


def compare(title: str, a: dict[Where, list[Time]], b: dict[Where, list[Time]], pairs: list[tuple[str, str]]) -> None:
    same = all([c.objects for c in a[k]] == [c.objects for c in b[k]] for k in a)
    far = sorted(((abs(ratio(a[s, p, r], x, y) - ratio(b[s, p, r], x, y)), x, y, s, p[0], r) for x, y in pairs for r in RATES for p in (*RULED, RECAST) for s in SETS), reverse=True)
    print(f"{title}: objects the same: {same}; {len(far)} ratios, {sum(d[0] > LIMIT for d in far)} differ by more than {LIMIT}, the largest: " + "; ".join(f"{d:.3f} {x}/{y} {s} {p} {r}%" for d, x, y, s, p, r in far[:3]))


def main() -> None:
    a, b = map(Path, sys.argv[1:3])
    for name in ("truth", "trace", "trace-all"):
        print(f"{name}: the same: {lzma.open(a / f'{name}.tsv.xz').read() == lzma.open(b / f'{name}.tsv.xz').read()}")
    compare("the ways", times(a), times(b), PAIRS)
    compare("the orders", clocks_of(a), clocks_of(b), [("kept, all", "kept"), ("spare, all", "kept")])


if __name__ == "__main__":
    main()
