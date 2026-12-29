#!/usr/bin/env python3
"""Step REP154: which environments do weights settle that aren't whole?

    python3 scripts/rep154/parts.py                     the 243 that step REP143 leaves open, five minutes on four cores
    python3 scripts/rep154/parts.py --open               also the environments that are left
    python3 scripts/rep154/parts.py --certificates FILE  a line for each settled environment, for Kernel.lean
    python3 scripts/rep154/parts.py --all                also how many of the older ones this condition alone settles

`Parted` (Cleap/Bridge/REP154Parts.lean): whatever tree with fewer ends goes on where one piece ends at the start, some
pair of fractions refutes it in each case that is left. This program shares no code with Lean. The environments and what
is open come from `scripts/rep143/runs.py`.

`OPEN` says only that the theorem doesn't settle an environment. A failed search for weights is no counterexample.
"""

import argparse
import importlib.util
import itertools
import math
import multiprocessing
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path
from types import ModuleType
from typing import Callable, Optional, Union

Pair = tuple[Fraction, Fraction]
# As in `scripts/rep143/runs.py`.
Tree = Union[bool, tuple[int, "Tree", "Tree"]]
Label = tuple[int, tuple[int, ...]]
# For each case that is left: its kind, and the numbers of the pairs that refute it.
Case = tuple[str, frozenset[int]]
# Ends that show a tree together, and a reason why two such trees can't go on for the two pieces: from the trees, and
# from how many runs `x2` has and how many ways there are to read `x1`.
Ends = tuple[tuple[str, object], ...]
Reason = Callable[[Ends, Ends, int, int], bool]


def load(step: str, name: str) -> ModuleType:
    path = Path(__file__).resolve().parent.parent / step / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


runs = load("rep143", "runs")
settle = runs.settle

SIDES = sorted({Fraction(a, b) for a in range(1, 6) for b in range(1, 6)}
               | {Fraction(1, k) for k in (10, 30, 1000)} | {Fraction(k) for k in (10, 30, 100)})
# The simple ones first.
PAIRS: list[Pair] = sorted(itertools.product(SIDES, SIDES),
                           key=lambda p: (max(p[0].numerator, p[1].numerator,
                                              math.lcm(p[0].denominator, p[1].denominator)), p))


def same_tree(c: Ends, c2: Ends, runs_: int, ways: int) -> bool:
    """Step REP132's `same_ends`."""
    return c == c2 and any(not isinstance(q, bool) and len(settle.ways(q)) != len(c) for _, q in c)


def cases(x1: Tree, x2: Tree, excluded: Reason = same_tree) -> Optional[list[Case]]:
    """All that can be the case if a tree with fewer ends goes on, and which pairs refute it. The unknowns are the own
    runs without `x1` of the two pieces (`u`, `u'`), and those that end at the start (`e`, `e'`)."""
    ways = runs.ways(x1, x2)
    start = runs.cover.both(x1, x2)
    left = frozenset(rest for _, rest in ways)
    if len(ways) >= len(settle.ways(start)):
        return None
    ks = [settle.weight(tuple(way for way, _ in ways), p) for p in PAIRS]
    bs = [settle.weight(settle.ways(start), p) for p in PAIRS]

    def size(c: Ends) -> list[Fraction]:
        return [settle.weight(tuple(way for way, _ in c), p) for p in PAIRS]

    onward = [(c, size(c)) for c in settle.covers(start, left) if len(c) >= 2]
    halts = [([settle.weight(settle.ways(q), p) for p in PAIRS], size(c))
             for q in left for c in settle.covers(q, left) if len(c) >= 2]

    def bar(d: Fraction, big: Fraction, small: Fraction, i: int) -> bool:
        """`u' (B - d)` is at most `u` times the larger one of `B - 1` and `B - K`, and `u' (N - n) = u (N - 1)`."""
        return big >= 1 and (bs[i] - min(1, ks[i])) * (big - small) < (big - 1) * (bs[i] - d)

    def back(d: Fraction, big: Fraction, small: Fraction, i: int) -> bool:
        """The same with `u (N - n) = u' (N - 1)`, and the lower bound too."""
        value = (big - small) * (bs[i] - d)
        return big > 1 and (value < (bs[i] - max(1, ks[i])) * (big - 1) or value > (bs[i] - min(1, ks[i])) * (big - 1))

    each = range(len(PAIRS))
    found: list[Case] = []
    for c, d in onward:
        if len(c) >= len(ways):
            continue
        for big, small in halts:
            found.append(("the piece that goes on ends elsewhere", frozenset(
                i for i in each if bar(d[i], big[i], small[i], i))))
            found.append(("the piece that ends goes on elsewhere", frozenset(
                i for i in each if back(d[i], big[i], small[i], i))))
        found.append(("one piece ends at the start", frozenset(i for i in each if settle.lone(ks[i], bs[i], d[i]))))
        for c2, e in onward:
            if not excluded(c, c2, len(ways), len(settle.ways(start))):
                found.append(("both pieces end at the start", frozenset(
                    i for i in each if settle.twin(ks[i], bs[i], d[i], e[i]))))
    return found


def fewest(found: list[Case]) -> list[int]:
    """A short list of pairs that refute all cases: always the one that refutes most of what is left."""
    left = [who for _, who in found]
    kept: list[int] = []
    while left:
        times = Counter(i for who in left for i in who)
        best = min(times, key=lambda i: (-times[i], i))
        kept.append(best)
        left = [who for who in left if best not in who]
    return sorted(kept)


def job(env: tuple[Label, Tree, Tree], excluded: Reason = same_tree) -> tuple[Label, tuple[str, ...], list[int]]:
    """The kinds of cases that are left, or else the pairs."""
    label, x1, x2 = env
    found = cases(x1, x2, excluded)
    if found is None:
        return label, ("out of scope",), []
    left = tuple(sorted({kind for kind, who in found if not who}))
    return label, left, [] if left else fewest(found)


def line(label: Label, pairs: list[int]) -> str:
    """The form, the further choices, and for each pair its two numerators and the common denominator."""
    numbers = [label[0], *label[1]]
    for x, y in (PAIRS[i] for i in pairs):
        m = math.lcm(x.denominator, y.denominator)
        numbers += [int(x * m), int(y * m), m]
    return " ".join(map(str, numbers))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--open", action="store_true")
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--certificates", type=Path)
    options = parser.parse_args()
    table = runs.table(6)
    left = {label for label, kind, _ in table if kind == "open"}
    assert (len(table), len(left)) == (7014, 243), "REPORT-REP143"
    five = {label for label, kind, _ in runs.table(5) if kind == "open"}
    with multiprocessing.Pool() as pool:
        found = pool.map(job, [env for env in runs.environments(6) if env[0] in left], chunksize=4)
        last = pool.map(job, [env for env in runs.environments(5) if env[0] in five])
        if options.all:
            older = {label for label, kind, _ in table if kind in ("weights", "older weights")}
            again = pool.map(job, [env for env in runs.environments(6) if env[0] in older], chunksize=8)
    settled = [(label, pairs) for label, kinds, pairs in found if not kinds]
    print(f"{len(found):6}  environments that step REP143 leaves open")
    print(f"{len(settled):6}  settled by fractions. Pairs in a list: "
          f"{dict(sorted(Counter(len(pairs) for _, pairs in settled).items()))}")
    print(f"{len(found) - len(settled):6}  OPEN. For {len(PAIRS)} pairs of fractions, what they don't refute:")
    for kinds, n in Counter(kinds for _, kinds, _ in found if kinds).most_common():
        print(f"{n:12}  " + "; ".join(kinds))
    print(f"        the two with five runs that step REP132 leaves open: {[kinds for _, kinds, _ in last]}")
    if options.all:
        count = sum(not kinds for _, kinds, _ in again)
        print(f"{count:6}  of the {len(again)} environments that whole weights settle")
    if options.open:
        for label, kinds, _ in found:
            if kinds:
                print(f"        OPEN: form {label[0]}; further choices of x1 {label[1]}: " + "; ".join(kinds))
    if options.certificates is not None:
        options.certificates.write_text("".join(line(label, pairs) + "\n" for label, pairs in settled))


if __name__ == "__main__":
    main()
