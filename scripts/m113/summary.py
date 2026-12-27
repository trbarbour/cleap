#!/usr/bin/env python3
"""Step M113: checks the runs of `m113` without Lean, compares the ways, and prints what PROTOCOL.md asks for.

    summary.py DIR

Step M46's `summary.py` reads the runs, works out each derivation and puts each point into the rows."""
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

from cases import load

m46: Any = load("m46", "summary")

ORDINARY = ("plain", "equal")
LONG = ("medium", "long", "longer", "stretched")
SETS = (*ORDINARY, *LONG, "wide")
LIMITS = (64, 256, 1024)
NAMES = ("each", "mixed", "alone", "tables", "half")
Way = tuple[str, int]
WAYS: tuple[Way, ...] = (("free", 256), ("each", 129), ("each", 513), *((name, bits) for bits in LIMITS for name in NAMES))


def tabled(run: Any) -> bool:
    return not run.answered and run.evidence.startswith("table")


def main() -> None:
    where = Path(sys.argv[1])
    answers: dict[str, Counter[Way]] = defaultdict(Counter)
    lost: dict[Way, dict[str, int]] = defaultdict(dict)
    for name in SETS:
        asked = m46.requests(where / f"{name}.in")
        runs = {way: m46.read(where / f"{name}.{way[0]}.{way[1]}", asked) for way in WAYS}
        for i, r in enumerate(asked):
            replies = {xs[i].reply for xs in runs.values()}
            assert not {"excluded", "point"} <= replies, f"{r.name}: a contradiction"
        for bits in LIMITS:
            # Proved as `mixed_find` and `half_find`.
            assert runs["mixed", bits] == runs["each", bits], f"{name}: mixed/{bits} isn't each/{bits}"
            assert runs["half", bits] == runs["tables", bits], f"{name}: half/{bits} isn't tables/{bits}"
        # An answer after a halt of the first half can be another one, so only runs without any halt have to agree. The reply shows a halt only without an answer.
        for low, high in ((("each", 64), ("tables", 64)), (("each", 256), ("tables", 256)), (("tables", 64), ("each", 129)), (("tables", 256), ("each", 513))):
            fewer = sum(x.answered and not y.answered for x, y in zip(runs[low], runs[high], strict=True))
            if fewer:
                print(f"  {name}: {fewer} answers of {low[0]}/{low[1]} that {high[0]}/{high[1]} doesn't have")
        for way, xs in runs.items():
            answers[name][way] = sum(x.answered for x in xs)
            lost[way][name] = sum(a.answered and not b.answered for a, b in zip(runs["free", 256], xs, strict=True))
        print(f"{name}: {len(asked)} requests; " + ", ".join(f"{w}/{b} {k}" for (w, b), k in answers[name].items()))
    print("\nthe look, for each set: rounds and pivots that it covers, of all")
    for kind in ("mixed", "half"):
        for bits in LIMITS:
            text = []
            for name in SETS:
                rows = [[int(x) for x in line.split("\t")[1:]] for line in (where / f"{name}.{kind}.{bits}.looks").open()]
                yes, steps, no, others = (sum(column) for column in zip(*rows, strict=True))
                text.append(f"{name} {100 * yes / (yes + no):.1f}% of {yes + no}, {100 * steps / max(1, steps + others):.1f}% of {steps + others}")
            print(f"  {kind}/{bits}: " + "; ".join(text))
    groups = {"ordinary": ORDINARY, "long": LONG, "wide": ("wide",), "all but wide": (*ORDINARY, *LONG)}
    print("\nanswers, by group")
    for group, names in groups.items():
        print(f"  {group}: " + ", ".join(f"{w}/{b} {sum(answers[n][w, b] for n in names)}" for w, b in WAYS))
    count: dict[Way, dict[str, int]] = defaultdict(dict)
    for line in (where / "instructions").open():
        one, kind, size, number = line.split()
        count[kind, int(size)][one] = int(number)
    print("\ninstructions, less those of reading, in millions, against free/256")
    for group, names in groups.items():
        base = sum(count["free", 256][n] - count["read", 256][n] for n in names)
        cells = []
        for way, by in sorted(count.items()):
            if way[0] == "read" or not all(n in by for n in names):
                continue
            net = sum(by[n] - count["read", 256][n] for n in names)
            cells.append(f"{way[0]}/{way[1]} {net / 1e6:.0f} ({100 * net / base - 100:+.1f}%)")
        print(f"  {group}: " + ", ".join(cells))
    for name in SETS:
        base = count["free", 256][name] - count["read", 256][name]
        print(f"  {name}: " + ", ".join(f"{w}/{b} {100 * (by[name] - count['read', 256][name]) / base - 100:+.1f}%" for (w, b), by in sorted(count.items()) if w != "read" and name in by))


if __name__ == "__main__":
    main()
