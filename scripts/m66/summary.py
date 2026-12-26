#!/usr/bin/env python3
"""Step M66: checks the runs of `m66` without Lean, compares them, and counts how close the estimates were.

    summary.py DIR

Step M46's `summary.py` reads the runs, works out each derivation and puts each point into the rows."""
import sys
from collections import Counter
from pathlib import Path
from typing import Any

from cases import load

m46: Any = load("m46", "summary")

SETS = ("m33", "m45", "parts", "thousands", "scaled", "long", "stretched")
OPEN = "1000000000"
LIMITS = ("4", "8", "16", "32", "64", "128", OPEN)
PLACES = ("bound", "cut", "clash")


def reasons(runs: list[Any]) -> dict[str, int]:
    """The stops without their numbers: `wide` or `short`, and the outer reason."""
    return dict(Counter(" ".join(w for w in x.evidence.split() if "/" not in w) for x in runs if not x.answered))


def compare(name: str, asked: list[Any], old: list[Any], way: str, here: list[Any]) -> int:
    lost = [r.name for x, y, r in zip(old, here, asked, strict=True) if x.answered and not y.answered]
    gained = sum(y.answered and not x.answered for x, y in zip(old, here, strict=True))
    assert not any({x.reply, y.reply} == {"excluded", "point"} for x, y in zip(old, here, strict=True)), "a contradiction"
    kinds = dict(Counter(x.reply for x, y in zip(old, here, strict=True) if x.answered and not y.answered))
    wide = sum(y.evidence.startswith("wide") for y in here)
    if way == OPEN:
        assert all(x.result == y.result and x.divisors == y.divisors for x, y in zip(old, here, strict=True)), f"{name}: not step M46's"
    for x, y, r in zip(old, here, asked, strict=True):
        assert y.answered or y.evidence.startswith("wide") or (x.result == y.result and x.divisors == y.divisors), f"{r.name}: another stop without a refused sum"
    print(f"  {way}: lost {len(lost)} {kinds}, gained {gained}, stops after a refused sum {wide}, stops {reasons(here)}", *lost[:3])
    return len(lost)


def sums(path: Path) -> None:
    rows: dict[str, list[list[int]]] = {p: [] for p in PLACES}
    for text in path.open():
        parts = text.rstrip("\n").split("\t")
        if parts[0] == "=":
            over = [int(x) for x in parts[3].split(",")]
            assert sum(over) == int(parts[2])
            print(f"  {parts[1]}: {parts[2]} sums, estimate too large by 0, 1, 2, ... bits: {over[:8]}, by more: {sum(over[8:])}")
            here = [r for r in rows[parts[1]] if r[0]]
            for i, title in enumerate(("estimate", "made", "left", "table"), start=1):
                if here and not (parts[1] == "cut" and title == "table"):
                    print(f"    {title}, most bits in a request:", m46.spread([r[i] for r in here]).rsplit(", all", 1)[0])
        else:
            for p, t in zip(PLACES, parts[2:], strict=True):
                rows[p].append([int(x) for x in t.split(",")])


def main() -> None:
    where = Path(sys.argv[1])
    lost: Counter[str] = Counter()
    for name in SETS:
        asked = m46.requests(where / f"{name}.in")
        old = m46.median_of(where, f"{name}.old", asked)
        print(f"\n== {name}: {len(asked)} requests, {dict(Counter(x.reply for x in old))}, stops {reasons(old)}")
        for way in LIMITS:
            n = compare(name, asked, old, way, m46.read(where / f"{name}.{way}.1", asked))
            if name not in ("long", "stretched"):
                lost[way] += n
        for way, runs in (("old", old), ("64", m46.median_of(where, f"{name}.64", asked)), ("open", m46.median_of(where, f"{name}.{OPEN}", asked))):
            print(f"  microseconds, {way}:", m46.spread([x.micros for x in runs]))
        sums(where / f"{name}.sums")
    print("\nlost on the first five sets:", dict(lost))


if __name__ == "__main__":
    main()
