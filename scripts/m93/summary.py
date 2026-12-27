#!/usr/bin/env python3
"""Step M93: checks the runs of `m93` without Lean, compares the ways, and counts what was reused.

    summary.py DIR

Step M46's `summary.py` reads the runs, works out each derivation and puts each point into the rows."""
import sys
from collections import Counter
from pathlib import Path
from typing import Any

from cases import load

m46: Any = load("m46", "summary")

ORDINARY = ("plain", "equal")
LONG = ("middle", "long4", "stretched4", "joined5")
LIMITS = ("64+64", "64+128")
BASE = "m83"
STORED = ("refusals", "sums", "plain+leave", "sums+leave")
SAME = ("plain", *STORED)
STOP = "stop"


def runs(where: Path, name: str, asked: list[Any]) -> list[Any]:
    many = [m46.read(where / f"{name}.{k}", asked) for k in range(5)]
    out = []
    for xs in zip(*many, strict=True):
        assert len({x._replace(micros=0) for x in xs}) == 1, name
        out.append(xs[0]._replace(micros=sorted(x.micros for x in xs)[2]))
    return out


def share(a: int, b: int) -> str:
    return f"{a} ({100 * a / b - 100:+.1f}%)"


def main() -> None:
    where = Path(sys.argv[1])
    clock: Counter[tuple[str, str, str]] = Counter()
    count: Counter[tuple[str, str, str]] = Counter()
    for text in (where / "instructions").open():
        name, limits, way, number = text.split()
        count["long" if name in LONG else "ordinary", limits, way] += int(number)
        count[name, limits, way] += int(number)
    for limits in LIMITS:
        for name in (*ORDINARY, *LONG):
            asked = m46.requests(where / f"{name}.in")
            base = runs(where, f"{name}.{limits}.{BASE}", asked)
            group = "long" if name in LONG else "ordinary"
            print(f"\n== {name}, {limits}: {len(asked)} requests, {dict(Counter(x.reply for x in base))}")
            here = {BASE: base}
            for way in SAME:
                here[way] = runs(where, f"{name}.{limits}.{way}", asked)
                for x, y, r in zip(base, here[way], asked, strict=True):
                    assert (x.reply, x.evidence) == (y.reply, y.evidence), f"{r.name}, {way}: another reply"
                    assert way.endswith("+leave") or x._replace(micros=0) == y._replace(micros=0), f"{r.name}, {way}: other work"
            here[STOP] = runs(where, f"{name}.{limits}.{STOP}", asked)
            lost = [r.name for x, y, r in zip(base, here[STOP], asked, strict=True) if x.answered and not y.answered]
            assert all(x.evidence == y.evidence for x, y in zip(base, here[STOP], strict=True) if y.answered)
            print(f"  {STOP}: lost {len(lost)} {lost}")
            repeats = [text.rstrip("\n").split("\t") for text in (where / f"{name}.{limits}.repeats").open()]
            print(f"  last sums refused in the first half: {len(repeats)}; round in each half, sum, end:",
                  {" ".join(k): c for k, c in Counter((a, b, which, end.split()[0].rstrip("/")) for _, _, a, b, which, _, end in repeats).most_common()})
            for way in STORED:
                rows = [[int(x) for x in text.split("\t")[2:]] for text in (where / f"{name}.{limits}.{way}.count").open()]
                left, asks, bits, sums = (sum(c) for c in zip(*rows, strict=True))
                print(f"  {way}: second halves left out {left}; store asked {asks}, knew the bits {bits}, knew the sum {sums}")
                if way == "plain+leave" and left:
                    mine = [(x.micros, y.micros) for x, y, row in zip(base, here[way], rows, strict=True) if row[0]]
                    print(f"    on those requests, microseconds: {sum(a for a, _ in mine)} by {BASE}, {sum(b for _, b in mine)} by {way}")
            for way, xs in here.items():
                clock[group, limits, way] += sum(x.micros for x in xs)
            print("  microseconds:", {way: share(sum(x.micros for x in xs), sum(x.micros for x in base)) for way, xs in here.items()})
            print("  instructions:", {way: share(count[name, limits, way], count[name, limits, BASE]) for way in here})
    print()
    for group in ("ordinary", "long"):
        for limits in LIMITS:
            for what, table in (("microseconds", clock), ("instructions", count)):
                print(f"{group}, {limits}, {what}:", {way: share(table[group, limits, way], table[group, limits, BASE]) for way in (BASE, *SAME, STOP)})


if __name__ == "__main__":
    main()
