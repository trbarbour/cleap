#!/usr/bin/env python3
"""Step M109: checks the runs of `m109` without Lean and adds them up.

    parents.py DIR

A solution is looked for in small numbers: there must be none for the named rows, and one shows that a row left out is really needed."""
import sys
from collections import Counter
from collections.abc import Sequence
from dataclasses import dataclass
from functools import cache
from itertools import product
from pathlib import Path
from statistics import median

SETS = ("known", "fresh", "wide", "m45", "thousands", "mixed")
WAYS = ("run", "traced", "plan", "again")
Row = tuple[tuple[int, ...], int]
Rows = tuple[Row, ...]


def read(text: str) -> Rows:
    return tuple((tuple(map(int, cs.split(","))), int(k)) for cs, k in (row.split(":") for row in text.split(";")))


def numbers(text: str) -> tuple[int, ...]:
    return tuple(map(int, text.split(","))) if text else ()


def never(r: Row) -> bool:
    return r[1] > 0 and min(r[0]) >= 0


@cache
def points(n: int) -> tuple[tuple[int, ...], ...]:
    return tuple(product(range({1: 40, 2: 20, 3: 10, 4: 7, 5: 5}.get(n, 3)), repeat=n))


@cache
def solved(rows: Rows) -> bool:
    """Unknowns that no row mentions are left out first."""
    used = [i for i in range(len(rows[0][0])) if any(cs[i] for cs, _ in rows)] if rows else []
    short = [([cs[i] for i in used], k) for cs, k in rows]
    if len(used) > 7:
        return False
    return any(all(sum(c * x for c, x in zip(cs, xs, strict=True)) + k <= 0 for cs, k in short) for xs in points(len(used)))


@dataclass(frozen=True)
class Case:
    rows: int
    links: int
    named: int
    left: int
    alone: int
    needed: int
    again: bool
    magnitude: int
    ms: dict[str, float]
    objects: dict[str, int]


def tail(xs: Sequence[float]) -> str:
    ys = sorted(xs)
    return f"median {median(ys):.2f}, 95th percentile {ys[int(0.95 * (len(ys) - 1))]:.2f}, largest {ys[-1]:.2f}"


def show(where: Path, name: str) -> None:
    requests = {f[0]: read(f[3]) for f in (text.rstrip("\n").split("\t") for text in (where / f"{name}.in").open())}
    head, *lines = [text.rstrip("\n").split("\t") for text in (where / f"{name}.out").open()]
    assert len(lines) == 2 * len(requests) and len(set(head)) == len(head)
    ends: Counter[str] = Counter()
    cases: list[Case] = []
    calm = dict.fromkeys(WAYS, 0.0)
    for line in lines:
        at = dict(zip(head, line, strict=True))
        rows, named = requests[at["name"]], numbers(at["named"])
        ms = {w: median(numbers(at[w])) / 1e6 for w in WAYS}
        assert (at["found"] == "true") == bool(named) and len(set(named)) == len(named)
        ends[f"{at['end']}{', found' if named else ''}{', no link' if at['links'] == '0' else ''}"] += 1
        if not named:
            for w in WAYS:
                calm[w] += ms[w]
            continue
        chosen = tuple(rows[k] for k in named)
        assert not solved(chosen), at["name"]
        assert not solved(tuple(rows[k] for k in numbers(at["left"]))), at["name"]
        if any(map(never, rows)):
            ends["at the start"] += 1
            continue
        assert at["links"] != "0" or at["end"] == "residual"
        needed = sum(len(chosen) == 1 or solved(chosen[:i] + chosen[i + 1:]) for i in range(len(chosen)))
        assert needed + int(at["alone"]) <= len(named), at["name"]
        cases.append(Case(len(rows), int(at["links"]), len(named), len(numbers(at["left"])), int(at["alone"]), needed, at["refound"] == "true", int(at["magnitude"]), ms,
                          dict(zip(WAYS, numbers(at["objects"]), strict=True))))
    print(f"\n== {name}: {len(requests)} requests, two orders; {dict(sorted(ends.items()))}")
    print("  no case, ms:", ", ".join(f"{w} {calm[w]:.3f}" for w in WAYS[:3]), f"; traced/run {calm['traced'] / calm['run']:.3f}" if calm["run"] else "")
    if not cases:
        return
    total = {w: sum(c.ms[w] for c in cases) for w in WAYS}
    objects = {w: sum(c.objects[w] for c in cases) for w in WAYS}
    rows_, named_ = sum(c.rows for c in cases), sum(c.named for c in cases)
    print(f"  {len(cases)} cases, {sum(c.magnitude > 1 for c in cases)} with a magnitude above 1; links up to {max(c.links for c in cases)}")
    print(f"  named {named_} of {rows_} rows ({named_ / rows_:.3f}); per case {tail([c.named / c.rows for c in cases])}; all rows {sum(c.named == c.rows for c in cases)}; most {max(c.named for c in cases)}")
    print(f"  shrunk to {sum(c.left for c in cases)}; {sum(c.alone > 0 for c in cases)} cases with a row that can go, {sum(c.alone for c in cases)} such rows; {sum(c.needed for c in cases)} rows needed in small numbers, "
          f"{sum(c.needed == c.named for c in cases)} cases with all needed")
    print(f"  found again {sum(c.again for c in cases)}")
    print("  ms:", ", ".join(f"{w} {total[w]:.3f}" for w in WAYS), "; against run:", ", ".join(f"{w} {total[w] / total['run']:.3f}" for w in WAYS[1:]), f"; traced/plan {total['traced'] / total['plan']:.3f}")
    print("  traced/run per case:", tail([c.ms["traced"] / c.ms["run"] for c in cases]), f"; largest loss {max(c.ms['traced'] - c.ms['run'] for c in cases):.4f} ms; "
          f"slower {sum(c.ms['traced'] > c.ms['run'] for c in cases)}, faster {sum(c.ms['traced'] < c.ms['run'] for c in cases)}")
    print("  traced against plan: slower", sum(c.ms["traced"] > c.ms["plan"] for c in cases), "faster", sum(c.ms["traced"] < c.ms["plan"] for c in cases))
    print("  again/run per case:", tail([c.ms["again"] / c.ms["run"] for c in cases]))
    print("  objects against run:", ", ".join(f"{w} {objects[w] / objects['run']:.3f}" for w in WAYS[1:]))


def main() -> None:
    for name in SETS:
        show(Path(sys.argv[1]), name)


if __name__ == "__main__":
    main()
