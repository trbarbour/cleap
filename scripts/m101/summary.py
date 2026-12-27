#!/usr/bin/env python3
"""Step M101: counts and times of the runs of `m101`.

    summary.py DIR

The columns are explained in PROTOCOL.md. All but the times must be the same in the three runs."""
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median
from typing import NamedTuple

SETS = ("known", "fresh", "wide", "m45", "thousands", "doubled", "doubled1000")
WAYS = ("last", "copied", "shared", "direct")


class Counts(NamedTuple):
    picks: int
    last: int
    lines: int
    names: int
    several: int
    again: int
    lines1: int
    names1: int
    several1: int
    again1: int
    same: bool


class Times(NamedTuple):
    prune: float
    check: float
    check1: float
    kernel: float
    kernel1: float
    within: float


def read(path: Path) -> dict[tuple[str, str], tuple[Counts, Times]]:
    out: dict[tuple[str, str], tuple[Counts, Times]] = {}
    for text in path.read_text().splitlines()[1:]:
        name, way, *cells = text.split("\t")
        out[name, way] = (Counts._make([*map(int, cells[:10]), cells[10] == "true"]), Times._make(map(int, cells[11:])))
    return out


def main() -> None:
    where = Path(sys.argv[1])
    for name in SETS:
        runs = [read(where / f"{name}.{k}") for k in (1, 2, 3)]
        assert all({k: v[0] for k, v in run.items()} == {k: v[0] for k, v in runs[0].items()} for run in runs), name
        ways: dict[str, list[tuple[Counts, Times]]] = defaultdict(list)
        for key, (counts, _) in runs[0].items():
            ways[key[1]].append((counts, Times(*(median(xs) for xs in zip(*(run[key][1] for run in runs), strict=True)))))
        print(f"\n== {name}: {len(ways['shared'])} cases")
        for way in WAYS:
            rows = ways[way]
            cs = [c for c, _ in rows]
            gap = [(c, t) for c, t in rows if c.lines1 < c.lines]

            def total(column: str) -> int:
                return sum(getattr(c, column) for c in cs)

            print(f"  {way}: {len(rows)} derivations, planned rows {total('picks')}, lines {total('lines')} -> {total('lines1')}, unused in {len(gap)} (most {max([c.lines - c.lines1 for c in cs], default=0)}); "
                  f"named {total('names')} -> {total('names1')}, several times {total('several')} -> {total('several1')}, said again {total('again')} -> {total('again1')}")
            print(f"    after pruning the same as `shared`: {total('same')}")

            def ms(column: str, over: list[tuple[Counts, Times]]) -> float:
                return sum(float(getattr(t, column)) for _, t in over) / 1e6

            print(f"    ms, all: pruning {ms('prune', rows):.2f}, check {ms('check', rows):.2f} -> {ms('check1', rows):.2f}, kernel {ms('kernel', rows):.0f} -> {ms('kernel1', rows):.0f}, pruning in the kernel {ms('within', rows):.0f}")
            if gap:
                print(f"    ms, where lines go: kernel {ms('kernel', gap):.0f} -> {ms('kernel1', gap):.0f}, pruning in the kernel {ms('within', gap):.0f}; slower after pruning in {sum(t.kernel1 > t.kernel for _, t in gap)} of {len(gap)}")


if __name__ == "__main__":
    main()
