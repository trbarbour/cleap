#!/usr/bin/env python3
"""Step M112: medians of the three runs, for each set and way, and for each made derivation.

    summary.py DIR"""

import sys
from pathlib import Path
from statistics import median
from typing import Final

SETS: Final = ["known", "fresh", "wide", "m45", "thousands", "doubled"]
CHECKS: Final = ["list", "tree", "given", "near"]
TIMES: Final = ["writeList", "writeTree", *CHECKS]

Row = dict[str, float]
Key = tuple[str, str, int]


def read(path: Path) -> list[tuple[Key, Row]]:
    head, *lines = [line.split("\t") for line in path.read_text(encoding="utf-8").splitlines()]
    assert head == ["name", "way", "lines", *TIMES], path
    return [((cells[0], cells[1], int(cells[2])), {t: int(c) / 1e6 for t, c in zip(TIMES, cells[3:], strict=True)}) for cells in lines]


def medians(out: Path, name: str) -> list[tuple[Key, Row]]:
    runs = [read(out / f"{name}.{i}") for i in (1, 2, 3)]
    assert [k for k, _ in runs[0]] == [k for k, _ in runs[1]] == [k for k, _ in runs[2]], f"{name}: the runs differ"
    return [(rows[0][0], {t: median(r[t] for _, r in rows) for t in TIMES}) for rows in zip(*runs, strict=True)]


def main() -> None:
    out = Path(sys.argv[1])
    print("Short derivations. ms, sums of medians; ratio to list; slower by more than a tenth; largest ratio")
    for name in SETS:
        rows = medians(out, name)
        for way in ("finder", "carried"):
            mine = [(k, r) for k, r in rows if k[1] == way]
            if not mine:
                continue
            sizes = sorted(k[2] for k, _ in mine)
            total = {t: sum(r[t] for _, r in mine) for t in TIMES}
            print(f"{name} {way}: {len(mine)} derivations, lines {sizes[0]} to {sizes[-1]}, median {median(sizes):g}; list {total['list']:.0f} ms; write {total['writeList']:.1f} as a list, {total['writeTree']:.1f} as a tree")
            for c in CHECKS[1:]:
                ratios = [r[c] / r["list"] for _, r in mine]
                print(f"    {c:6} {total[c]:8.0f} ms  {total[c] / total['list']:.2f}  slower in {sum(x > 1.1 for x in ratios)}, faster in {sum(x < 1 / 1.1 for x in ratios)}, largest {max(ratios):.2f}")
    print("Made derivations, ms")
    print(f"{'lines':>6} {'shape':8}" + "".join(f"{t:>11}" for t in TIMES))
    for (_, shape, count), r in medians(out, "long"):
        print(f"{count:6} {shape:8}" + "".join(f"{r[t]:11.2f}" for t in TIMES))


if __name__ == "__main__":
    main()
