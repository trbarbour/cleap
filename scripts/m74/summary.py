#!/usr/bin/env python3
"""Step M74: the table of doc/reports/REPORT-M74.md, from the raw data.

    summary.py DIR     prints what stands in summary.txt

Milliseconds, the median of three: to elaborate the request, to build statement and proof, for the kernel, to make the text."""
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median


def short(n: int) -> str:
    return f"{n:,}" if n < 10 ** 9 else "10^30"


def main(here: Path) -> None:
    runs: dict[tuple[int, str, str], list[tuple[str, list[int]]]] = defaultdict(list)
    for size, name, way, text, times in (x.split("\t") for x in (here / "raw.tsv").read_text().splitlines()):
        runs[int(size), name, way].append((text, [int(t) for t in times.split()]))
    print(f"{'N':>8} {'request':14} {'way':8} {'elaborate':>10} {'build':>8} {'kernel':>10} {'print':>8}  ends with")
    ends: dict[tuple[int, str], set[str]] = defaultdict(set)
    for (n, name, way), rows in runs.items():
        done = [t for _, t in rows if t]
        texts = {x for x, t in rows}
        what = " / ".join(sorted("result" if "result" in x else x for x in texts))
        cells = [median(t[i] for t in done) / 1000 for i in range(len(done[0]))] if done else []
        line = f"{cells[0]:39,.1f} {'':8}" if way == "show" and cells else " ".join(f"{c:{w},.1f}" for c, w in zip(cells, (10, 8, 10, 8))) if cells else " " * 39
        print(f"{short(n):>8} {name:14} {way:8} {line}  {what}")
        if done and way != "show":
            ends[n, name] |= texts
    print("requests on which the ways that end, end alike:", sum(len(x) == 1 for x in ends.values()), "of", len(ends))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
