#!/usr/bin/env python3
"""Step M50: the tables of doc/reports/REPORT-M50.md, from the raw data.

    summary.py DIR     prints what stands in summary.txt"""
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from statistics import median

EMPTY = "empty"


@dataclass(frozen=True)
class Line:
    kind: str
    shape: str
    size: int
    way: str
    how: str
    kilobytes: int
    build: int = 0
    kernel: int = 0
    objects: int = 0
    nodes: int = 0
    unfolded: int = 0
    top: str = ""


def read(path: Path) -> tuple[int, list[Line]]:
    """The size of a process with only the imports, and the lines."""
    lines: list[Line] = []
    empty = 0
    for x in path.read_text().splitlines():
        kind, shape, size, way, how, _, kilobytes, *rest = x.split("\t")
        if kind == EMPTY:
            empty = int(kilobytes)
        elif how == "checked":
            build, kernel, objects, nodes, unfolded, top = rest
            lines.append(Line(kind, shape, int(size), way, how, int(kilobytes), int(build), int(kernel), int(objects), int(nodes), int(unfolded), top))
        else:
            lines.append(Line(kind, shape, int(size), way, "over 60 s" if how == "over" else "over the memory" if "alloc" in how or "memory" in how else how, int(kilobytes)))
    return empty, lines


def short(m: int) -> str:
    return f"{m:,}" if m < 10**7 else f"about 2^{m.bit_length() - 1}"


def show(empty: int, lines: list[Line]) -> None:
    for x in lines:
        cost = f"{x.kernel / 1000:9.1f} ms kernel {x.build / 1000:6.2f} ms build {x.objects:5} objects {x.nodes:6} nodes {x.unfolded:7,} unfolded" if x.how == "checked" else f"{x.how:>12}"
        print(f"  {x.kind:10} {x.shape:11} {short(x.size):>12} {x.way:8} {cost} {(x.kilobytes - empty) / 1024:6.0f} MB   {x.top.split(' ')[0]}")


def points(path: Path) -> None:
    all_ = [x.split("\t") for x in path.read_text().splitlines()]
    far = [x for x in all_ if x[0].startswith("L:")]
    old = [x for x in all_ if not x[0].startswith("L:")]
    for title, part in (("the sets of step M34", old), ("far", far)):
        print(f"\n{title}: {len(part)} points; kernel, ms: median, 95%, 99%, most, total")
        for way, i in (("today", 3), ("numbers", 4)):
            ts = sorted(int(x[i]) / 1000 for x in part)
            at = [ts[-(-p * len(ts) // 100) - 1] for p in (95, 99)]
            print(f"  {way:8} {median(ts):8.1f} {at[0]:8.1f} {at[1]:8.1f} {ts[-1]:8.1f} {sum(ts) / 1000:8.1f} s")
        ratio = sorted(int(x[4]) / int(x[3]) for x in part)
        slower = [x for x in part if int(x[4]) > int(x[3])]
        print(f"  numbers / today: median {median(ratio):.2f}, 95% {ratio[-(-95 * len(ratio) // 100) - 1]:.2f}; slower on {len(slower)}, by {max((int(x[4]) - int(x[3]) for x in slower), default=0) / 1000:.1f} ms at most")
    biggest = max(all_, key=lambda x: int(x[2]))
    print(f"\nthe largest number, {int(biggest[2]):,} in {biggest[0]}: today {int(biggest[3]) / 1000:.0f} ms, numbers {int(biggest[4]) / 1000:.0f} ms")


def main(here: Path) -> None:
    empty, lines = read(here / "sizes.tsv")
    print("outcomes", dict(Counter((x.way, x.how) for x in lines)))
    show(empty, lines)
    small = [(x.shape, x.size, x.kernel - y.kernel) for x in lines for y in lines
             if x.way == "numbers" and y.way == "today" and x.kind == y.kind == "found" and (x.shape, x.size) == (y.shape, y.size) and x.size <= 1000 and y.how == "checked"]
    shape, size, more = max(small, key=lambda t: t[2])
    print(f"\nup to 1,000 numbers takes at most {more / 1000:.1f} ms longer than today ({shape}, {size})")
    at = {x.size: x.kernel for x in lines if (x.kind, x.shape, x.way) == ("found", "chain", "numbers")}
    print(f"numbers on chain: {at[1] / 1000:.1f} ms at 1, {at[10**30] / 1000:.1f} ms at 10^30, {at[2**1000] / 1000:.1f} ms at 2^1000")
    counts = [(x.size, x.kernel, x.unfolded) for x in lines if (x.shape, x.way, x.how) == ("one", "today", "checked")]
    (m0, t0, u0), (m1, t1, u1) = counts[0], counts[-1]
    print(f"today on one: {(t1 - t0) / (m1 - m0):.0f} microseconds and {(u1 - u0) / (m1 - m0):.1f} unfoldings for each unit of the number")
    print("\nwhere today's check ends, with 13 GB")
    show(*read(here / "wider.tsv"))
    points(here / "replay.tsv")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
