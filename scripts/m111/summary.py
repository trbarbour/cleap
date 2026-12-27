#!/usr/bin/env python3
"""Step M111: the tables of doc/reports/REPORT-M111.md, from the raw data.

    summary.py DIR        prints what stands in summary.txt. It fails where a count isn't proportional to the size."""
import sys
from pathlib import Path


def rows(path: Path) -> list[list[str]]:
    return [x.split("\t") for x in path.read_text().splitlines()]


here = Path(sys.argv[1])
counts = rows(here / "count.tsv") + rows(here / "calls.tsv")
times = {(r[1], int(r[2])): int(r[3]) for r in rows(here / "times.tsv")}
PLACES = ("kernel", "meta, smart", "meta, plain", "compiled")
got: dict[tuple[str, str], dict[int, tuple[int, int]]] = {}
beats: dict[tuple[str, str], tuple[int, int]] = {}
for r in counts:
    if r[3] == "stuck":
        got[r[1], r[0]] = {}
        continue
    n = int(r[2])
    got.setdefault((r[1], r[0]), {})[n] = (int(r[3]), int(r[4]))
    if len(r) > 5 and n == 400:
        beats[r[1], r[0]] = (int(r[5]), int(r[6]))


def searches(way: str, place: str) -> str:
    """Steps and calls of the test, each in searches: rounded, since `n + 0` costs one step more."""
    if (way, place) not in got:
        return "-"
    d = got[way, place]
    if not d:
        return "stuck"
    small, large = ([round(c / n) for c in d[n]] for n in (200, 400))
    assert small == large and all(abs(c - n * k) <= 1 for n in d for c, k in zip(d[n], small)), (way, place)
    unseen = place == "compiled" and way in ("sameTest", "provedTest")
    return f"{small[0]} / {'?' if unseen else small[1]}"


print("Steps of a search and calls of the test, both divided by the numbers looked at. The same at both sizes.")
print(f"{'':36}" + "".join(f"{p:>14}" for p in PLACES) + f"{'time':>8}{'kernel':>18}{'meta, plain':>18}")
for way in dict.fromkeys(w for w, _ in got):
    ratio = f"{times[way, 20000] / times['oneField', 20000]:.2f}" if (way, 20000) in times else "-"
    cost = "".join(f"{f'{b / 1000:,.0f}k, {t / 1000:.0f} ms':>18}" if (b := beats.get((way, p), (0, 0))[0]) and (t := beats[way, p][1]) else f"{'-':>18}" for p in ("kernel", "meta, plain"))
    print(f"{way:36}" + "".join(f"{searches(way, p):>14}" for p in PLACES) + f"{ratio:>8}{cost}")
print("\ntime: compiled, 20,000 numbers, against `oneField`. The last two columns: heartbeats and time for 400 numbers.\n?: the compiler put the test into another one, and those calls can't be counted.")
