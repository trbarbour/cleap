#!/usr/bin/env python3
"""Step M81: the tables of doc/reports/REPORT-M81.md, from the raw data.

    summary.py DIR          prints what stands in summary.txt
    summary.py DIR slow     only the keys of the client requests that are timed again: where `shown` or `exact` is over 30 ms slower than `today`, or `shown` needs evidence

Times are in milliseconds: the median, the 95th percentile, the most."""
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path
from statistics import median

ARMS = ("today", "exact", "core", "shown")
STEPS = ("elaborate", "read by Meta", "seek the evidence", "statement", "kernel", "the whole record again")


@dataclass(frozen=True)
class Timed:
    how: str
    total: float
    steps: tuple[float, ...]
    text: str
    path: str


Runs = dict[tuple[str, str], list[Timed]]


def timed(*paths: Path) -> Runs:
    out: Runs = defaultdict(list)
    for path in paths:
        for x in path.read_text().splitlines() if path.exists() else []:
            r = x.split("\t")
            if r[0] == "RUN":
                out[r[2], r[3]].append(Timed(r[4], int(r[5]) / 1000, tuple(int(t) / 1000 for t in r[6].split()), r[7], r[8]))
    return out


def total(runs: Runs, k: str, a: str) -> float:
    return median(t.total for t in runs[k, a])


def spread(xs: Iterable[float]) -> str:
    ys = sorted(xs)
    return f"{median(ys):8,.0f} {ys[max(0, -(-95 * len(ys) // 100) - 1)]:8,.0f} {ys[-1]:8,.0f}   total {sum(ys) / 1000:7.1f} s"


def keys_of(runs: Runs) -> list[str]:
    return sorted({k for k, _ in runs})


def table(name: str, runs: Runs) -> None:
    keys = keys_of(runs)
    print(f"\n{name}: {len(keys)} requests")
    for a in ARMS:
        print(f"  {a:6} {dict(Counter(runs[k, a][0].how for k in keys))}")
    both = [k for k in keys if all(t.how == "shown" for a in ARMS for t in runs[k, a])]
    print(f"  shown by all: {len(both)}, with one message: {sum(len({t.text for a in ARMS for t in runs[k, a]}) == 1 for k in both)}")
    for a in ARMS:
        print(f"  {a:6} {spread(total(runs, k, a) for k in both)}")
    for a in ("exact", "core", "shown"):
        lost = sorted(((total(runs, k, a) - total(runs, k, "today"), k) for k in both), reverse=True)
        print(f"  {a}: slower than today on {sum(d > 0 for d, _ in lost)}, by over 100 ms on {sum(d > 100 for d, _ in lost)}; the worst:")
        for d, k in lost[:5]:
            print(f"    {d:+8,.0f} of {total(runs, k, 'today'):8,.0f}  {k}  ({runs[k, a][0].path}, {len(runs[k, a])} runs)")
    for i, step in enumerate(STEPS):
        print(f"  shown: {step:24} {spread(median(t.steps[i] for t in runs[k, 'shown']) for k in both)}")
    for path in sorted({runs[k, "shown"][0].path for k in both}):
        ks = [k for k in both if runs[k, "shown"][0].path == path]
        print(f"  confirmed by {path:9} {len(ks):4} requests; seconds by arm:", *(f"{a} {sum(total(runs, k, a) for k in ks) / 1000:.1f}" for a in ARMS))


def controls(path: Path) -> None:
    print("\nControls: the changed part, how it is confirmed, what the kernel says")
    count = Counter(tuple(x.split("\t")[2:5]) for x in path.read_text().splitlines())
    for (part, way, verdict), n in sorted(count.items()):
        print(f"  {part:22} {way:9} {verdict:9} {n}")


if __name__ == "__main__":
    here = Path(sys.argv[1])
    if sys.argv[2:] == ["slow"]:
        first = timed(here / "client.tsv")
        print(*(k for k in keys_of(first) if first[k, "shown"][0].path != "answer" or any(total(first, k, a) - total(first, k, "today") > 30 for a in ("exact", "shown"))), sep="\n")
    else:
        # `shown` was changed after the four rounds, for the requests that need evidence (PROTOCOL.md): only their later rounds count
        runs, later = timed(here / "client.tsv"), timed(here / "repeats.tsv")
        for (k, a), ts in later.items():
            runs[k, a] = ts if later[k, "shown"][0].path != "answer" else runs[k, a] + ts
        table("Client, all rounds that count", runs)
        table("Generated", timed(here / "generated.tsv"))
        controls(here / "controls.tsv")
