#!/usr/bin/env python3
"""Step M82: the tables of doc/reports/REPORT-M82.md, from the raw data.

    summary.py DIR     prints what stands in summary.txt

Times are in milliseconds, before and after the change."""
import sys
from collections import defaultdict
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from pathlib import Path
from statistics import median

SIDES = ("before", "after")


@dataclass(frozen=True)
class Timed:
    how: str
    whole: float
    read: float
    kernel: float
    text: str
    kind: str


Runs = dict[tuple[str, str], list[Timed]]
PARTS: tuple[tuple[str, Callable[[Timed], float]], ...] = (("whole", lambda t: t.whole), ("reading", lambda t: t.read), ("kernel", lambda t: t.kernel))


def timed(*paths: Path) -> Runs:
    out: Runs = defaultdict(list)
    lines = [x for p in paths if p.exists() for x in p.read_text().splitlines()]
    for side, _, key, _, how, whole, steps, text, *kind in (x.split("\t") for x in lines):
        parts = [int(x) / 1000 for x in steps.split()] or [0.0] * 4
        out[key, side].append(Timed(how, int(whole) / 1000, parts[0], parts[2], text, kind[0] if kind else ""))
    return out


def spread(xs: Iterable[float]) -> str:
    ys = sorted(xs)
    return f"{median(ys):8,.0f} {ys[max(0, -(-95 * len(ys) // 100) - 1)]:8,.0f} {ys[-1]:8,.0f}   total {sum(ys) / 1000:7.1f} s"


def table(name: str, runs: Runs) -> None:
    keys = sorted({k for k, _ in runs})
    print(f"\n{name}: {len(keys)} requests. Median, 95th percentile, most, of each request's median")
    shown = {s: {k for k in keys if all(t.how == "shown" for t in runs[k, s])} for s in SIDES}
    print(f"  shown: {len(shown['before'])} before, {len(shown['after'])} after")
    both = sorted(shown["before"] & shown["after"])
    print(f"  shown by both with one message: {sum(len({t.text for s in SIDES for t in runs[k, s]}) == 1 for k in both)} of {len(both)}")
    for part, f in PARTS:
        for s in SIDES:
            print(f"  {part:8} {s:7} {spread(median(map(f, runs[k, s])) for k in both)}")
    delta = {k: median(t.whole for t in runs[k, "after"]) - median(t.whole for t in runs[k, "before"]) for k in both}
    order = sorted(both, key=delta.__getitem__)
    print(f"  over 100 ms slower: {sum(d > 100 for d in delta.values())}; over 100 ms faster: {sum(d < -100 for d in delta.values())}")
    for k in order[:5] + order[-5:]:
        print(f"    {delta[k]:+9,.0f} ms  of {median(t.whole for t in runs[k, 'before']):8,.0f}  {k}")


if __name__ == "__main__":
    here = Path(sys.argv[1])
    client, made = timed(here / "client.tsv", here / "again.tsv"), timed(here / "generated.tsv")
    table("Client, three rounds, and eight more of the requests timed again", client)
    table("Generated", made)
    print("\nwide:80, each pair of runs (whole, kernel)")
    for key in sorted({k for k, _ in made if k.startswith("wide:80(")}):
        for b, a in zip(made[key, "before"], made[key, "after"]):
            print(f"  {key:16} {b.whole:9,.0f} -> {a.whole:9,.0f}   {b.kernel:9,.0f} -> {a.kernel:9,.0f}")
    print("\nClient, by the kind of reply: requests, seconds before and after")
    for kind in sorted({t[0].kind for t in client.values()}):
        keys = [k for (k, s), t in client.items() if s == "before" and t[0].kind == kind]
        print(f"  {kind:16} {len(keys):4}", *(f"{sum(median(t.whole for t in client[k, s]) for k in keys) / 1000:8.1f}" for s in SIDES))
    if (here / "again.tsv").exists():
        table("Timed again, eight rounds", timed(here / "again.tsv"))
