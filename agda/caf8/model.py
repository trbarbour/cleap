#!/usr/bin/env python3
"""What the split audit would do to the whole Agda check on GitHub: a prediction (doc/reports/REPORT-CAF8.md, section 6).

    model.py [--seed N]     reads recorded/hosted.tsv and recorded/time.tsv

A run on GitHub lasts as long as its longest job. The times of the jobs are those of finished runs. A job of the split audit is
taken to need a fixed time for its machine and toolchain, and of the rest the share that it had here. In the first model both
jobs run on machines as fast as the one that did the audit in that run. In the second each has the speed of a machine
drawn from all runs, since the longer of two jobs is more often on a slow one.
"""
from __future__ import annotations

import argparse
import random
import statistics
from collections.abc import Callable, Mapping, Sequence
from pathlib import Path
from typing import Final

RECORDED: Final = Path(__file__).resolve().parent / "recorded"
SOURCES: Final = ("modules", "studies1", "studies2")    # the jobs that CAF7's runner shortens
SETUPS: Final = (30, 60, 120)                           # seconds for the machine and the toolchain, in which the share plays no part
RUNNER: Final = (60, 120, 150)                          # seconds that the runner saves; here it saved 115 and 136
VERDICT: Final = 20                                     # another machine, a checkout and the verdict itself
DRAWS: Final = 200
Run = Mapping[str, float]


def table(name: str) -> list[dict[str, str]]:
    head, *lines = [l.split("\t") for l in (RECORDED / name).read_text(encoding="utf-8").splitlines()]
    return [dict(zip(head, l, strict=True)) for l in lines]


def shares() -> tuple[float, float]:
    """Of the gate's time here, by the medians."""
    rows = table("time.tsv")
    median = {what: statistics.median(float(r["seconds"]) for r in rows if r["what"] == what) for what in ("gate", "job 1", "job 2")}
    return median["job 1"] / median["gate"], median["job 2"] / median["gate"]


def length(run: Run, audit: float, saved: float) -> float:
    rest = max(t - (saved if job in SOURCES else 0) for job, t in run.items() if job != "roots")
    return max(rest, audit)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=8)
    rng = random.Random(ap.parse_args().seed)
    runs: list[Run] = [{k: float(v) for k, v in r.items() if k not in ("started", "head", "run")} for r in table("hosted.tsv")]
    roots = [r["roots"] for r in runs]
    f = shares()
    now = [max(r.values()) for r in runs]
    last = [max(r, key=lambda j: r[j]) for r in runs]
    print(f"{len(runs)} runs; the jobs need {f[0]:.0%} and {f[1]:.0%} of the audit's time")
    print("last job now: " + ", ".join(f"{j} {last.count(j)}" for j in sorted(set(last))))
    print(f"{'':44}   mean  median  no gain in")

    def line(name: str, ends: Sequence[float]) -> None:
        copies = len(ends) // len(now)
        none = sum(e >= n for e, n in zip(ends, now * copies)) / copies
        print(f"{name:44} {statistics.mean(ends):6.0f}  {statistics.median(ends):6.0f}  {none:4.0f} of {len(now)}")

    def split(speed: Callable[[Run], float], setup: float) -> Callable[[Run], float]:
        return lambda run: max(setup + share * max(speed(run) - setup, 0) for share in f) + VERDICT
    line("as it was", now)
    for saved in RUNNER:
        line(f"the runner alone, saving {saved} s", [length(r, r["roots"], saved) for r in runs])
    for setup in SETUPS:
        same = split(lambda r: r["roots"], setup)
        drawn = split(lambda r: rng.choice(roots), setup)
        for name, audit, copies in (("same machines", same, 1), ("machines drawn", drawn, DRAWS)):
            for saved in (0, *RUNNER):
                what = f"split, setup {setup} s, {name}" + (f", runner {saved} s" if saved else "")
                line(what, [length(r, audit(r), saved) for _ in range(copies) for r in runs])


if __name__ == "__main__":
    main()
