#!/usr/bin/env python3
"""Step I35: made-up traffic through batch.py, for what one recorded round can't show (doc/TASK-I35.md section 4).

Everything here is modelled. A run takes RUN minutes and EACH more for every further member, as in replay.py; a cold cache,
or machines that are short, makes it longer. Seeds are fixed, so the tables come out the same. Prints Markdown, in under a
minute. Usage: scripts/i35/perf.py
"""
from __future__ import annotations

import random
import statistics
import sys
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final, Literal

sys.path.insert(0, str(Path(__file__).resolve().parent))
import batch                                  # noqa: E402
from batch import Entry, Params               # noqa: E402
from model import Host, drive, entry, judge   # noqa: E402

RUN: Final = 11.0        # minutes from choosing a change to its landing: this round's median, all told
EACH: Final = 1.0
CHANGES: Final = 48
SEEDS: Final = 12
WORKERS: Final = 4
Traffic = Literal["sparse", "bursty", "saturated"]


@dataclass(frozen=True)
class Case:
    traffic: Traffic
    size: int
    wait: int                       # minutes
    fits: float = 1.0               # the chance that two given changes may share a batch
    fails: float = 0.0              # the chance that a change fails on the newer main
    clustered: bool = False         # ... the failures come next to each other
    clash: float = 0.0              # the chance that two given changes fail only together
    run: float = RUN
    each: float = EACH


@dataclass(frozen=True)
class Out:
    wait: tuple[float, ...]         # minutes from readiness to landing, of what landed
    first: float
    last: float
    per_hour: float                 # landed in each hour that the queue was busy
    runs: int
    landed: int


def arrivals(traffic: Traffic, rng: random.Random) -> tuple[Entry, ...]:
    t, out = 0.0, []
    for n in range(1, CHANGES + 1):
        if traffic == "sparse":
            t += rng.expovariate(1 / 1500)            # one every 25 minutes: the queue is mostly idle
        elif traffic == "bursty":
            t = 7200.0 * ((n - 1) // 12) + rng.uniform(0, 600)     # twelve within 10 minutes, every two hours
        out.append(entry(n, t))
    return tuple(out)


def one(x: tuple[Case, int]) -> Out:
    c, seed = x
    rng = random.Random(seed)
    es = arrivals(c.traffic, rng)
    order = [e.pr for e in sorted(es, key=batch.age)]
    k = round(c.fails * CHANGES)
    start = rng.randrange(CHANGES)
    red = frozenset(order[(start + i) % CHANGES] for i in range(k)) if c.clustered else frozenset(n for n in order if rng.random() < c.fails)
    pairs = [frozenset((a, b)) for a in order for b in order if a < b]
    clash = frozenset(p for p in pairs if rng.random() < c.clash)
    apart = frozenset(p for p in pairs if rng.random() >= c.fits)
    host = Host(lambda t: bool(t & red) or any(p <= t for p in clash), es, lambda b: c.run + c.each * (len(b.prs) - 1))
    j = drive(host, Params(c.size, 60.0 * c.wait, 0),
              lambda ms, e: "apart" if any(frozenset((m.pr, e.pr)) in apart for m in ms) else None)
    judge(host, j)
    ready = {e.pr: e.ready for e in es}
    landed: dict[int, float] = {}
    for m in host.moves:
        for n in host.trees[m.after] - landed.keys():
            landed[n] = m.at
    waits = tuple(sorted((t - ready[n]) / 60 for n, t in landed.items()))
    busy = sum(c.run + c.each * (len(t) - 1) for t in host.tests)
    return Out(waits, min(landed.values()) / 60, max(landed.values()) / 60, 60 * len(landed) / busy, len(host.tests), len(landed))


def line(outs: list[Out]) -> str:
    waits = sorted(w for o in outs for w in o.wait)
    q = [waits[max(0, -int(-p * len(waits) // 1) - 1)] for p in (.5, .95, 1.0)]
    return f"{q[0]:.0f} / {q[1]:.0f} / {q[2]:.0f} | {statistics.mean(o.per_hour for o in outs):.1f} | {sum(o.runs for o in outs) / sum(o.landed for o in outs):.2f}"


def expected(n: int, p: float, run: float = RUN, each: float = EACH) -> tuple[float, float]:
    """Tests and minutes that a batch of n is expected to take in all, when each member fails by itself with chance p. A
    group is tested if it is the whole batch, or the group that it is half of failed: that has the chance 1 - (1-p)^size."""
    def below(size: int) -> tuple[float, float]:
        if size == 1:
            return 0.0, 0.0
        split = 1 - (1 - p) ** size
        a, b = size // 2, size - size // 2
        (ta, ma), (tb, mb) = below(a), below(b)
        return split * 2 + ta + tb, split * (2 * run + each * (size - 2)) + ma + mb
    t, m = below(n)
    return 1 + t, run + each * (n - 1) + m


def break_even(n: int, run: float = RUN, each: float = EACH) -> float:
    """The failure chance at which a batch of n takes as long as its members one after another."""
    lo, hi = 0.0, 1.0
    if expected(n, 0.0, run, each)[1] >= n * run:
        return 0.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if expected(n, mid, run, each)[1] < n * run else (lo, mid)
    return lo


def main() -> int:
    assert expected(8, 1.0)[0] == batch.most_tests(8) and expected(8, 0.0)[0] == 1
    grid = [Case(t, s, w) for t in ("sparse", "bursty", "saturated") for s, w in ((1, 0), (2, 0), (4, 0), (8, 0), (8, 1), (8, 5), (8, 10))]
    b = Case("saturated", 8, 5)
    adverse: list[tuple[str, Case]] = [
        ("nothing fails", b), ("3% fail", replace(b, fails=.03)), ("10% fail", replace(b, fails=.1)), ("10% fail, next to each other", replace(b, fails=.1, clustered=True)),
        ("25% fail", replace(b, fails=.25)), ("25% fail, next to each other", replace(b, fails=.25, clustered=True)),
        ("1 pair in 200 clashes", replace(b, clash=.005)), ("1 pair in 50 clashes", replace(b, clash=.02)),
        ("two changes in three fit", replace(b, fits=.67)), ("one in three fits", replace(b, fits=.33)), ("one in ten fits", replace(b, fits=.1)),
        ("one in three fits, 10% fail", replace(b, fits=.33, fails=.1)),
        ("cold caches: a run of 17 min", replace(b, run=17.0)), ("short of machines: 4 min for every further member", replace(b, each=4.0))]
    cases = grid + [c for _, c in adverse] + [replace(c, size=1, wait=0) for _, c in adverse]
    jobs = [(c, seed) for c in dict.fromkeys(cases) for seed in range(SEEDS)]
    with ProcessPoolExecutor(WORKERS) as pool:
        got = dict(zip(jobs, pool.map(one, jobs, chunksize=4)))

    def outs(c: Case) -> list[Out]:
        return [got[c, seed] for seed in range(SEEDS)]
    print(f"{CHANGES} changes, {SEEDS} draws each.\n\n| Traffic | Size, wait | Wait: median / 95% / longest | Landed per busy hour | Runs per landing |\n|---|---|---|---:|---:|")
    for c in grid:
        print(f"| {c.traffic} | {c.size}, {c.wait} min | {line(outs(c))} |")
    print("\n| Saturated, 8 and 5 min | Batches: wait, landed per busy hour, runs per landing | | | One at a time: wait, landed per busy hour, runs per landing | | |\n|---|---|---:|---:|---|---:|---:|")
    for name, c in adverse:
        print(f"| {name} | {line(outs(c))} | {line(outs(replace(c, size=1, wait=0)))} |")
    print("\n| Batch of | Tests at 0 / 3 / 10 / 30% | Minutes at 0 / 3 / 10 / 30% | One at a time | Equal at | ... with 4 min each | ... with 8 min each |\n|---|---|---|---:|---:|---:|---:|")
    for n in (2, 3, 4, 6, 8):
        e = [expected(n, p) for p in (0, .03, .1, .3)]
        print(f"| {n} | {' / '.join(f'{t:.1f}' for t, _ in e)} | {' / '.join(f'{m:.0f}' for _, m in e)} | {n * RUN:.0f} | "
              f"{' | '.join(f'{break_even(n, each=x):.0%}' for x in (EACH, 4.0, 8.0))} |")
    return 0


if __name__ == "__main__":
    sys.exit(main())
