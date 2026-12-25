#!/usr/bin/env python3
"""Step I36: the tables of doc/reports/REPORT-I36.md, as Markdown. No network, no git; about nine minutes on four cores.

    scripts/i36/study.py            all tables
    scripts/i36/study.py quick      the same with 8 draws instead of 100, about a minute
"""
from __future__ import annotations

import itertools
import math
import statistics
import sys
from collections.abc import Callable, Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, replace
from fractions import Fraction
from pathlib import Path
from typing import Final

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pilot                                                                      # noqa: E402
from pilot import (AUDIT, COMPATIBLE, OPEN, PILOT, SERIAL, SHAREABLE, STREAMS,    # noqa: E402
                   Failures, Outcome, Policy, Price, Round, World)
from replay import quantile                                                       # noqa: E402

WORKERS: Final = 4
CHANCES: Final = (0.0, 0.02, 0.05, 0.10)
SWEEP: Final = (0.0, 0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.40)
LISTS: Final = replace(PILOT, name="pilot, but the generated lists may be shared", rule="generated")

# What each figure rests on is in section 4 of the report; `calibration` prints it.
LOW: Final = Price("low", each=30.0)
MIDDLE: Final = Price("middle", each=60.0, mixed=60.0, lost=64.0)
HIGH: Final = Price("high", each=180.0, mixed=189.0, lost=142.0)
TODAY: Final = Price("middle, with today's queue and I37's 72 s", each=60.0, mixed=60.0, lost=64.0, around=84.0, saved=72.0)
PRICES: Final = (LOW, MIDDLE, HIGH, TODAY)


@dataclass(frozen=True)
class Job:
    round_: str
    policy: Policy
    chance: float
    kind: Failures
    seed: int
    price: Price
    stretch: float = 1.0


@dataclass(frozen=True)
class Brief:
    """What the tables need of an Outcome. Times in minutes; a wait begins at the change's readiness."""
    landed: dict[int, float]
    verdict: dict[int, float]             # landed or returned, whichever came
    arrivals: int
    returned: int
    stranded: int
    runs: int
    sizes: tuple[int, ...]                # of the batches as they were formed
    left: int                             # changes that were ready and were left out of a batch at least once
    busy: float
    queue: float
    main: float
    own: float

    def everyone(self, q: float) -> float:
        """The wait that a share q of all arrivals didn't exceed; infinite if fewer than that landed at all."""
        return quantile([*self.landed.values(), *[math.inf] * (self.arrivals - len(self.landed))], q)


def stretched(r: Round, by: float) -> Round:
    """The same changes, arriving over a longer time."""
    if by == 1:
        return r
    return replace(r, name=f"{r.name}×{by}", changes=tuple(replace(c, ready=c.ready * by, word=c.ready * by + (c.word - c.ready)) for c in r.changes))


def brief(r: Round, o: Outcome) -> Brief:
    def wait(at: dict[int, float]) -> dict[int, float]:
        return {n: (t - r.of[n].ready) / 60 for n, t in at.items()}
    left = frozenset(n for f in o.formed if len(f.members) > 1 for n in f.left)
    return Brief(wait(o.landed), wait(o.landed | o.returned), len(r.changes), len(o.returned), len(o.stranded), len(o.tests),
                 tuple(len(f.members) for f in o.formed), len(left), o.busy / 60, o.queue_minutes, o.main_minutes, o.own_minutes)


def run(j: Job) -> Brief:
    base = pilot.rounds()[j.round_]
    world = pilot.draw(base, j.chance, j.kind, j.seed) if j.seed >= 0 else World()       # drawn before the policy is known
    r = stretched(base, j.stretch)
    return brief(r, pilot.replay(r, j.policy, world, j.price))


class Bench:
    """Runs jobs side by side, each once."""
    def __init__(self) -> None:
        self.pool = ProcessPoolExecutor(WORKERS)
        self.known: dict[Job, Brief] = {}

    def of(self, jobs: Sequence[Job]) -> list[Brief]:
        new = [j for j in dict.fromkeys(jobs) if j not in self.known]
        self.known.update(zip(new, self.pool.map(run, new, chunksize=4)))
        return [self.known[j] for j in jobs]


# ---------------------------------------------------------------------------------------------------------------
# Pairs of outcomes: the same world under two policies.

def common(a: Brief, b: Brief) -> frozenset[int]:
    return frozenset(a.landed.keys() & b.landed.keys())


def saving(q: float) -> Callable[[Brief, Brief], float]:
    """Minutes by which `b` is better than `a` at the quantile q, over the changes that landed under both."""
    def f(a: Brief, b: Brief) -> float:
        both = common(a, b)
        return quantile([a.landed[n] for n in both], q) - quantile([b.landed[n] for n in both], q)
    return f


def later(a: Brief, b: Brief) -> int:
    """Changes that land later under `b`, or under `a` alone."""
    return sum(n not in b.landed or b.landed[n] > t + 0.5 for n, t in a.landed.items())


def minutes(x: float) -> str:
    return "never" if math.isinf(x) else f"{x:.0f}"


def middle(xs: Sequence[float]) -> float:
    return statistics.median(xs)


def share(xs: Sequence[bool]) -> str:
    return f"{sum(xs) / len(xs):.0%}"


# ---------------------------------------------------------------------------------------------------------------
# The tables.

def expected_runs() -> None:
    print("### Against the formula\n\n| Size | 5% | 10% | 20% | failing sets | most runs |\n|---|---:|---:|---:|---:|---:|")
    for n in (4, 8):
        runs = {red: pilot.balanced(n, frozenset(red)) for k in range(n + 1) for red in itertools.combinations(range(1, n + 1), k)}
        cells = []
        for p in (Fraction(1, 20), Fraction(1, 10), Fraction(1, 5)):
            exact = sum((p ** len(red) * (1 - p) ** (n - len(red)) * v for red, v in runs.items()), Fraction(0))
            assert exact == pilot.formula(n, p), (n, p)
            cells.append(f"{float(exact):.3f}")
        print(f"| {n} | {' | '.join(cells)} | {len(runs)} | {max(runs.values())} |")


def calibration() -> None:
    day = pilot.rounds()["day"].changes
    built = {early: sorted(c.build for c in day if c.lean and c.early is early) for early in (True, False)}
    print("\n### Calibration\n\n| Lean landings | number | build job, seconds: least / median / three quarters / most |\n|---|---:|---|")
    for early, xs in built.items():
        print(f"| {'built ahead' if early else 'not built ahead'} | {len(xs)} | {xs[0]:.0f} / {middle(xs):.0f} / {quantile(xs, .75):.0f} / {xs[-1]:.0f} |")
    print("\n| Route | landings | run, seconds: least / median / most | main's run after it, runner minutes: median |\n|---|---:|---|---:|")
    for name, lean, agda in (("Lean", True, False), ("Agda", False, True), ("both", True, True)):
        of = [c for c in day if (c.lean, c.agda) == (lean, agda)]
        xs = [c.full for c in of]
        print(f"| {name} | {len(of)} | {min(xs):.0f} / {middle(xs):.0f} / {max(xs):.0f} | {middle([pilot.runner([c.push]) for c in of]):.0f} |")
    half = len(pilot.rounds()["reviewed"].changes)
    print(f"\nAround a run the queue spent {middle([c.around for c in day[:half]]):.0f} s at the median in the reviewed round, {middle([c.around for c in day[half:]]):.0f} s after it.")


def at_most(k: int, n: int, p: float) -> float:
    return sum(math.comb(n, i) * p ** i * (1 - p) ** (n - i) for i in range(k + 1))


def bound(k: int, n: int) -> float:
    """The chance p at which seeing at most k in n has become as unlikely as 5%."""
    low, high = 0.0, 1.0
    for _ in range(50):
        p = (low + high) / 2
        low, high = (p, high) if at_most(k, n, p) > .05 else (low, p)
    return low


def stop_rule() -> None:
    print("\n### The stop rule \"two red batches out of ten\", for full batches of four\n\n| Chance that a change fails | a batch is red | two or more of ten are |\n|---:|---:|---:|")
    for p in (0.01, *CHANCES[1:]):
        red = 1 - (1 - p) ** 4
        print(f"| {p:.0%} | {red:.0%} | {1 - at_most(1, 10, red):.0%} |")
    print(f"\n2 failures in 140 are {2 / 140:.1%}; at 95% confidence the chance is under {bound(2, 140):.1%}.")


def calm(bench: Bench) -> None:
    names = {"reviewed": "The reviewed round, 45 changes", "day": "The whole day, 73 changes", "lean": "Its 33 Lean changes alone",
             "backlog": "The same 33, all ready at once"}
    for round_, title in names.items():
        print(f"\n### {title}, nothing fails\n\n| Policy | Runs | Batches formed (size×number) | Left out once | Wait: median / 95% / longest | Within 15 / 45 | "
              "Later than one at a time | Landed per busy hour | Runner min per landing: queue + main + own head |\n|---|---:|---|---:|---|---|---:|---:|---|")
        policies = (SERIAL, OPEN, PILOT, SHAREABLE, COMPATIBLE, STREAMS, LISTS, AUDIT)
        got = bench.of([Job(round_, p, 0.0, Failures.INDEPENDENT, -1, Price()) for p in policies])
        for p, b in zip(policies, got):
            w, n = list(b.landed.values()), len(b.landed)
            sizes = ", ".join(f"{k}×{b.sizes.count(k)}" for k in sorted(set(b.sizes), reverse=True))
            print(f"| {p.name} | {b.runs} | {sizes} | {b.left} | {middle(w):.0f} / {quantile(w, .95):.0f} / {max(w):.0f} | {sum(x <= 15 for x in w)} / {sum(x <= 45 for x in w)} | "
                  f"{later(got[0], b)} | {60 * n / b.busy:.1f} | {b.queue / n:.0f} + {b.main / n:.0f} + {b.own / n:.0f} |")


def failing(bench: Bench, draws: int) -> None:
    for round_, other, kinds in (("day", PILOT, tuple(Failures)), ("reviewed", PILOT, (Failures.INDEPENDENT,)), ("day", STREAMS, (Failures.INDEPENDENT,)), ("day", AUDIT, (Failures.INDEPENDENT,))):
        title = {"day": "The whole day", "reviewed": "The reviewed round"}[round_] + {PILOT: ": the pilot", STREAMS: ": the pilot, never Lean with Agda", AUDIT: ": I35's widest rule"}[other]
        print(f"\n### {title}, with failures and one transient failure\n\n| Failures | Chance | Policy | Landed / returned / behind a returned one | Runs | Wait of the changes that land both ways: median / 95% | "
              "Wait of all arrivals: median / 90% | Verdict for all tested: median | Landed per busy hour | Runner min per landing | Later than one at a time | Slower median in |\n"
              "|---|---:|---|---|---:|---|---|---:|---:|---:|---:|---:|")
        for kind in kinds:
            for p in CHANCES:
                a = bench.of([Job(round_, SERIAL, p, kind, s, MIDDLE) for s in range(draws)])
                b = bench.of([Job(round_, other, p, kind, s, MIDDLE) for s in range(draws)])
                for name, mine in (("one at a time", a), ("batches", b)):
                    q = [[quantile([m.landed[n] for n in common(x, y)], z) for m, x, y in zip(mine, a, b)] for z in (.5, .95)]
                    last = (f"{statistics.mean(later(x, y) for x, y in zip(a, b)):.1f} | {share([saving(.5)(x, y) < 0 for x, y in zip(a, b)])}" if mine is b else "- | -")
                    m = statistics.mean
                    print(f"| {kind.value} | {p:.0%} | {name} | {m(len(x.landed) for x in mine):.1f} / {m(x.returned for x in mine):.1f} / {m(x.stranded for x in mine):.1f} | "
                          f"{m(x.runs for x in mine):.1f} | {middle(q[0]):.0f} / {middle(q[1]):.0f} | {minutes(middle([x.everyone(.5) for x in mine]))} / {minutes(middle([x.everyone(.9) for x in mine]))} | "
                          f"{middle([middle(list(x.verdict.values())) for x in mine]):.0f} | {m(60 * len(x.landed) / x.busy for x in mine):.1f} | "
                          f"{m((x.queue + x.main + x.own) / len(x.landed) for x in mine):.0f} | {last} |")


def reversal(bench: Bench, draws: int) -> None:
    """Where the pilot stops being better, by four measures."""
    measures: tuple[tuple[str, Callable[[Brief, Brief], float]], ...] = (
        ("median wait", saving(.5)), ("95% wait", saving(.95)), ("busy time", lambda a, b: a.busy - b.busy),
        ("runner minutes", lambda a, b: a.queue + a.main - b.queue - b.main), ("without main's runs", lambda a, b: a.queue - b.queue))

    def row(label: str, jobs: Callable[[Policy, int], Job], other: Policy = PILOT) -> list[float]:
        a, b = (bench.of([jobs(p, s) for s in range(draws)]) for p in (SERIAL, other))
        means = [statistics.mean(f(x, y) for x, y in zip(a, b)) for _, f in measures]
        print(f"| {label} | " + " | ".join(f"{m:+.0f}" for m in means) + f" | {share([saving(.5)(x, y) < 0 for x, y in zip(a, b)])} |")
        return means
    head = " | ".join(n for n, _ in measures) + " | slower median in |\n|---|" + "---:|" * (len(measures) + 1)
    for other, price in itertools.product((PILOT, STREAMS), PRICES):
        name = "the pilot" if other is PILOT else "the pilot, never Lean with Agda,"
        print(f"\n### What {name} saves over the whole day, in minutes: costs {price.name}\n\n| Chance | {head}")
        rows = [(p, row(f"{p:.0%}", lambda policy, s: Job("day", policy, p, Failures.INDEPENDENT, s, price), other)) for p in SWEEP]
        print("\nNothing saved from about: " + "; ".join(f"{n} {crossing([(p, m[k]) for p, m in rows])}" for k, (n, _) in enumerate(measures)) + ".")
    print(f"\n### ... at 5%, by the cost of a further member (other costs middle)\n\n| Minutes each | {head}")
    for each in (1, 2, 3, 5, 7, 10):
        row(str(each), lambda policy, s: Job("day", policy, .05, Failures.INDEPENDENT, s, replace(MIDDLE, each=60.0 * each)))
    print(f"\n### ... the same, never Lean with Agda\n\n| Minutes each | {head}")
    for each in (1, 2, 3, 5, 7, 10):
        row(str(each), lambda policy, s: Job("day", policy, .05, Failures.INDEPENDENT, s, replace(MIDDLE, each=60.0 * each)), STREAMS)
    print(f"\n### ... at 5%, one cost at a time (the others middle)\n\n| Cost | {head}")
    ranges = (("neither", replace(MIDDLE, mixed=0.0, lost=0.0)), ("mixed run 0 s longer", replace(MIDDLE, mixed=0.0)), ("mixed run 189 s longer", replace(MIDDLE, mixed=189.0)),
              ("no early build: 0 s", replace(MIDDLE, lost=0.0)), ("no early build: 142 s", replace(MIDDLE, lost=142.0)), ("both at their most", replace(MIDDLE, mixed=189.0, lost=142.0)))
    for name, price in ranges:
        row(name, lambda policy, s: Job("day", policy, .05, Failures.INDEPENDENT, s, price))
    print(f"\n### ... at 5%, when the same changes arrive over a longer time\n\n| Times as long | {head}")
    for by in (1.0, 1.25, 1.5, 2.0, 3.0):
        row(f"{by:g}", lambda policy, s: Job("day", policy, .05, Failures.INDEPENDENT, s, MIDDLE, by))
    print(f"\n### ... at 5%, for the Lean changes alone\n\n| Traffic | {head}")
    for name in ("lean", "backlog"):
        row({"lean": "as recorded", "backlog": "all ready at once"}[name], lambda policy, s: Job(name, policy, .05, Failures.INDEPENDENT, s, MIDDLE))


def crossing(rows: list[tuple[float, float]]) -> str:
    """By a straight line between the two chances where the mean saving changes its sign."""
    for (p, a), (q, b) in itertools.pairwise(rows):
        if a >= 0 > b:
            return f"{p + (q - p) * a / (a - b):.0%}"
    return "0%" if rows[0][1] < 0 else f"beyond {rows[-1][0]:.0%}"


def main() -> int:
    if sys.argv[1:] not in ([], ["quick"]):
        print(__doc__, file=sys.stderr)
        return 2
    draws = 8 if sys.argv[1:] else 100
    print(f"{draws} draws for each line with failures.\n")
    expected_runs()
    calibration()
    stop_rule()
    bench = Bench()
    calm(bench)
    failing(bench, draws)
    reversal(bench, draws)
    return 0


if __name__ == "__main__":
    sys.exit(main())
