#!/usr/bin/env python3
"""Step I36, afterwards: how often each stop rule ends a pilot of ten batches, sound or not.

    scripts/i36/stop.py [DRAWS]        the table of doc/reports/REPORT-I36.md 5.1; 200 draws, about 5 minutes on 4 cores

It replays the day's round for the pilot that runs: up to four changes, never Lean with Agda, at most ten batches. Each batch is
measured by the pilot's own `measure` from the scheduler's journal (scripts/batch_pilot.py), so the rule tried here is the one that
is in force, and beside it the one it replaced. A pilot is sound if the median wait of the whole day is no worse than one at a time
in the same draw. The pilot isn't stopped in the replay: the rules only say when they would have ended it.
"""
from __future__ import annotations

import os
import statistics
import sys
from collections.abc import Callable, Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, replace
from itertools import product
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "i35"), str(HERE.parent / "i27"), str(HERE.parent)]
import batch  # noqa: E402
import batch_pilot as live  # noqa: E402
import pilot  # noqa: E402
import study  # noqa: E402
from batch_pilot import Measured  # noqa: E402

TRIAL: Final = 10                           # batches in the pilot of 25 December
LIVE: Final = replace(pilot.STREAMS, gate=pilot.Gate.SHAREABLE, batches=TRIAL)
FAILING: Final = (0.0, 0.02, 0.05, 0.10)
MINUTES: Final = (1, 3, 5)                  # of the queue's time, for each further member

Rule = Callable[[Sequence[Measured]], bool]     # whether the pilot is over after these batches


def worse_medians(done: Sequence[Measured]) -> bool:
    """REPORT-I36 5's first proposal: two batches in a row whose members' median was later than one at a time."""
    return len(done) >= 2 and all(bool(m.seconds) and statistics.median(m.seconds) > statistics.median(m.alone) for m in done[-2:])


def queue_time(done: Sequence[Measured]) -> bool:
    """The rule in force: from the third batch on, all batches together took the queue longer than one at a time."""
    return len(done) >= live.SLOWER_FROM and sum(m.whole - m.serial for m in done) > 0


def red_batches(done: Sequence[Measured]) -> bool:
    return sum(m.red for m in done) >= live.RED_BATCHES


def in_force(done: Sequence[Measured]) -> bool:
    """All the pilot's rules, but for the end after ten batches."""
    return live.ended(done) is not None


RULES: Final[tuple[tuple[str, Rule], ...]] = (
    ("two worse medians", worse_medians), ("queue time", queue_time), ("two red batches", red_batches), ("all in force", in_force))


def stopped(rule: Rule, done: Sequence[Measured]) -> bool:
    return any(rule(done[:k]) for k in range(1, len(done) + 1))


def measured(r: pilot.Round, o: pilot.Outcome) -> list[Measured]:
    """Every batch of the journal, as the live pilot would write it down."""
    starts = [i for i, l in enumerate(o.lines) if isinstance(l, batch.Formed)]
    segments = [o.lines[a:b] for a, b in zip(starts, [*starts[1:], len(o.lines)])]
    return [live.measure(s, o.alone.__getitem__, lambda n: r.of[n].full) for s in segments
            if isinstance(s[0], batch.Formed) and len(s[0].group) > 1]


@dataclass(frozen=True)
class Draw:
    failing: float
    minutes: int
    seed: int


@dataclass(frozen=True)
class Result:
    saved: float                            # minutes, of the day's median wait
    ended: tuple[bool, ...]                 # by each of RULES


def replayed(d: Draw) -> Result:
    r = pilot.rounds()["day"]
    world = pilot.draw(r, d.failing, pilot.Failures.INDEPENDENT, d.seed)
    price = pilot.Price("middle", each=60.0 * d.minutes, mixed=60.0, lost=64.0, around=live.AROUND_ONE)
    outcome = pilot.replay(r, LIVE, world, price)
    done = measured(r, outcome)
    assert len(done) <= TRIAL
    serial = pilot.replay(r, pilot.SERIAL, world, price)
    return Result(study.saving(0.5)(study.brief(r, serial), study.brief(r, outcome)), tuple(stopped(f, done) for _, f in RULES))


def main() -> None:
    draws = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    jobs = [Draw(p, m, s) for m, p in product(MINUTES, FAILING) for s in range(draws)]
    with ProcessPoolExecutor(os.cpu_count()) as pool:
        got = list(zip(jobs, pool.map(replayed, jobs, chunksize=8)))
    print("| Minutes for a further member | Failing | Sound pilots | Stopped, sound: " + " | ".join(n for n, _ in RULES)
          + " | Stopped, slower: " + " | ".join(n for n, _ in RULES) + " |\n|" + " ---: |" * (3 + 2 * len(RULES)))
    for m, p in product(MINUTES, FAILING):
        here = [x for d, x in got if (d.minutes, d.failing) == (m, p)]
        sound, slower = [x for x in here if x.saved >= 0], [x for x in here if x.saved < 0]
        cells = [f"{statistics.fmean(x.ended[i] for x in xs):.0%}" if xs else "-" for xs in (sound, slower) for i in range(len(RULES))]
        print(f"| {m} | {p:.0%} | {len(sound)} of {len(here)} | " + " | ".join(cells) + " |")


if __name__ == "__main__":
    main()
