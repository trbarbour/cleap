#!/usr/bin/env python3
"""Step I34: the integrator's own code on made-up queues of 1 to 64 changes. A simulation: the calls are counted, the seconds are computed.

    scripts/i34/replay.py [--scripts DIR] [--sizes 1,4,8,16,32,64] [selection|cycle]      Markdown. DIR: the integrator to run (scripts/)

`selection`: one choice of the next change in each situation, just after another landing. The change that gets chosen is the same at every
length. Each choice is compared with `expected`, which looks at every change and knows nothing of the integrator. Exit 1 if one differs.
`cycle`: one whole landing, from the landing before it to its own, with the checks, the polls and the looks made meanwhile.
"""
from __future__ import annotations

import argparse
import statistics
import sys
from collections import Counter
from collections.abc import Callable
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from hub import Bench, Costs, Entry, State, World, bench     # noqa: E402

# Seconds for one call; the report (section 3) says how each was found. They enter the seconds only, never the counts.
COSTS: Final = Costs(api=0.38, fetch=1.1, merge_tree=0.02, git=0.005, inventory=9.0)
SIZES: Final = (1, 4, 8, 16, 32, 64)
FRONT: Final = 1000


@dataclass(frozen=True)
class Choice:
    """What a selection should come to: the change and the older ones that it goes before, a halt, or nothing."""
    pr: int | None
    passes: tuple[int, ...] = ()
    halt: bool = False


def expected(entries: tuple[Entry, ...], allowed: list[int], ahead: dict[int, str]) -> Choice:
    """The rule of doc/TASK-I11.md K3, over the true state of every change; the entries are oldest first."""
    free = [e for e in entries if e.state in ("ready", "lists", "overtaken")]
    mine = [e for e in free if e.pr in allowed]
    if not mine:
        return Choice(None)
    chosen = next((e for e in mine if e.pr in ahead), mine[0])
    older = free[:free.index(chosen)]
    return Choice(None, halt=True) if any(e.state == "overtaken" for e in older) else Choice(chosen.pr, tuple(e.pr for e in older))


@dataclass(frozen=True)
class Situation:
    what: str
    queue: Callable[[int], tuple[Entry, ...]]    # by its length; it holds FRONT
    warm: bool = True
    moved: Callable[[int], int] = lambda q: 0    # how many of the others got a new head since the last look
    ahead: bool = False                          # the integrator said that FRONT goes first


def mixed(before: State | None, after: State, share: int) -> Callable[[int], tuple[Entry, ...]]:
    """FRONT and q - 1 others: one in `share` of these is older than it and `before`; the rest are younger, one in `share` of them `after`."""
    def make(q: int) -> tuple[Entry, ...]:
        old = (q - 1) // share if before is not None else 0
        first = tuple(Entry(k + 1, before) for k in range(old) if before is not None)
        rest = tuple(Entry(FRONT + 1 + k, after if k % share == 0 else "ready") for k in range(q - 1 - old))
        return (*first, Entry(FRONT, "ready"), *rest)
    return make


SITUATIONS: Final = (
    Situation("All ready", mixed(None, "ready", 1)),
    Situation("All ready, the queue just started again (cold)", mixed(None, "ready", 1), warm=False),
    Situation("Every second one ready", mixed(None, "running", 2)),
    Situation("None of the others ready", mixed(None, "running", 1)),
    Situation("One in four has a new head since the last look", mixed(None, "ready", 1), moved=lambda q: (q - 1) // 4),
    Situation("One in four conflicts in the generated lists", mixed(None, "lists", 4)),
    Situation("One in four is older and blocked by a conflict", mixed("conflict", "ready", 4)),
    Situation("One in four is older, and its review has a finding since", mixed("refused", "ready", 4)),
    Situation("One in four is older and was overtaken before: a halt", mixed("overtaken", "ready", 4), ahead=True),
)


@dataclass(frozen=True)
class Result:
    choice: Choice
    right: Choice
    seconds: float
    calls: Counter[tuple[str, str]]
    bytes: Counter[str]

    def of(self, call: str) -> int:
        return sum(n for (_, c), n in self.calls.items() if c == call)

    def part(self, name: str, costs: Costs = COSTS) -> float:
        by = {"api": costs.api, "fetch": costs.fetch, "merge-tree": costs.merge_tree, "git": costs.git, "inventory": costs.inventory}
        return sum(n * by[c] for (p, c), n in self.calls.items() if p == name)


def read_choice(b: Bench, got: object) -> Choice:
    r = b.integrate.record
    if got is None:
        return Choice(None)
    if isinstance(got, r.Halt):
        return Choice(None, halt=True)
    assert isinstance(got, r.Pick), got
    return Choice(got.pr, tuple(got.passes))


def select(scripts: Path, s: Situation, q: int, costs: Costs = COSTS) -> Result:
    entries = s.queue(q)
    assert len(entries) == q and len({e.pr for e in entries}) == q
    allowed, ahead = [e.pr for e in entries], {FRONT: "others build on it"} if s.ahead else {}
    with bench(scripts, entries, costs) as b:
        w: World = b.world
        queue = b.queue(allowed, ahead)
        if s.warm:
            queue.look()
        w.move_main()
        for e in [e for e in entries if e.pr != FRONT][:s.moved(q)]:
            w.move_head(e.pr)
        w.calls.clear()
        w.bytes.clear()
        since = w.now
        got = read_choice(b, queue.choose())
        return Result(got, expected(entries, allowed, ahead), (w.now - since).total_seconds(), w.calls, w.bytes)


@dataclass(frozen=True)
class Cycle:
    """The seconds of one landing, on the way from the landing before it."""
    choose: float                                # until the change was chosen
    refresh: float                               # until its branch was brought up to date
    checks: float                                # until its checks were green
    notice: float                                # until it was merged
    overlapped: float                            # what the queue did meanwhile, while the checks ran; no part of the total

    @property
    def total(self) -> float:
        return self.choose + self.refresh + self.checks + self.notice


def cycle(scripts: Path, s: Situation, q: int, ci: float, poll: float = 30.0, costs: Costs = COSTS) -> Cycle:
    entries = s.queue(q)
    with bench(scripts, entries, costs, ci) as b:
        w: World = b.world
        queue = b.queue([FRONT])
        queue.poll = poll
        queue.look()
        w.move_main()
        w.calls.clear()
        since = w.now
        marks: dict[str, float] = {}
        inside = [0.0]
        choose, meanwhile = queue.choose, queue.meanwhile

        def chosen() -> object:
            got = choose()
            marks["chosen"] = (w.now - since).total_seconds()
            return got

        def looked(*args: object) -> None:
            at = w.now
            meanwhile(*args)
            inside[0] += (min(w.now, w.marks["green"]) - min(at, w.marks["green"])).total_seconds()
        queue.choose, queue.meanwhile = chosen, looked
        code = b.integrate.run_queue(queue, [FRONT], True)
        assert code == 0 and w.closed == {FRONT}, code
        at = {k: (v - since).total_seconds() for k, v in w.marks.items()}
        return Cycle(marks["chosen"], at["refreshed"] - marks["chosen"], ci, at["merged"] - at["green"], inside[0])


def slope(xs: list[float], ys: list[float]) -> float:
    return statistics.linear_regression(xs, ys).slope


def job(task: tuple[Path, int, int]) -> Result:
    scripts, situation, q = task
    return select(scripts, SITUATIONS[situation], q)


def cycle_job(task: tuple[Path, int, int, float]) -> Cycle:
    scripts, situation, q, ci = task
    return cycle(scripts, SITUATIONS[situation], q, ci)


def selections(scripts: Path, sizes: tuple[int, ...]) -> int:
    grid = [(scripts, k, q) for k in range(len(SITUATIONS)) for q in sizes]
    with ProcessPoolExecutor() as pool:                 # the longest first, so that no process is left with one at the end
        order = sorted(grid, key=lambda t: -t[2])
        done = dict(zip(order, pool.map(job, order)))
    wrong = 0
    print("| Situation | " + " | ".join(f"q = {q}" for q in sizes) + " | For each further one | Of it: API calls, fetches, inventory builds | KB |\n|---|" + "---:|" * (len(sizes) + 3))
    xs = [float(q) for q in sizes]
    for k, s in enumerate(SITUATIONS):
        rs = [done[scripts, k, q] for q in sizes]
        bad = [(q, r.choice, r.right) for q, r in zip(sizes, rs) if r.choice != r.right]
        wrong += len(bad)
        each = [slope(xs, [float(r.of(c)) for r in rs]) for c in ("api", "fetch", "inventory")]
        kb = slope(xs, [sum(r.bytes.values()) / 1000 for r in rs])
        print(f"| {s.what} | " + " | ".join(f"{r.seconds:.0f}" for r in rs) + f" | **{slope(xs, [r.seconds for r in rs]):.1f} s** | {each[0]:.1f}, {each[1]:.1f}, {each[2]:.2f} | {kb:.0f} |" + (f" WRONG {bad}" if bad else ""))
    print(f"\n{len(grid) - wrong} of {len(grid)} choices are the expected ones.\n")
    parts = ("discovery", "record", "confirm", "conflict", "write")
    print("| Seconds in | " + " | ".join(parts) + " |\n|---|" + "---:|" * len(parts))
    for k, name in ((0, "all ready"), (1, "cold"), (5, "one in four in the lists")):
        r = done[scripts, k, sizes[-1]]
        print(f"| q = {sizes[-1]}, {name} | " + " | ".join(f"{r.part(p):.1f}" for p in parts) + " |")
    return int(wrong > 0)


def cycles(scripts: Path, sizes: tuple[int, ...]) -> int:
    print("| Situation | q | Choosing | Refresh | Checks | Noticing and merging | Total | Overlapped with the checks |\n|---|" + "---:|" * 7)
    # The checks end at any point between two polls: the mean over several lengths of them, around the measured median.
    grid = [(scripts, k, q, 435.0 + d) for k in (0, 5) for q in sizes for d in (-10, 0, 10)]
    with ProcessPoolExecutor() as pool:
        order = sorted(grid, key=lambda t: -t[2])
        done = dict(zip(order, pool.map(cycle_job, order)))
    for k in (0, 5):
        for q in sizes:
            cs = [done[t] for t in grid if t[1:3] == (k, q)]
            m = [statistics.fmean(getattr(c, f) for c in cs) for f in ("choose", "refresh", "checks", "notice", "total", "overlapped")]
            print(f"| {SITUATIONS[k].what} | {q} | " + " | ".join(f"{v:.0f}" for v in m) + " |")
    return 0


def main() -> int:
    p = argparse.ArgumentParser()
    p.add_argument("--scripts", type=Path, default=Path(__file__).resolve().parents[1])
    p.add_argument("--sizes", default=",".join(map(str, SIZES)))
    p.add_argument("what", choices=("selection", "cycle"))
    a = p.parse_args()
    sizes = tuple(int(x) for x in a.sizes.split(","))
    return selections(a.scripts, sizes) if a.what == "selection" else cycles(a.scripts, sizes)


if __name__ == "__main__":
    sys.exit(main())
