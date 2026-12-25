#!/usr/bin/env python3
"""Step I36: the tests of pilot.py and study.py. No network, no git; a few seconds. Usage: scripts/i36/test_i36.py"""
from __future__ import annotations

import itertools
import math
import random
import statistics
import sys
import time
from collections.abc import Callable
from dataclasses import replace
from fractions import Fraction
from pathlib import Path
from typing import Final

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pilot                                                                           # noqa: E402
import study                                                                           # noqa: E402
import stop                                                                            # noqa: E402
import batch                                                                           # noqa: E402
import model                                                                           # noqa: E402
from batch_pilot import Measured                                                       # noqa: E402
from batch import Entry, Params                                                        # noqa: E402
from facts import Change, Minutes                                                      # noqa: E402
from model import Host, entry, fails_alone, never                                      # noqa: E402
from pilot import AUDIT, COMPATIBLE, PILOT, SERIAL, SHAREABLE, Failures, Gate, Policy, Price, Round, World   # noqa: E402
from replay import quantile                                                            # noqa: E402

M: Final = Minutes(10.0, 0.0, 1.0)


def change(pr: int, ready: float = 0.0, lean: bool = True, agda: bool = False, run: float = 600.0, needs: tuple[int, ...] = (), alone: str | None = None) -> Change:
    return Change(pr, lean, agda, ready, ready, needs, 0.0, 1e6, 60.0, run, run or 500.0, False, 0.0, M, M, M,
                  {"apart": alone, "generated": alone, "audit": alone})


def small(*changes: Change, apart: dict[tuple[int, int], str] | None = None) -> Round:
    both = {k: w for (a, b), w in (apart or {}).items() for k in ((a, b), (b, a))}
    return Round("small", changes, {"apart": both, "generated": both, "audit": both})


def raises(f: Callable[[], object]) -> bool:
    try:
        f()
    except AssertionError:
        return True
    return False


def test_i35() -> None:
    """The same facts, scheduler and costs give REPORT-I35's lines 1.1 and 4.1."""
    r = pilot.rounds()["reviewed"]
    for policy, runs, waits in ((SERIAL, 45, (147, 260, 281)), (Policy("", 8, 300.0), 23, (45, 76, 80)), (AUDIT, 16, (37, 58, 60))):
        o = pilot.replay(r, policy)
        w = [(o.landed[c.pr] - c.ready) / 60 for c in r.changes]
        assert (len(o.tests), *(round(x) for x in (statistics.median(w), quantile(w, .95), max(w)))) == (runs, *waits), policy.name


def test_drive() -> None:
    """Without a gate, `drive` does what model.drive does, on random arrivals, failures and incompatible pairs."""
    for seed in range(60):
        rng = random.Random(seed)
        es = tuple(entry(n, rng.uniform(0, 9000)) for n in range(1, 13))
        red = [n for n in range(1, 13) if rng.random() < .2]
        no = {frozenset(p) for p in itertools.combinations(range(1, 13), 2) if rng.random() < .3}

        def joins(ms: tuple[Entry, ...], e: Entry) -> str | None:
            return "apart" if any(frozenset((m.pr, e.pr)) in no for m in ms) else None
        a, b = Host(fails_alone(red), es), Host(fails_alone(red), es)
        size, wait = rng.choice((1, 2, 4, 8)), rng.choice((0.0, 300.0))
        lines = model.drive(a, Params(size, wait), joins).lines
        assert pilot.drive(b, Policy("", size, wait), joins)[0].lines == lines and a.tests == b.tests


def shapes(r: Round, p: Policy, world: World = World()) -> list[tuple[int, ...]]:
    return list(pilot.replay(r, p, world).tests)


def test_gates() -> None:
    four = small(*(change(n) for n in range(1, 5)))
    assert all(shapes(four, p) == [(1, 2, 3, 4)] for p in (PILOT, SHAREABLE, COMPATIBLE))
    three = small(*(change(n) for n in range(1, 4)))
    assert all(shapes(three, p) == [(1,), (2,), (3,)] for p in (PILOT, SHAREABLE, COMPATIBLE))
    assert shapes(three, replace(PILOT, gate=Gate.NONE)) == [(1, 2, 3)], "it is the gate that holds them back"
    # Four are ready, and 4 has to be tested alone: only "four ready" is met.
    one = small(*(change(n, alone="audit" if n == 4 else None) for n in range(1, 5)))
    assert shapes(one, PILOT) == [(1, 2, 3), (4,)]
    assert shapes(one, SHAREABLE) == shapes(one, COMPATIBLE) == [(1,), (2,), (3,), (4,)]
    # Four may share, and 1 and 2 touch the same file: "four that fit together" isn't met.
    two = small(*(change(n) for n in range(1, 5)), apart={(1, 2): "same file"})
    assert shapes(two, PILOT) == shapes(two, SHAREABLE) == [(1, 3, 4), (2,)]
    assert shapes(two, COMPATIBLE) == [(1,), (2,), (3,), (4,)]
    # Never Lean with Agda: the two Lean changes share, and then fewer than four are left.
    kinds = small(change(1), change(2, lean=False, agda=True), change(3), change(4, lean=False, agda=True))
    assert shapes(kinds, PILOT) == [(1, 2, 3, 4)] and shapes(kinds, pilot.STREAMS) == [(1, 3), (2,), (4,)]
    # A change that can't be chosen yet doesn't count, one that waits for another change neither.
    assert shapes(small(*(change(n) for n in range(1, 4)), change(4, needs=(3,))), PILOT)[0] == (1,)
    assert shapes(small(*(change(n) for n in range(1, 4)), change(4, ready=1.0)), PILOT)[0] == (1,)


def test_gate_is_for_new_batches() -> None:
    """A batch that failed is halved, though fewer than four are left."""
    four = small(*(change(n) for n in range(1, 5)))
    for p in (PILOT, SHAREABLE, COMPATIBLE):
        assert shapes(four, p, World(frozenset({4}))) == [(1, 2, 3, 4), (1, 2), (3, 4), (3,), (4,)]


def test_formula() -> None:
    """Every set of failing changes, weighted, gives the review's formula; also at sizes the review doesn't have."""
    for n in (1, 2, 3, 4, 5, 8):
        runs = {red: pilot.balanced(n, frozenset(red)) for k in range(n + 1) for red in itertools.combinations(range(1, n + 1), k)}
        for p in (Fraction(0), Fraction(1, 20), Fraction(1, 10), Fraction(1, 5), Fraction(1)):
            exact = sum((p ** len(red) * (1 - p) ** (n - len(red)) * v for red, v in runs.items()), Fraction(0))
            assert exact == pilot.formula(n, p)
        # Control: one run more or less, for one set of failing changes, is noticed.
        if n > 1:
            runs[(1,)] += 1
            assert sum((Fraction(1, 5) ** len(red) * Fraction(4, 5) ** (n - len(red)) * v for red, v in runs.items()), Fraction(0)) != pilot.formula(n, Fraction(1, 5))
    assert [f"{float(pilot.formula(n, Fraction(p, 100))):.3f}" for n in (4, 8) for p in (5, 10, 20)] == ["1.761", "2.448", "3.621", "3.195", "5.035", "7.906"]


def test_draws() -> None:
    """One seed, one world; a higher chance only adds; both kinds of failures have the same chance for each change."""
    r = pilot.rounds()["reviewed"]
    for kind in Failures:
        for seed in range(20):
            a, b = (pilot.draw(r, p, kind, seed) for p in (.05, .1))
            assert a == pilot.draw(r, .05, kind, seed) and a.red <= b.red and a.clash == b.clash and a.flaky == b.flaky
            assert len(a.clash) == (kind is Failures.PAIR)
        rate = statistics.mean(len(pilot.draw(r, .1, kind, s).red) for s in range(3000)) / len(r.changes)
        assert abs(rate - .1) < .006, (kind, rate)
    order = [c.pr for c in sorted(r.changes, key=lambda c: (c.ready, c.pr))]

    def beside(kind: Failures) -> float:
        """How often the next change fails too, if one does."""
        hits = [order[k + 1] in w.red for s in range(1000) for w in [pilot.draw(r, .1, kind, s)] for k, n in enumerate(order[:-1]) if n in w.red]
        return statistics.mean(hits)
    assert beside(Failures.TOGETHER) > .6 and beside(Failures.INDEPENDENT) < .15
    assert pilot.draw(r, 0, Failures.INDEPENDENT, 0).red == frozenset() and len(pilot.draw(r, 1, Failures.TOGETHER, 0).red) == len(order)
    assert all(r.of[n].alone["apart"] is None for pair in pilot.meeting(r) for n in pair)


def test_transient() -> None:
    four = small(*(change(n) for n in range(1, 5)))
    assert shapes(four, PILOT, World(flaky=2)) == [(1, 2, 3, 4)] * 2, "the same batch once more, and no split"
    assert shapes(four, SERIAL, World(flaky=2)) == [(1,), (2,), (2,), (3,), (4,)]
    a, b = (pilot.replay(four, PILOT, World(flaky=f)) for f in (None, 2))
    assert b.busy == 2 * a.busy and b.queue_minutes == 2 * a.queue_minutes and b.main_minutes == a.main_minutes
    # It hides nothing: the second attempt finds the change that fails.
    assert shapes(four, PILOT, World(frozenset({1}), flaky=1)) == [(1, 2, 3, 4), (1, 2, 3, 4), (1, 2), (1,), (2,), (3, 4)]
    # Twice in a row stops the queue with nothing landed.
    host = Host(fails_alone([]), tuple(entry(n) for n in range(1, 5)), kinds=lambda c, attempt: "transient")
    journal, _ = pilot.drive(host, PILOT, never)
    s = batch.fold(journal.lines)
    assert host.tests == [(1, 2, 3, 4)] * 2 and s.halted is not None and not s.landed and not host.moves


def test_pair() -> None:
    """Two that fail only together: the older lands, the younger goes back, in a batch as one at a time."""
    four = small(*(change(n) for n in range(1, 5)))
    for a, b in itertools.combinations(range(1, 5), 2):
        w = World(clash=frozenset({frozenset({a, b})}))
        for p in (SERIAL, PILOT):
            o = pilot.replay(four, p, w)
            assert set(o.returned) == {b} and set(o.landed) == set(range(1, 5)) - {b}
    assert shapes(four, PILOT, World(clash=frozenset({frozenset({1, 4})}))) == [(1, 2, 3, 4), (1, 2), (3, 4), (3,), (4,)]


def test_accounts() -> None:
    """Nobody is lost, and what stood on a returned change is told apart from it."""
    r = small(*(change(n) for n in range(1, 5)), change(5, needs=(4,)), change(6, needs=(5,)))
    o = pilot.replay(r, PILOT, World(frozenset({4})))
    assert set(o.landed) == {1, 2, 3} and set(o.returned) == {4} and o.stranded == {5, 6}
    b = study.brief(r, o)
    assert (b.arrivals, len(b.landed), b.returned, b.stranded) == (6, 3, 1, 2)
    assert b.everyone(.5) == quantile(list(b.landed.values()), 1.0) and math.isinf(b.everyone(.9)), "a wait without an end counts as one"
    assert not math.isinf(quantile(list(b.landed.values()), .9)), "control: the landed alone would hide it"
    # Later than one at a time: the first member waits for its companions' minutes, all wait for a split, and a lost landing counts.
    serial, pilots = ([study.brief(r, pilot.replay(r, p, w)) for w in (World(), World(frozenset({4})))] for p in (SERIAL, PILOT))
    assert [study.later(a, z) for a, z in zip(serial, pilots)] == [1, 3]
    assert study.later(serial[0], replace(pilots[0], landed={})) == 6 and study.later(serial[0], serial[0]) == 0


def test_same_landings() -> None:
    """With failures of single changes, every policy lands the same changes in the end; the waits differ."""
    r = pilot.rounds()["reviewed"]
    for seed in range(6):
        w = pilot.draw(r, .1, Failures.INDEPENDENT, seed)
        assert len({frozenset(pilot.replay(r, p, w).landed) for p in (SERIAL, PILOT, COMPATIBLE, AUDIT)}) == 1


def test_price() -> None:
    lean, agda, both = change(1), change(2, lean=False, agda=True, run=500.0), change(3, agda=True)
    direct = change(4, run=0.0)
    r = small(lean, agda, both, direct)
    p = Price(mixed=70.0, lost=30.0, saved=5.0)
    assert p.seconds(r, (lean,), True) == (595.0, 60.0) and p.seconds(r, (lean,), False) == (625.0, 60.0)
    assert p.seconds(r, (agda,), False) == (500.0, 60.0), "nothing to build ahead"
    assert p.seconds(r, (lean, agda), True) == (600.0 + 70 + 30 - 5, 120.0)
    assert p.seconds(r, (lean, both), True)[0] == 625.0, "it is a mixed run already"
    assert p.seconds(r, (direct,), True)[0] == 0.0 and p.seconds(r, (direct, agda), True)[0] == 595.0, "in a batch it needs a run of its own"
    assert replace(p, around=10.0).seconds(r, (lean, agda, both), True)[1] == 130.0
    assert pilot.runner([Minutes(10, 0, 1), Minutes(0, 30, 2), Minutes(12, 0, 1)]) == 44
    day = pilot.rounds()["day"]
    o = pilot.replay(day, SERIAL)
    assert math.isclose(o.busy, sum(c.run + c.around for c in day.changes)), "one at a time costs what the record says"


def test_fold() -> None:
    """The state that is kept beside the journal is compared with the journal's own; a wrong one is noticed."""
    lines = pilot.Folded()
    lines.write(batch.Formed(0.0, (1, 2), ()))
    assert batch.fold(lines.read()) == pilot.FOLD(lines.lines) == batch.fold(lines.lines)

    class Forgetful(pilot.Folded):
        def write(self, line: batch.Line) -> None:
            super().write(line)
            self.state = replace(self.state, passed=frozenset({99}))
    kept = pilot.Folded
    setattr(pilot, "Folded", Forgetful)
    try:
        assert raises(lambda: pilot.drive(Host(fails_alone([]), (entry(1),)), PILOT, never))
    finally:
        setattr(pilot, "Folded", kept)


def test_stop_rules() -> None:
    """By hand: two batches of two whose members would have landed at 100 and 200 alone (median 150)."""
    def one(at: float, red: bool = False) -> Measured:
        return Measured((1, 2), 0.0, (at, at), (100.0, 200.0), at, 200.0, red, 1, None)
    late, ahead = one(170), one(140)        # late: the median is worse, and the queue is free 30 s sooner
    assert stop.stopped(stop.worse_medians, [late, late]) and not stop.stopped(stop.worse_medians, [late, ahead, late])
    assert not stop.stopped(stop.queue_time, [late] * 10) and not stop.in_force([late] * 10)
    assert not stop.stopped(stop.queue_time, [one(900), one(900)]) and stop.stopped(stop.queue_time, [ahead, ahead, one(400), ahead, ahead])
    assert stop.stopped(stop.red_batches, [one(140, True), ahead, one(140, True)]) and not stop.stopped(stop.red_batches, [one(140, True), ahead])
    # On the recorded day the pilot forms ten batches, and no rule in force ends it. A limit of three is kept.
    r = pilot.rounds()["day"]
    world, price = pilot.draw(r, 0.0, Failures.INDEPENDENT, 0), Price("middle", each=60.0, mixed=60.0, lost=64.0, around=84.0)
    done = stop.measured(r, pilot.replay(r, stop.LIVE, world, price))
    assert len(done) == 10 and len(stop.measured(r, pilot.replay(r, replace(stop.LIVE, batches=3), world, price))) == 3
    assert not stop.stopped(stop.queue_time, done) and not stop.stopped(stop.in_force, done)


def test_crossing() -> None:
    assert study.crossing([(0.0, 10.0), (.1, 5.0), (.2, -5.0)]) == "15%"
    assert study.crossing([(0.0, -1.0), (.1, -5.0)]) == "0%" and study.crossing([(0.0, 1.0), (.1, 5.0)]) == "beyond 10%"


def main() -> int:
    tests = [(n, f) for n, f in globals().items() if n.startswith("test_")]
    for name, f in tests:
        start = time.monotonic()
        f()
        print(f"ok {name} ({time.monotonic() - start:.1f} s)")
    print(f"{len(tests)} tests pass")
    return 0


if __name__ == "__main__":
    sys.exit(main())
