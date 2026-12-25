#!/usr/bin/env python3
"""Tests of step I34's stand-in, replay and fit. No network and no Lean: disposable local repositories. Usage:

    scripts/i34/test_i34.py        prints one line for each test; exit 1 if one fails
"""
from __future__ import annotations

import itertools
import json
import random
import sys
from collections.abc import Callable
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from pathlib import Path
from typing import Any, Final, get_args

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import measure                                                        # noqa: E402
import replay                                                         # noqa: E402
from hub import Costs, Entry, State, bench                            # noqa: E402
from replay import COSTS, FRONT, SITUATIONS, Choice, cycle, expected, read_choice, select   # noqa: E402

SCRIPTS: Final = Path(__file__).resolve().parents[1]
FREE: Final = Costs(0.0, 0.0, 0.0, 0.0, 0.0)


def choose(entries: tuple[Entry, ...], ahead: dict[int, str], spoil: Callable[[Any], None] = lambda _: None) -> tuple[Choice, Choice]:
    allowed = [e.pr for e in entries]
    with bench(SCRIPTS, entries, COSTS) as b:
        spoil(b)
        return read_choice(b, b.queue(allowed, ahead).choose()), expected(entries, allowed, ahead)


def test_exhaustive(share: int, shares: int = 4) -> str:
    """Every queue of up to two changes in each of the six states, with either, or none, sent ahead; and 24 random ones of three to six.
    In four shares, side by side."""
    states: tuple[State, ...] = get_args(State)
    queues = [tuple(Entry(k + 1, s) for k, s in enumerate(q)) for n in (1, 2) for q in itertools.product(states, repeat=n)]
    rng = random.Random(34)
    queues += [tuple(Entry(k + 1, rng.choice(states)) for k in range(rng.randint(3, 6))) for _ in range(24)]
    n, kinds = 0, set()
    for q in queues[share::shares]:
        choices: list[dict[int, str]] = ([{}] + [{e.pr: "x"} for e in q] if len(q) < 3 else [{}, {rng.randint(1, len(q)): "x"}])
        for ahead in choices:
            got, want = choose(q, ahead)
            assert got == want, (q, ahead, got, want)
            n += 1
            kinds.add((got.halt, got.pr is None, bool(got.passes)))
    assert len(kinds) == 4, ("a halt, nothing, a choice, and one that passes others", kinds)
    return f"{n} choices equal those of the rule"


def test_notices() -> str:
    """The comparison notices an integrator that is wrong: each fault changes a choice."""
    old_conflict = (Entry(1, "conflict"), Entry(2, "ready"))
    refused = (Entry(1, "refused"), Entry(2, "ready"))
    halt = (Entry(1, "overtaken"), Entry(2, "ready"))

    def no_conflicts(b: Any) -> None:
        b.integrate.Queue.blocker = lambda *_: None

    def no_confirmation(b: Any) -> None:
        b.integrate.Queue.still_ready = lambda *_: True

    def forgets(b: Any) -> None:
        for c in b.world.comments.values():
            c["body"] = b.integrate.record.render([e for e in b.integrate.record.parse(c["body"]) if not isinstance(e, b.integrate.record.Overtaken)])
    cases: tuple[tuple[tuple[Entry, ...], dict[int, str], Callable[[Any], None]], ...] = ((old_conflict, {}, no_conflicts), (refused, {}, no_confirmation), (halt, {2: "x"}, forgets))
    for q, ahead, fault in cases:
        got, want = choose(q, ahead)
        assert got == want
        got, want = choose(q, ahead, fault)
        assert got != want, fault.__name__
    return "3 faults, each noticed"


def test_counts() -> str:
    """The counts are the program's, whatever a call costs; and the bytes grow with the queue."""
    for k in (0, 4, 5):
        a, b = (select(SCRIPTS, SITUATIONS[k], 4, c) for c in (COSTS, FREE))
        assert a.calls == b.calls and a.bytes == b.bytes and a.choice == b.choice and b.seconds == 0 < a.seconds
        assert abs(a.seconds - sum(a.part(p) for p in {p for p, _ in a.calls})) < 1e-6, "every second belongs to a part"
    one, four = (select(SCRIPTS, SITUATIONS[1], q) for q in (1, 4))
    assert four.of("api") - one.of("api") >= 3 * 3 and four.of("fetch") - one.of("fetch") >= 3, "a cold look reads each change's record and history"
    return "independent of the costs"


def test_same_front() -> str:
    for s in SITUATIONS:
        got = {expected(q := s.queue(n), [e.pr for e in q], {FRONT: "x"} if s.ahead else {}).pr for n in (1, 4, 8, 16, 32, 64)}
        assert got == {FRONT} or s.ahead and got == {FRONT, None}, (s.what, got)
    return "the chosen change is the same at every length"


def test_cycle() -> str:
    c = cycle(SCRIPTS, SITUATIONS[0], 2, 300.0)
    assert c.checks == 300.0 and 0 < c.overlapped <= c.checks and 0 <= c.notice < 90 and c.choose > 0 and c.refresh > 0
    return f"one whole landing, {c.total:.0f} s by the model's clock"


def test_fit() -> str:
    """The fit finds costs that were put in, says None where the data can't tell, and its ranges hold them."""
    rng = random.Random(1)
    xs = [(1.0, float(rng.randint(1, 30)), float(rng.randint(0, 6))) for _ in range(40)]
    exact = measure.fit(xs, [10 + 3 * b + 9 * c for _, b, c in xs])
    assert exact is not None and all(abs(u - v) < 1e-6 for u, v in zip(exact, (10, 3, 9)))
    held = [0, 0, 0]          # a 95% range misses now and then: how often each holds the truth, over 60 noisy samples
    for _ in range(60):
        noisy = measure.resample(xs, [10 + 3 * b + 9 * c + rng.gauss(0, 14) for _, b, c in xs], 200)
        for i, (v, (lo, hi)) in enumerate(zip((10, 3, 9), noisy.ranges)):
            held[i] += lo <= v <= hi
    assert min(held) >= 48, held
    assert measure.fit([(1.0, 2.0)] * 5, [1.0] * 5) is None
    return f"exact; with noise the 95% ranges hold the truth in {held} of 60 samples"


def test_data() -> str:
    cycles = json.loads((measure.HERE / "cycles.json").read_text())
    changes = {c["pr"]: c for c in json.loads((measure.HERE / "landings.json").read_text())["changes"]}
    for c in cycles:
        assert 0 <= c["tested"] <= c["ready"] <= c["open"], c
        if c["landed"]:
            assert abs(measure.ts(changes[c["pr"]]["merged"]) - measure.ts(c["landed"])) < 90, c
    text = json.dumps(cycles) + (measure.HERE / "landings.json").read_text()
    assert "@" not in text and "token" not in text.lower() and "gh" + "p_" not in text
    # The costs that the simulation uses lie in the measured ranges: a confirmation is 5 calls and a fetch.
    f = measure.model([s for s in measure.scans(cycles) if s.at > measure.QUIET])
    assert f.ranges[1][0] <= 5 * COSTS.api + COSTS.fetch <= f.ranges[1][1] and f.ranges[2][0] <= COSTS.inventory <= f.ranges[2][1]
    return f"{len(cycles)} choices agree with GitHub's times; the simulation's costs lie in the measured ranges"


TESTS: Final[tuple[Callable[[], str], ...]] = (*(partial(test_exhaustive, k) for k in range(4)), test_notices, test_counts, test_same_front, test_cycle, test_fit, test_data)


def one(k: int) -> str:
    return f"ok: {getattr(TESTS[k], '__name__', 'test_exhaustive')}: {TESTS[k]()}"


def main() -> int:
    with ProcessPoolExecutor() as pool:
        for line in pool.map(one, range(len(TESTS))):
            print(line, flush=True)
    print(f"{len(TESTS)} passed")
    return 0


if __name__ == "__main__":
    assert replay.SIZES == (1, 4, 8, 16, 32, 64)
    sys.exit(main())
