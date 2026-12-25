#!/usr/bin/env python3
"""Tests of step I40: `python3 scripts/i40/test_i40.py`. A made-up landing whose answers are known by hand, and the recorded data."""
from __future__ import annotations

import itertools
import unittest
from dataclasses import replace

import grouping as g
import landing_path as lp
from grouping import Case, Grouping, Machine

# Four machines that start their tests 10 s after the build's end; the last is slower by half. Tests of 40, 30, 20, 10 and 5 s.
MADE_UP = Case(1, "Lean only", 0.0, 100.0, 50.0, 20.0, 3.0, (Machine(10, 1, 1.0),) * 3 + (Machine(10, 1, 1.5),),
               {"p": 40.0, "q": 30.0, "r": 20.0, "s": 10.0, "t": 5.0}, {})
FILES = frozenset("pqrst")
TOGETHER = Grouping.of("p and q together", ["pq", "r", "s", "t"], FILES)
APART = Grouping.of("apart", ["p", "q", "r", "st"], FILES)


class Partition(unittest.TestCase):
    def test_every_file_once(self) -> None:
        for parts in (["pq", "r", "s", ""], ["pq", "r", "s", "tp"], ["pq", "r", "s", "tx"], ["p", "r", "s", "t"]):
            with self.assertRaises(AssertionError):
                Grouping.of("wrong", parts, FILES)

    def test_every_way_of_choosing_keeps_the_files(self) -> None:
        d = g.data()
        train = [Case.of(x, d.usual) for x in d.train]
        for x in g.candidates(d.control, d.usual, train):
            self.assertEqual(sorted(f for p in x.parts() for f in p), sorted(d.control.group))

    def test_todays_is_what_ran(self) -> None:
        d = g.data()
        for x in (*d.train, *d.later):
            for name, job in x.run.jobs.items():
                ran = {s.what for s in job.segments if s.stage == lp.SELF_TEST} - {g.REST}
                self.assertTrue(all(name == f"self-test ({d.control.group[f]})" for f in ran), (x.pr, name))

    def test_labels(self) -> None:
        turned = Grouping.of("turned", ["st", "p", "q", "r"], FILES)
        self.assertEqual(turned.named_like(APART).changed(APART), [])


class Model(unittest.TestCase):
    def test_by_hand(self) -> None:
        # p and q: 70 s, on the slow machine 105. The build ends at 100, so 100 + 10 + 70 + 1 + 3 = 184 and 219.
        lengths = MADE_UP.lengths(TOGETHER)
        self.assertEqual((len(lengths), lengths.count(184), lengths.count(219)), (24, 18, 6))
        # apart: 40 s, or 60 on the slow one: 154 and 174; q on the slow one takes 45: 159
        self.assertEqual(sorted(set(MADE_UP.lengths(APART))), [154, 159, 174])
        self.assertAlmostEqual(MADE_UP.expected(APART), (12 * 154 + 6 * 159 + 6 * 174) / 24)

    def test_another_job_ends_last(self) -> None:
        agda = replace(MADE_UP, beside=300.0)
        self.assertEqual(set(agda.lengths(TOGETHER)) | set(agda.lengths(APART)), {303})

    def test_a_shorter_build(self) -> None:
        self.assertEqual([a - b for a, b in zip(MADE_UP.lengths(APART), g.earlier(MADE_UP, 30).lengths(APART))], [30] * 24)
        agda = replace(MADE_UP, beside=170.0)      # it doesn't wait for the build, so it is last now
        self.assertEqual(set(g.earlier(agda, 72).lengths(TOGETHER)), {173})

    def test_a_longer_test_and_the_minutes(self) -> None:
        self.assertEqual(max(g.longer(MADE_UP, "p", 10).lengths(APART)), 189)
        self.assertEqual(MADE_UP.minutes(APART), MADE_UP.minutes(TOGETHER))

    def test_judged_in_pairs(self) -> None:
        same = g.judge(TOGETHER, TOGETHER, [MADE_UP])
        self.assertEqual((same.saved, same.worse, same.worst), ((0.0,), 0, 0))
        back = g.judge(TOGETHER, APART, [MADE_UP])
        self.assertEqual((back.worse, back.worst), (1, 45))     # p on the slow machine: 219 with q beside it, 174 without

    def test_a_shorter_test(self) -> None:
        quick = g.shorter(MADE_UP, "p", 0.25)       # p takes 10 s, so with q 40 s: 154, and 174 on the slow machine
        self.assertEqual(sorted(set(quick.lengths(TOGETHER))), [154, 174])
        judged = g.judge(TOGETHER, TOGETHER, [MADE_UP], [quick])
        self.assertAlmostEqual(judged.saved[0], (18 * 30 + 6 * 45) / 24)
        self.assertEqual((judged.worse, judged.worst), (0, 0))

    def test_choosing(self) -> None:
        usual = {"p": 40.0, "q": 30.0, "r": 20.0, "s": 10.0, "t": 5.0}
        self.assertEqual([set(p) for p in g.longest_first(usual).parts()], [{"p"}, {"q"}, {"r"}, {"s", "t"}])
        found = g.descend(TOGETHER, "found", g.cost([MADE_UP]))
        exact = min((Grouping.of("", [[f for f, i in zip("pqrst", at) if i == k] for k in range(4)], FILES)
                     for at in itertools.product(range(4), repeat=5) if len(set(at)) == 4), key=g.cost([MADE_UP]))
        self.assertAlmostEqual(MADE_UP.expected(found), MADE_UP.expected(exact))


class Recorded(unittest.TestCase):
    def test_periods(self) -> None:
        d = g.data()
        self.assertEqual((len(d.before), len(d.train), len(d.later)), (39, 27, 18))
        for x in (*d.before, *d.train, *d.later):
            Case.of(x, d.usual)             # asserts that the model gives back the recorded end
            Case.of(x, d.usual, same_speed=True)


if __name__ == "__main__":
    unittest.main()
