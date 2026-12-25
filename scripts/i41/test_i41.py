#!/usr/bin/env python3
"""Tests of step I41: `python3 scripts/i41/test_i41.py`, about five minutes. Needs a full clone and Lean 4.36.0 on the PATH.

On the real changes of 25 December, and on made-up ones. The clone that it runs from must stay as it is: `test_nothing_written`.
"""
from __future__ import annotations

import os
import subprocess
import tempfile
import unittest
from collections import Counter
from contextlib import AbstractContextManager
from dataclasses import replace
from types import MappingProxyType
from typing import ClassVar

import reconcile as r            # first: it says where the others are
import batch_pilot
import cases
import opportunity
import pilot
import preflight as pf
import reconstruct
from batch import Conflict
from cases import AFTER_TWO, BASE, CONTROLS, HEADS
from reconcile import IMPORTS, WHITELIST, Member, Store, Why


def refs() -> str:
    show = ["git", "for-each-ref"], ["git", "status", "--porcelain"], ["git", "count-objects", "-v"], ["git", "worktree", "list"]
    return "".join(subprocess.run(c, cwd=reconstruct.SOURCE, capture_output=True, text=True, check=True).stdout for c in show)


class Real(unittest.TestCase):
    scratch: ClassVar[tempfile.TemporaryDirectory[str]]
    opening: ClassVar[AbstractContextManager[Store]]
    s: ClassVar[Store]
    ms: ClassVar[dict[int, Member]]
    before: ClassVar[str]

    @classmethod
    def setUpClass(cls) -> None:
        cls.before = refs()
        cls.scratch = tempfile.TemporaryDirectory()
        cls.opening = r.opened(reconstruct.SOURCE, os.environ.get("I41_CACHE", cls.scratch.name))
        cls.s = cls.opening.__enter__()
        cls.ms = reconstruct.members(cls.s)

    @classmethod
    def tearDownClass(cls) -> None:
        cls.opening.__exit__(None, None, None)
        cls.scratch.cleanup()
        assert refs() == cls.before, "the clone that the tests ran from has changed"

    def joined(self, *prs: int) -> str:
        return reconstruct.joined(self.s, [self.ms[n] for n in prs])

    def test_two_as_they_really_landed(self) -> None:
        """The anchor: what `main` held once #632 and #634 had landed one after the other, and CI had passed."""
        real = self.s.name(f"{AFTER_TWO}^{{tree}}")
        self.assertEqual(self.joined(632, 634), real)
        self.assertEqual(self.joined(634, 632), real)

    def test_an_order_and_its_reverse(self) -> None:
        base, some = self.s.name(BASE), [self.ms[n] for n in HEADS]
        one, other = (r.serial(self.s, base, o) for o in (some, some[::-1]))
        self.assertEqual(reconstruct.last_tree(self.s, one), reconstruct.last_tree(self.s, other))
        self.assertEqual(reconstruct.last_tree(self.s, one), self.joined(*HEADS))
        self.assertNotEqual(one[-1], other[-1])
        self.assertEqual(one, r.serial(self.s, base, some), "the same members make the same commits")
        for m in some:
            self.s.git("merge-base", "--is-ancestor", m.head, one[-1])     # so GitHub shows each as merged
        self.assertEqual(r.faults(self.s, base, some, one[-1]), ())

    def test_each_line_has_one_owner(self) -> None:
        some = list(self.ms.values())
        owner, said = r.attribute(self.s, self.s.name(BASE), some, self.joined(*HEADS))
        self.assertEqual(said, ())
        self.assertEqual({n: sum(by == n for by in owner.values()) for n in HEADS}, {632: 4, 634: 6, 636: 4, 639: 4})
        self.assertTrue(all(line.startswith("+ ") for _, line in owner))
        # without one of them, its lines are nobody's
        _, said = r.attribute(self.s, self.s.name(BASE), some[1:], self.joined(*HEADS))
        self.assertEqual(sum("comes from nobody" in x for x in said), 4)

    def test_the_controls(self) -> None:
        for c in CONTROLS:
            with self.subTest(c.name):
                self.assertIn(c.why, {x.why for x in cases.tried(self.s, c.heads(self.s))})

    def test_a_made_up_change_passes(self) -> None:
        """Else the controls would show nothing: they are made in the same way."""
        head = cases.listed(self.s, self.s.edit(self.s.name(BASE), cases.module("Cleap.Bridge.I41Made", "import Cleap.Bridge.M29Range\n")))
        self.assertEqual(cases.tried(self.s, (head, self.s.name(HEADS[639]))), ())

    def test_633_stays_alone(self) -> None:
        said = r.prepare(self.s, self.s.name(BASE), cases.ALONE[0], self.s.name(cases.ALONE[1]))
        assert not isinstance(said, Member)
        self.assertEqual({x.why for x in said}, {Why.GENERATOR, Why.ALONE})

    def test_what_got_lost_is_named(self) -> None:
        base, some = self.s.name(BASE), list(self.ms.values())
        for name, tree in reconstruct.losses(self.s, self.ms).items():
            with self.subTest(name):
                self.assertFalse(self.s.generate(tree, base).complaints, "the generator is content")
                self.assertEqual(bool(r.faults(self.s, base, some, tree)), name != "nothing")

    def test_a_wrong_mode_is_a_fault(self) -> None:
        whole = self.joined(*HEADS)
        path = "scripts/m36/run.sh"
        was = self.s.tree(whole)[path]
        tree = self.s.changed(whole, {path: replace(was, mode="100644" if was.mode == "100755" else "100755")})
        self.assertEqual(r.faults(self.s, self.s.name(BASE), list(self.ms.values()), tree), (f"#639: its {path} isn't the reviewed one",))

    def test_the_header_of_a_list_is_read(self) -> None:
        """So the two are written from the base's own, never from a file of unknown content."""
        whole = self.joined(*HEADS)
        odd = {p: r.Blob("100644", self.s.blob("import Cleap.Bridge.AuditAll\n")) for p in WHITELIST}
        g = self.s.generate(self.s.changed(whole, odd), self.s.name(BASE))
        self.assertNotEqual(g.tree, whole)
        self.assertTrue(g.complaints)

    def test_taken_back(self) -> None:
        base, some = self.s.name(BASE), list(self.ms.values())
        tips = r.serial(self.s, base, some)
        tree, conflicts = r.reverted(self.s, tips[-1], tips[1], base)
        self.assertEqual(conflicts, WHITELIST)
        self.assertEqual(tree, self.joined(632, 636, 639))

    def test_the_live_tool_compares_paths_only(self) -> None:
        base, some = self.s.name(BASE), list(self.ms.values())
        self.assertIsInstance(batch_pilot.build(base, [(m.pr, m.head, "a member") for m in some[:2]], cwd=self.s.path), Conflict)
        lossy = self.s.commit(reconstruct.losses(self.s, self.ms)["one theorem renamed in #639's module"], [base], "lossy")
        self.assertTrue(batch_pilot.exactly(base, lossy, HEADS.values(), cwd=self.s.path))

    def test_the_whitelist(self) -> None:
        self.assertEqual(WHITELIST, opportunity.SHARED)
        self.assertLess(WHITELIST, pf.INVENTORY_WRITES)
        self.assertIn("Cleap/Category.lean", self.s.generator(self.s.name(BASE)))
        self.assertFalse(self.s.generator(self.s.name(BASE)) & WHITELIST)

    def test_union_refuses_two_owners_first(self) -> None:
        one = self.ms[639]
        other = replace(one, pr=1, landed=MappingProxyType(dict(one.landed)))
        said = r.union(self.s, self.s.name(BASE), [one, other])
        assert isinstance(said, tuple)
        self.assertEqual({x.why for x in said}, {Why.OVERLAP})


class Pure(unittest.TestCase):
    def test_moved(self) -> None:
        self.assertEqual(r.moved("a\nb\n", "b\nc\nc\n"), (Counter({"c": 2}), Counter({"a": 1})))
        self.assertEqual(r.moved("a\nb\n", "b\na\n"), (Counter(), Counter()))

    def test_lines_name_their_module(self) -> None:
        for path, line in ((r.EXAMPLES, '    (`Cleap.Bridge.M36Even, "a \\"b\\", c"),'), (IMPORTS, "import Cleap.Bridge.M36Even")):
            named = r.LINE[path].match(line)
            assert named is not None
            self.assertEqual(named[1], "Cleap.Bridge.M36Even")

    def test_difference(self) -> None:
        a, b, c = (r.Blob("100644", x) for x in "abc")
        self.assertEqual(r.difference({"x": a, "y": b}, {"y": c, "z": a}), {"x": None, "y": c, "z": a})


class Replay(unittest.TestCase):
    def test_the_rounds(self) -> None:
        for name, n in (("24 December", 73), ("25 December", 79)):
            r_ = opportunity.rounds()[name]
            self.assertEqual(len(r_.changes), n)
            self.assertLess(opportunity.met(r_, opportunity.APART), opportunity.met(r_, opportunity.JOINED))

    def test_everybody_lands_and_lean_stays_with_lean(self) -> None:
        for r_ in opportunity.rounds().values():
            for _, p in opportunity.POLICIES:
                o = pilot.replay(r_, p, price=pilot.Price(each=0.0))
                self.assertEqual(o.landed.keys(), {c.pr for c in r_.changes})
                for group in o.landings:
                    self.assertEqual(len({(r_.of[n].lean, r_.of[n].agda) for n in group}), 1)


if __name__ == "__main__":
    unittest.main()
