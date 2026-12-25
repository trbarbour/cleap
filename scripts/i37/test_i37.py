#!/usr/bin/env python3
"""Tests of step I37's scripts: `python3 scripts/i37/test_i37.py`. Made-up runs whose answers are known by hand, the recorded
data against the model, and the two controls of a reuse key (a changed import, a changed audit pin)."""
from __future__ import annotations

import json
import tempfile
import unittest
from collections.abc import Mapping
from pathlib import Path
from typing import Any

import landing_path as lp
import live_set
import reuse


def job(name: str, needs: tuple[str, ...], wait: float, *segments: tuple[str, float]) -> tuple[str, lp.Job]:
    return name, lp.Job(name, needs, wait, tuple(lp.Segment(s, t, "152-I18-closers" if s == lp.SELF_TEST else "") for s, t in segments))


# build ends at 10 + 100 = 110. The audit then ends at 110 + 5 + 80 = 195, the self-test at 110 + 5 + 120 = 235, and the
# Agda job, which runs beside all of them, at 10 + 0 + 215 = 225. The verdict: 235 + 5 = 240.
MADE_UP = lp.Run(dict([
    job("changes", (), 0, (lp.SETUP, 10)),
    job("build", ("changes",), 0, (lp.TOOLCHAIN, 20), (lp.REPLAY, 80)),
    job("audit", ("changes", "build"), 5, (lp.TOOLCHAIN, 20), (lp.AUDIT, 60)),
    job("self-test (a)", ("changes", "build"), 5, (lp.TOOLCHAIN, 20), (lp.SELF_TEST, 100)),
    job("agda (x)", ("changes",), 0, (lp.AGDA, 215)),
    job("all green", ("changes", "build", "audit", "self-test (a)", "agda (x)"), 0, (lp.GREEN, 5)),
]))


class Chain(unittest.TestCase):
    def test_longest_chain(self) -> None:
        self.assertEqual(MADE_UP.length(), 240)
        self.assertEqual([j.name for j in MADE_UP.chain()], ["changes", "build", "self-test (a)", "all green"])
        stages = lp.by_stage(MADE_UP.chain())
        self.assertEqual((stages[lp.TOOLCHAIN], stages[lp.WAIT], stages[lp.AUDIT], stages[lp.AGDA]), (40, 5, 0, 0))
        self.assertEqual(sum(stages.values()), 240)

    def test_a_job_beside_it_bounds_the_saving(self) -> None:
        # the self-test's 100 s save 10, since the Agda job then decides; without that job, 40, since the audit does
        self.assertEqual(MADE_UP.without(lp.SELF_TEST).length(), 230)
        no_agda = lp.Run({n: lp.Job(j.name, tuple(m for m in j.needs if m != "agda (x)"), j.wait, j.segments)
                          for n, j in MADE_UP.jobs.items() if n != "agda (x)"})
        self.assertEqual(no_agda.length() - no_agda.without(lp.SELF_TEST).length(), 40)
        # a stage of every job in the chain counts each time, a stage off the chain not at all
        self.assertEqual(no_agda.length() - no_agda.without(lp.TOOLCHAIN).length(), 40)
        self.assertEqual(no_agda.length() - no_agda.without(lp.AUDIT).length(), 0)
        # and savings don't add up: 40 for the tests and 0 for the audit alone, 100 for both
        self.assertEqual(no_agda.length() - no_agda.without(lp.AUDIT, lp.SELF_TEST).length(), 100)

    def test_what_if(self) -> None:
        self.assertEqual(lp.faster_replay(MADE_UP, 5).jobs["build"].runs, 25)
        early = lp.early_sources(MADE_UP)
        self.assertEqual(early.jobs["self-test (sources)"].runs, 120)       # the toolchain again, and the test
        self.assertEqual(early.ends()["self-test (sources)"], 130)          # it doesn't wait for the build
        self.assertEqual(early.jobs["self-test (a)"].runs, 20)

    def test_circle(self) -> None:
        with self.assertRaises(AssertionError):
            lp.Run(dict([job("a", ("b",), 0), job("b", ("a",), 0)])).ends()


class Overlaps(unittest.TestCase):
    def test_known_overlap(self) -> None:
        # chosen in [10, 40) and [50, 60), others in [30, 55): alone [10, 30) and [55, 60)
        self.assertEqual(lp.overlap(0, 100, [(10, 40), (50, 60)], [(30, 55)]), lp.Overlap(25, 40))

    def test_two_at_once_count_once(self) -> None:
        self.assertEqual(lp.overlap(0, 100, [(10, 40), (20, 30)], []), lp.Overlap(30, 30))

    def test_cut_to_the_step(self) -> None:
        self.assertEqual(lp.overlap(0, 20, [(-5, 10)], [(15, 90)]), lp.Overlap(10, 10))


def recorded(name: str, created: str, started: str, completed: str, steps: list[list[str]], **log: Any) -> Mapping[str, Any]:
    at = "2026-12-24T10:{}Z".format
    return {"name": name, "conclusion": "success", "created": at(created), "started": at(started), "completed": at(completed),
            "steps": [[n, "success", at(a), at(b)] for n, a, b in steps], **log}


class Recorded(unittest.TestCase):
    def test_build_step(self) -> None:
        build = recorded("build", "00:00", "00:10", "02:00", [["Set up job", "00:10", "00:12"], ["Build", "00:15", "01:55"]],
                         modules=[["2026-12-24T10:00:45", "Cleap.Core", 20.0], ["2026-12-24T10:01:35", "Cleap.Bridge.AuditAll", 60.0]])
        # the change's module in [25, 45), the audit's in [35, 95): alone [45, 95). 100 s of the step in all
        got = lp.segments_of(build)
        self.assertEqual({s.stage: s.seconds for s in got if s.stage != lp.SETUP}, {lp.REPLAY: 30, lp.CHANGED: 20, lp.WHOLE: 50})
        self.assertEqual(sum(s.seconds for s in got), 110)

    def test_every_landing(self) -> None:
        """`read` asserts that the model gives back every job's end, and that each job's segments fill its time."""
        landings, left = lp.read(lp.DATA)
        self.assertEqual((len(landings), left), (134, [510, 542]))
        for x in landings:
            stages = lp.by_stage(x.run.chain())
            self.assertAlmostEqual(sum(stages.values()), x.run.length())
            for stage, seconds in stages.items():
                # no saving is more than the stage's share of the longest chain
                saved = x.run.length() - x.run.without(stage).length()
                self.assertTrue(-1e-6 <= saved <= seconds + 1e-6, (x.pr, stage))

    def test_jobs_of_the_workflow(self) -> None:
        """`NEEDS` is ci.yml's."""
        text = (Path(__file__).resolve().parents[2] / ".github/workflows/ci.yml").read_text(encoding="utf-8")
        found: dict[str, tuple[str, ...]] = {}
        name = ""
        for line in text[text.index("\njobs:"):].splitlines():
            if line.startswith("  ") and line[2:3].isalpha() and line.endswith(":"):
                name = line.strip(" :").replace("all-green", "all green")
                found[name] = ()
            elif line.startswith("    needs: "):
                found[name] = tuple(line.removeprefix("    needs: ").strip("[]").split(", "))
        self.assertEqual({n: set(v) for n, v in found.items()}, {n: set(v) for n, v in lp.NEEDS.items()})


BASE: Mapping[str, str] = {
    **{p: "" for p in reuse.CHAIN_FILES},
    "scripts/module_chain.py": 'CLIENTS: Final = ("Cleap.Tests.Client",)\nRUNS: Final = ()\n',
    "Cleap/Tests/Client.lean": "module\nimport KicsLean.Linear\n", "KicsLean/Linear.lean": "module\nimport KicsLean.Core\n",
    "KicsLean/Core.lean": "module\n", "Cleap/Other.lean": "module\n", "Audit/pins/keys/A.pin": "A.c.L: missing proof: the walk fails\n",
}


class Keys(unittest.TestCase):
    def changed(self, before: Mapping[str, str], **edits: str) -> tuple[bool, bool]:
        """Whether the narrow and the broad key change. A path is written with `__` for `/` and `_0_` for `.`."""
        a = reuse.tree_of_texts(before)
        b = reuse.tree_of_texts({**before, **{k.replace("__", "/").replace("_0_", "."): v for k, v in edits.items()}})
        return reuse.chain_key(a) != reuse.chain_key(b), reuse.coverage_key(a) != reuse.coverage_key(b)

    def test_changed_import(self) -> None:
        with_import = {**BASE, "KicsLean/Core.lean": "module\nimport Cleap.Other\n"}
        # the import itself, two steps below the client
        self.assertEqual(self.changed(BASE, KicsLean__Core_0_lean=with_import["KicsLean/Core.lean"]), (True, True))
        # and from then on the module that it brought in, which had not mattered to the narrow key before
        self.assertEqual(self.changed(BASE, Cleap__Other_0_lean="module\n-- x\n"), (False, True))
        self.assertEqual(self.changed(with_import, Cleap__Other_0_lean="module\n-- x\n"), (True, True))
        # a key from the file list of the earlier run would miss it
        old = reuse.closure(reuse.tree_of_texts(BASE), ("Cleap.Tests.Client",))
        later = [reuse.tree_of_texts({**with_import, "Cleap/Other.lean": t}) for t in ("module\n", "module\n-- x\n")]
        self.assertEqual(*(reuse.key(t, old, "") for t in later))

    def test_changed_audit_pin(self) -> None:
        self.assertEqual(self.changed(BASE, Audit__pins__keys__A_0_pin="A.c.L: missing proof: a wrong local reason\n"), (False, True))
        self.assertEqual(self.changed(BASE, Audit__pins__keys__B_0_pin="new\n"), (False, True))
        # a key of the modules alone would miss it, and `lake exe coverage` refuses such a pin (self-test 120)
        lean = [frozenset(p for p in t if p.endswith(".lean")) for t in (BASE,)][0]
        doctored = {**BASE, "Audit/pins/keys/A.pin": "A.c.L: missing proof: a wrong local reason\n"}
        self.assertEqual(*(reuse.key(reuse.tree_of_texts(t), lean, "") for t in (BASE, doctored)))

    def test_the_rest_of_the_key(self) -> None:
        self.assertEqual(self.changed(BASE, **{"lean-toolchain": "leanprover/lean4:v4.37.1\n"}), (True, True))
        self.assertEqual(self.changed(BASE, **{"scripts__lean_header_0_py": "# another\n"}), (True, True))
        self.assertEqual(self.changed(BASE, doc__X_0_md="x", agda__Y_0_agda="y"), (False, False))
        t = reuse.tree_of_texts(BASE)
        self.assertNotEqual(reuse.chain_key(t, "ubuntu-24.04 1"), reuse.chain_key(t, "ubuntu-24.04 2"))

    def test_a_missing_file_is_refused(self) -> None:
        with self.assertRaises(AssertionError):
            reuse.chain_key(reuse.tree_of_texts({p: t for p, t in BASE.items() if p != "lean-toolchain"}))


class LiveSet(unittest.TestCase):
    def test_both_readers(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            for name, key, outputs in (("A.trace", "aa", {"o": ["1.olean"]}), ("bin/exe.trace", "bb", "2")):
                (d / name).parent.mkdir(exist_ok=True)
                (d / name).write_text(json.dumps({"outputs": outputs, "depHash": key}))
            (d / "listed").write_text('"2026-03-17"\n["aa","9.ltar"]\n["bb","2"]\n')
            self.assertEqual(live_set.from_traces(d), {"aa": "none.ltar", "bb": "2"})
            self.assertEqual(live_set.from_list(d / "listed"), {"aa": "9.ltar", "bb": "2"})


if __name__ == "__main__":
    unittest.main()
