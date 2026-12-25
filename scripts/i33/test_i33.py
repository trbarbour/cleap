#!/usr/bin/env python3
"""Tests of variants.py and of trial.py's cases. Reads commits only; no Lean and no network. Usage, in a clone that holds the baseline:

    scripts/i33/test_i33.py      one line for each test; exit 1 at a failure
"""
from __future__ import annotations

import dataclasses
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Final

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import trial as tr         # noqa: E402
import variants as vs      # noqa: E402
import census as cs        # noqa: E402

TREE: Final = cs.read_tree(vs.ROOT, vs.BASELINE)
APART: Final = frozenset({"AuditFixtures/ClassicalComments.lean", "AuditFixtures/ClassicalText.lean"})
# Which ways report the planted fixture. Where the build makes it, a report is wrong; where nothing does, silence is.
SAID: Final[dict[str, frozenset[str]]] = {
    "disconnected": frozenset(vs.WAYS), "comment": frozenset(vs.WAYS), "root-unused": frozenset(vs.WAYS),
    "script-runs": frozenset(vs.WAYS), "script-reads": frozenset(vs.WAYS),
    "direct": frozenset(), "indirect": frozenset({"direct"}), "bridge": frozenset({"direct", "tests", "two"}),
    "root": frozenset({"direct", "tests", "two", "heads"}), "head-lost": frozenset({"targets"}),
}


def test_baseline() -> str:
    v = vs.view(TREE)
    assert len(v.fixtures) == 31 and v.fixtures - v.built == APART and len(v.fixtures & v.default) == 24
    said = vs.judge(v)
    assert {n: len(s.wrong) for n, s in said.items()} == {"direct": 9, "tests": 5, "two": 0, "heads": 0, "targets": 5}
    assert not any(s.missed for s in said.values())
    return "31 fixtures: 24 by `lake build`, 5 by a self-test's own build, 2 by nothing; two ways report just those 2"


def test_planted() -> str:
    assert SAID.keys() == {n for n, c in tr.CASES.items() if not c.excepted}
    for name, ways in SAID.items():
        case = tr.CASES[name]
        v = vs.view(dataclasses.replace(TREE, texts={**TREE.texts, **tr.files_of(case, TREE.texts.__getitem__)}))
        assert (tr.NEW in v.default) == case.built, name
        assert {n for n, s in vs.judge(v).items() if tr.NEW in s.reported} == ways, name
        assert ("heads" in ways) == case.reported, name
    return f"{len(SAID)} planted cases, each way says what is written down"


def test_patch() -> str:
    """The patch fits the baseline, touches the inventory's three files only, and names just the fixtures that nothing builds."""
    with tempfile.TemporaryDirectory() as d:
        for p in (tr.HAND, "Audit/InventoryMain.lean", "Audit/InventoryTests.lean"):
            f = Path(d, p)
            f.parent.mkdir(exist_ok=True)
            f.write_text(TREE.texts[p])
        subprocess.run(["git", "apply", str(tr.HERE / "rule.patch")], cwd=d, check=True)
        text = Path(d, tr.HAND).read_text()
    entries = text.split("def uncompiledFixtures : List Entry := [\n")[1].split("  ]\n")[0].splitlines()
    assert {e.split("`")[1].split(",")[0].replace(".", "/") + ".lean" for e in entries} == APART
    return "rule.patch fits, and its exceptions are the 2 fixtures that nothing builds"


def main() -> int:
    for test in (test_baseline, test_planted, test_patch):
        print(f"{test.__name__}: {test()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
