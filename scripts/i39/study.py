#!/usr/bin/env python3
"""Step I39: why the copy of the fixtures that the E5 gate used until 25 December 2026 was refused unmodified.

Rebuilds that copy with three things varied one at a time: its imports, its module name, and Lean's
options. Then applies C3 and C3b to the one copy that is accepted, and tries that gate's judgement
on a check that no longer refuses. Writes one line a run to scripts/i39/results.tsv; fails when a
statement of doc/reports/REPORT-I39.md, section 3, no longer holds. Needs a built tree.
Usage: python3 scripts/i39/study.py [--jobs N]   (a run takes about a minute and 2 GB)
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Final

ROOT: Final = Path(__file__).resolve().parents[2]
FIXTURES: Final = "Cleap.Bridge.E5Registration"
C3: Final = "J3: the generator command `Cleap.Meta.elabLogicTier` has no registration fixture"
C3B: Final = "J3: the generator module `Cleap.Bridge.ReachSupp` is not imported here"
PROJECT_OPTIONS: Final[dict[str, bool]] = {
    "autoImplicit": False, "relaxedAutoImplicit": False, "backward.match.sparseCases": False}
TAIL: Final = """
#registration_check command Cleap.Meta.PairEnvEmit.elabLogicPairShape in
#logic_pair_shape Cleap.Bridge.P11Query.qa.L

#registration_complete
"""


class Imports(Enum):
    GATE = "the gate's three"  # what e9_complete() of the old gate added
    ALL = "E9Tests, all"  # every import of the module that runs the completeness check
    FULL = "E9Tests, without E8Tests"  # E8Tests imports the original of the copied module


class Identity(Enum):
    STDIN = "_stdin"  # what `lean FILE` calls a file
    OWN = FIXTURES


class Mutation(Enum):
    NONE = "none"
    C3 = "C3"
    C3B = "C3b"
    SOFT = "C3, check reports only"


@dataclass(frozen=True)
class Case:
    imports: Imports
    identity: Identity
    project_options: bool
    mutation: Mutation


@dataclass(frozen=True)
class Outcome:
    exit_code: int
    guards: int  # `#guard_msgs` mismatches
    others: int  # errors of neither other kind
    faults: tuple[str, ...]  # the J3 lines

    @property
    def clean(self) -> bool:
        return self.exit_code == 0 and not (self.guards or self.others or self.faults)

    def refused_only(self, message: str) -> bool:
        return (self.exit_code != 0 and not (self.guards or self.others)
                and len(self.faults) == 1 and self.faults[0].startswith(message))

    def gate_passes(self, message: str) -> bool:
        """The judgement of the gate before this step: any refusal, and the message somewhere."""
        return self.exit_code != 0 and any(f.startswith(message) for f in self.faults)


def replace_once(text: str, old: str, new: str) -> str:
    assert text.count(old) == 1, f"{old!r} occurs {text.count(old)} times, not once"
    return text.replace(old, new)


def imports_of(kind: Imports) -> list[str]:
    if kind is Imports.GATE:
        return ["import Audit.Registration", "import Cleap.Bridge.G4Query", "import Cleap.Bridge.B8Client"]
    text = (ROOT / "Cleap/Bridge/E9Tests.lean").read_text()
    lines = re.findall(r"^import \S+$", text, re.MULTILINE)
    assert "import Cleap.Bridge.E8Tests" in lines, "E9Tests no longer imports E8Tests"
    return [x for x in lines if kind is Imports.ALL or x != "import Cleap.Bridge.E8Tests"]


def source(case: Case) -> str:
    fixtures = (ROOT / "Cleap/Bridge/E5Registration.lean").read_text()
    text = "\n".join(imports_of(case.imports)) + "\n" + fixtures + TAIL
    if case.mutation in (Mutation.C3, Mutation.SOFT):
        text = replace_once(text, "\n#registration_check command Cleap.Meta.elabLogicTier in\n",
                            "\n#registration_check excluded Cleap.Meta.elabLogicTier in\n")
    if case.mutation is Mutation.C3B:
        text = replace_once(text, "\nimport Cleap.Bridge.ReachSupp\n", "\n")
    if case.mutation is Mutation.SOFT:
        soft = (ROOT / "scripts/i39/soft.lean.txt").read_text()
        text = replace_once(text, "\n#registration_complete\n", "\n" + soft)
    return text


def run(case: Case) -> Outcome:
    with tempfile.TemporaryDirectory() as d:
        file, setup = Path(d) / "Copy.lean", Path(d) / "setup.json"
        file.write_text(source(case))
        setup.write_text(json.dumps({
            "name": case.identity.value, "package": "KicsLean", "isModule": False, "importArts": {},
            "plugins": [], "dynlibs": [], "options": PROJECT_OPTIONS if case.project_options else {}}))
        done = subprocess.run(["lake", "-q", "env", "lean", f"--setup={setup}", str(file)], cwd=ROOT,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
        errors = re.findall(rf"^{re.escape(str(file))}:\d+:\d+: error: (.*)$", done.stdout, re.MULTILINE)
    guards = sum("#guard_msgs" in e for e in errors)
    counted = sum(re.fullmatch(r"registration: \d+ fault\(s\)", e) is not None for e in errors)
    faults = tuple(re.findall(r"^J3: .*$", done.stdout, re.MULTILINE))
    return Outcome(done.returncode, guards, len(errors) - guards - counted, faults)


GATE, ALL, FULL = Imports.GATE, Imports.ALL, Imports.FULL
STDIN, OWN = Identity.STDIN, Identity.OWN
AS_NOW: Final = Case(GATE, STDIN, False, Mutation.NONE)
ACCEPTED: Final = Case(FULL, OWN, True, Mutation.NONE)

# Each statement of the report, with the case it is about.
CLAIMS: Final[list[tuple[Case, str, Callable[[Outcome], bool]]]] = [
    (AS_NOW, "the gate's copy is refused unmodified", lambda o: o.exit_code != 0 and len(o.faults) > 0),
    (Case(GATE, STDIN, True, Mutation.NONE), "with the project's options, name mismatches and faults stay",
     lambda o: o.guards > 0 and o.others == 0 and len(o.faults) > 0),
    (Case(GATE, OWN, False, Mutation.NONE), "with its own name, option errors and faults stay",
     lambda o: o.guards > 0 and o.others > 0 and len(o.faults) > 0),
    (Case(GATE, OWN, True, Mutation.NONE), "with both, only the faults stay",
     lambda o: o.guards == 0 and o.others == 0 and len(o.faults) > 0),
    (Case(FULL, STDIN, False, Mutation.NONE), "with the imports alone, no fault stays",
     lambda o: o.guards > 0 and not o.faults),
    (Case(ALL, OWN, True, Mutation.NONE), "with every import the copy clashes with its original",
     lambda o: o.others > 0),
    (ACCEPTED, "with all three the copy is accepted", lambda o: o.clean),
    (Case(FULL, OWN, True, Mutation.C3), "C3: the intended fault alone", lambda o: o.refused_only(C3)),
    (Case(FULL, OWN, True, Mutation.C3B), "C3b: the intended fault alone", lambda o: o.refused_only(C3B)),
    (Case(GATE, STDIN, False, Mutation.C3), "the gate passes C3", lambda o: o.gate_passes(C3)),
    (Case(GATE, STDIN, False, Mutation.C3B), "the gate passes C3b", lambda o: o.gate_passes(C3B)),
    (Case(GATE, STDIN, False, Mutation.SOFT), "the gate passes C3 for a check that doesn't refuse",
     lambda o: o.gate_passes(C3)),
    (Case(FULL, OWN, True, Mutation.SOFT), "on the accepted copy that check is seen not to refuse",
     lambda o: o.exit_code == 0 and o.faults[0].startswith(C3)),
]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    jobs: int = parser.parse_args().jobs
    with ThreadPoolExecutor(jobs) as pool:
        outcomes = list(pool.map(run, [case for case, _, _ in CLAIMS]))
    rows = ["imports\tmodule name\toptions\tchange\texit\tguard mismatches\tother errors\tfaults\tstatement\tholds"]
    failed = 0
    for (case, claim, holds), o in zip(CLAIMS, outcomes, strict=True):
        good = holds(o)
        failed += not good
        rows.append("\t".join([
            case.imports.value, case.identity.value, "project" if case.project_options else "Lean's",
            case.mutation.value, str(o.exit_code), str(o.guards), str(o.others), str(len(o.faults)),
            claim, "yes" if good else "NO"]))
    (ROOT / "scripts/i39/results.tsv").write_text("\n".join(rows) + "\n")
    print("\n".join(rows))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
