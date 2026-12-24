#!/usr/bin/env python3
"""pairs.py TOOLCHAINS OUT: a declaration changed between two versions, under a theorem whose own text is the same.

The controls alter the judge's input. Here each case is two source files, the one compiled and recorded by 4.36.0 and the
other compiled and judged by 4.37.1, so everything between the source and the verdict takes part (doc/TASK-I17E.md, T2
and T3). `run.sh small` builds the programs in OUT first.
"""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
OLD, NEW = "4.36.0", "4.37.1"
ID = "theorem claim (x : Token) : x = x := rfl"
OTHER = "rests on another definition"
CHANGED = "rests on a changed definition"


class Case(NamedTuple):
    old: str
    new: str
    theorem: str
    mark: str
    """What the judge must say of the statement of `claim`, whose own text is the same in both files."""


CASES = {
    "nothing changed": Case("inductive Token | one", "inductive Token | one", ID, ""),
    "a second constructor": Case("inductive Token | one", "inductive Token | one | two", ID, OTHER),
    "constructors exchanged": Case("inductive Token | one | two", "inductive Token | two | one", ID, OTHER),
    "a field of another type": Case("inductive Token | one (n : Nat)", "inductive Token | one (n : Fin 3)", ID, OTHER),
    "an index in place of a parameter": Case(
        "inductive Token : Bool → Type | t : Token true | f : Token false",
        "inductive Token (b : Bool) : Type | t : Token b | f : Token b",
        "theorem claim (x : Token true) : x = x := rfl", OTHER),
    "another type in the group": Case(
        "inductive Token | one",
        "mutual\ninductive Token | one\ninductive Other | of (t : Token)\nend", ID, OTHER),
    "a predicate that says less": Case(
        "def Good (n : Nat) : Prop := n < 10", "def Good (_ : Nat) : Prop := True",
        "theorem claim : ∃ n, Good n := ⟨3, by unfold Good; decide⟩", OTHER),
    "a change that the new text goes round": Case(
        "def seed := 1\ndef same := seed\ndef Good (n : Nat) : Prop := n = same",
        "def seed := 2\ndef same := seed\ndef Good (n : Nat) : Prop := n = 2",
        "theorem claim : ∃ n, Good n := ⟨_, rfl⟩", OTHER),
    # The review after PR 401: the old body names a helper whose own text is the same, over one that has changed.
    "a dependency that disappears": Case(
        "def leaf : Bool := false\ndef middle : Bool := leaf\ndef p : Bool := middle",
        "def leaf : Bool := true\ndef middle : Bool := leaf\ndef p : Bool := true",
        "theorem claim : p = p := rfl", OTHER),
    "a dependency that disappears and was the same": Case(
        "def leaf : Bool := false\ndef middle : Bool := leaf\ndef p : Bool := middle",
        "def leaf : Bool := false\ndef middle : Bool := leaf\ndef p : Bool := false",
        "theorem claim : p = p := rfl", CHANGED),
    "the same predicate in other words": Case(
        "def Good (n : Nat) : Prop := n < 10", "def Good (n : Nat) : Prop := Nat.succ n ≤ 5 + 5",
        "theorem claim : ∃ n, Good n := ⟨3, by unfold Good; decide⟩", CHANGED),
}


def main(toolchains: Path, out: Path) -> int:
    def run(version: str, *command: str | Path) -> subprocess.CompletedProcess[str]:
        lean = toolchains / f"lean-{version}-linux"
        env = os.environ | {"PATH": f"{lean}/bin:{os.environ['PATH']}", "LEAN_RELEASE": f"{lean}/lib/lean"}
        return subprocess.run([str(c) for c in command], env=env, capture_output=True, text=True)

    def program(version: str, name: str) -> Path:
        return out / f"package-{version}/.lake/build/bin/{name}"

    bad = 0
    none = HERE / "excluded-none.tsv"
    for i, (name, case) in enumerate(CASES.items()):
        at = out / f"pairs/{i}"
        for version, text in ((OLD, case.old), (NEW, case.new)):
            tree = at / version
            (tree / "Pair").mkdir(parents=True, exist_ok=True)
            source = at / ("Old.lean" if version == OLD else "New.lean")
            source.write_text(f"{text}\n{case.theorem}\n", encoding="utf-8")
            built = run(version, "lean", f"--root={at}", source, "-o", tree / "Pair/Main.olean")
            if built.returncode:
                raise SystemExit(f"pairs: {name}, {version}: {built.stdout}{built.stderr}")
        taken = run(OLD, program(OLD, "inventory"), at / OLD, none, at / "rows.tsv", at / "records")
        if taken.returncode:
            raise SystemExit(f"pairs: {name}: {taken.stdout}{taken.stderr}")
        judged = run(NEW, program(NEW, "check"), at / NEW, none, at / "rows.tsv", at / "records", at / "judged", "stock")
        if not judged.stdout.endswith(("accepted\n", "refused\n")):
            raise SystemExit(f"pairs: {name}: {judged.stdout}{judged.stderr}")
        rows = [r.split("\t") for r in (at / "judged/verdict.tsv").read_text(encoding="utf-8").splitlines()]
        found = [(r[3], r[7]) for r in rows if r[0] == '"claim"']
        if found != [("within its budget", case.mark)]:
            bad += 1
            print(f"pairs: WRONG on {name}: {found}")
    print(f"pairs: {len(CASES)} cases, {bad} wrong")
    return 1 if bad else 0


if __name__ == "__main__":
    match sys.argv[1:]:
        case [t, o]: raise SystemExit(main(Path(t).resolve(), Path(o).resolve()))
        case _: raise SystemExit(f"usage: {__doc__}")
