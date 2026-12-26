#!/usr/bin/env python3
"""Step REP34: what one family of five observations costs to build, by hand and from one line.

    lake build Cleap.Tests.REP34Producer Cleap.Tests.REP11Queries && python3 scripts/rep34/cost.py [ROUNDS]

Each arm is one Lean file about the pair `(false, false) <|> (true, true)`, compiled by a new process with the project's
options. An arm's figure is the wall time of the process, imports included; `imports` shows that share. All arms have the
same imports. The order is reversed in every second round. The first round is shown apart: its files may come from
the disk. Nothing in the repository is written. For a study, not for CI.
"""

from __future__ import annotations

import os
import platform
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Final

REPO: Final = Path(__file__).resolve().parents[2]
OPTIONS: Final = ("-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dbackward.match.sparseCases=false")
TEXT: Final = "(false, false) <|> (true, true)"

IMPORTS: Final = """import Cleap.Tests.REP34Producer
import Cleap.Tests.REP11Queries
open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.See Cleap.Trace.Five
open Cleap.Trace.Constructor (Covers Tests)
open Cleap.Tests.REP34Producer
open KicsLean (ID Supply)
namespace Cost
"""

QUERIES: Final = f"""@[logic] def x.whole : Bool × Bool := {TEXT}
@[logic] def x.first : Bool := match {TEXT} with | (a, _) => a
@[logic] def x.second : Bool := match {TEXT} with | (_, b) => b
@[logic] def x.seen : Bool := match {TEXT} with | (_, _) => false
@[logic] def x.reverse : Bool × Bool := let p := {TEXT}; (p.2, p.1)
"""

# The evidence as steps REP11, REP26 and REP30 write it, one command or declaration in each entry.
EVIDENCE: Final = (
    "def x.term : Tm [] (.pair .bit .bit) := .choice 1 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit true))",
    "#logic_follows_match x.whole against x.term as follows",
    "#logic_follows_match x.first against (.fst x.term) as follows",
    "#logic_follows_match x.second against (.snd x.term) as follows",
    "#logic_follows_match x.reverse against (.letS x.term backward) as follows",
    """theorem x.tests : ∀ n, Tests (x.seen.M1.L n fun _ => .false) :=
  reads_levels ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩""",
    """def x.places : ID → Option Nat
  | .prog [0] => some 1
  | _ => none""",
    """theorem x.origins : Origins x.places x.term :=
  origins_of fun
    | 0, [], _, _, h => h
    | 0, _ :: _, _, _, h => nomatch h
    | _ + 1, _, _, hk, _ => absurd (Nat.lt_of_succ_lt_succ hk) (Nat.not_lt_zero _)""",
    "theorem x.covers (n : Nat) : Covers x.places x.term n := Constructor.covers_of_placed x.origins",
    """def x.four (n : Nat) : Queries x.term n := ⟨x.whole.L, x.first.L, x.second.L, x.reverse.L,
  x.whole.follows n, x.first.follows n, x.second.follows n, x.reverse.follows n⟩""",
    """def x.five (n : Nat) : Five x.term n :=
  ⟨x.four n, x.places, x.origins, .of_eq x.seen.L (x.tests n) rfl x.places (x.covers n)⟩""",
)

# The same bundle by `Five.assemble` of this step, still by hand: the term's own table takes the place of four entries.
ASSEMBLED: Final = (*EVIDENCE[:6],
    """def x.five : ∀ n, Five x.term n := Five.assemble x.term x.whole.L x.first.L x.second.L x.reverse.L x.seen.L
  x.whole.follows x.first.follows x.second.follows x.reverse.follows x.tests fun _ => rfl""")

ARMS: Final[dict[str, str]] = {
    "imports": "",
    "five queries by hand": QUERIES,
    "queries and evidence by hand": QUERIES + "\n".join(EVIDENCE),
    "the same with `Five.assemble`": QUERIES + "\n".join(ASSEMBLED),
    "producer without the inspector":
        f'run_cmd produceFive `x "{TEXT}" (inspector := fun _ _ _ => return .ok ())',
    "producer": f'run_cmd produceFive `x "{TEXT}"',
    "producer, two families": f'run_cmd produceFive `x "{TEXT}"\nrun_cmd produceFive `y "{TEXT}"',
}


def compile_arm(directory: Path, body: str) -> tuple[float, int]:
    """The seconds and the size of the `.olean`; anything but a clean compilation is an error."""
    source = directory / "Arm.lean"
    olean = directory / "Arm.olean"
    source.write_text(IMPORTS + body + "\nend Cost\n", encoding="utf-8")
    start = time.monotonic()
    run = subprocess.run(["lake", "env", "lean", *OPTIONS, f"--root={directory}", "-o", str(olean), str(source)], cwd=REPO,
                         capture_output=True, text=True, check=False)
    seconds = time.monotonic() - start
    if run.returncode != 0 or "error" in run.stdout:
        raise SystemExit(f"an arm failed:\n{run.stdout}{run.stderr}")
    return seconds, olean.stat().st_size


def main(rounds: int) -> None:
    if rounds < 2:
        raise SystemExit("at least two rounds: the first is shown apart")
    times: dict[str, list[float]] = {arm: [] for arm in ARMS}
    sizes: dict[str, int] = {}
    with tempfile.TemporaryDirectory() as name:
        for i in range(rounds):
            order = list(ARMS) if i % 2 == 0 else list(reversed(ARMS))
            for arm in order:
                seconds, sizes[arm] = compile_arm(Path(name), ARMS[arm])
                times[arm].append(seconds)
    lean = subprocess.run(["lake", "env", "lean", "--version"], cwd=REPO, capture_output=True, text=True, check=True)
    print(f"{lean.stdout.strip()}; {platform.platform()}, {os.cpu_count()} cores; {rounds} rounds, no failure")
    for label, evidence in (("by hand", EVIDENCE), ("with `Five.assemble`", ASSEMBLED)):
        print(f"evidence {label}: {len(evidence)} declarations and commands, "
              f"{sum(e.count(chr(10)) + 1 for e in evidence)} lines")
    print("| Arm | First, s | Median of the others, s | Least | Most | `.olean`, KiB |\n| --- | --- | --- | --- | --- | --- |")
    for arm, first_and_rest in times.items():
        first, *rest = first_and_rest
        print(f"| {arm} | {first:.2f} | {statistics.median(rest):.2f} | {min(rest):.2f} | {max(rest):.2f} | "
              f"{sizes[arm] // 1024} |")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
