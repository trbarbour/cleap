#!/usr/bin/env python3
"""Step M13: what the checks and searches cost in Lean's kernel, on a sample drawn with a fixed seed.

    kernel.py DIR [COUNT]

DIR has the output of `m13 base SET` and `m13 sums SET` as SET.base and SET.sums, for the sets A, B and C. For each reason why
`guardsClash` leaves a system open, COUNT systems (6) are drawn, and as many that a trial answers. Each computation runs in
a process of its own, one at a time, and is given up after 30 seconds. Milliseconds, tab separated, on standard output."""
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
HEAD = """import Measure
open Cleap.Bridge.LeastPoint Cleap.Bridge.M13Sum Cleap.Bridge.AbsCases
open Lean Elab Command Meta in
elab "time " t:term : command => liftTermElabM do
  let e ← Term.elabTermEnsuringType t (mkConst ``Bool); Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let t0 ← IO.monoMsNow
  let r ← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} e)
  let t1 ← IO.monoMsNow
  IO.println s!"{t1 - t0} {r.isConstOf ``Bool.true}"
def isNo : Summed → Bool | .refuted _ => true | _ => false
"""
# What is timed: a name, and a Boolean about the system s of n unknowns, with the vector v that elimination gives.
RUNS = [
    ("search", "(match searchFrom {n} (cons {s}) with | .undecided .. => true | _ => false)"),
    ("root pairs", "(findAtXS true pairProposer [] .freeN .nil (query {n} {s})).isSome"),
    ("root elimination", "(findAtXS true elim [] .freeN .nil (query {n} {s})).isSome"),
    ("root check", "checkX (.freeN {n} {v}) .nil (query {n} {s})"),
    ("cases with sums", "isNo (searchSum elim true (cons {s}) points [List.replicate {n} 0])"),
    ("trials", "(trialsBy look {n} (cons {s})).isSome"),
    ("trials, cycle first", "(trialsBy lookCycle {n} (cons {s})).isSome"),
]


def run(text: str) -> str:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(HEAD + "time " + text + "\n")
    try:
        out = subprocess.run(["lake", "env", "lean", "-j1", "-M", "6000", f.name], cwd=HERE, text=True,
                             capture_output=True, timeout=30)
    except subprocess.TimeoutExpired:
        return "over 30 s"
    finally:
        Path(f.name).unlink()
    m = re.search(r"^(\d+) (true|false)$", out.stdout, re.M)
    return f"{m[1]} {m[2]}" if m else "error: " + (out.stdout + out.stderr)[:200].replace("\n", " ")


def main() -> None:
    where = Path(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    groups: dict[str, list[tuple[str, str, str, str]]] = {}
    for name in "ABC":
        for line in (where / f"{name}.base").open():
            f = line.rstrip("\n").split("\t")
            if f[4] != "-":
                groups.setdefault(f[4], []).append((f[0], f[1], f[8].split("/", 5)[5], f[11]))
        for line in (where / f"{name}.cycle").open():
            f = line.rstrip("\n").split("\t")
            if f[2] == "yes":
                groups.setdefault("answered by a trial", []).append((f[0], f[1], "-", f[8]))
    rng = random.Random(13)
    print("\t".join(["reason", "system"] + [r[0] for r in RUNS]))
    for reason in sorted(groups):
        for system, n, v, s in rng.sample(groups[reason], count):
            row = [reason, system]
            for _, text in RUNS:
                row.append("-" if "{v}" in text and v == "-" else run(text.format(n=n, s=s, v=v)))
            print("\t".join(row), flush=True)


main()
