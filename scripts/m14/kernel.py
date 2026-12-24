#!/usr/bin/env python3
"""Step M14: what the finder costs in Lean's kernel, by how many combinations the elimination makes.

    kernel.py DIR

DIR has SET.find of `run.sh`. For each size, the systems nearest to it are taken, one that a sum refutes and one that no pair and no sum
refutes; the two nearest to the advised budget; and two where both eliminations stop. Each computation runs in a process of its own, one at a time, with
30 seconds and 6 GB. Milliseconds in the kernel, tab separated, on standard output."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
HEAD = """import Measure
open Cleap.Bridge.M14Find Cleap.Bridge.AbsCases
open Lean Elab Command Meta in
elab "time " t:term : command => liftTermElabM do
  let e ← Term.elabTermEnsuringType t (mkConst ``Bool); Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let t0 ← IO.monoMsNow
  let r ← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} e)
  let t1 ← IO.monoMsNow
  IO.println s!"{t1 - t0} {r.isConstOf ``Bool.true}"
"""
RUNS = [
    ("pairs", "(findAtXS true pairProposer [] .freeN .nil (query {n} {s})).isSome"),
    ("pairs, then sums", "(findAtXS true (pairsThen wide) [] .freeN .nil (query {n} {s})).isSome"),
    ("the same, one combination last", "(findAtXS true (pairsThenSharp advised) [] .freeN .nil (query {n} {s})).isSome"),
    ("check of the sum", "checkX (.freeN {n} {v}) .nil (query {n} {s})"),
]


def run(text: str) -> str:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(HEAD + "time " + text + "\n")
    try:
        out = subprocess.run(["lake", "env", "lean", "-j1", "-M", "6000", f.name], cwd=HERE, text=True, capture_output=True, timeout=30)
    except subprocess.TimeoutExpired:
        return "over 30 s"
    finally:
        Path(f.name).unlink()
    m = re.search(r"^(\d+) (true|false)$", out.stdout, re.M)
    return f"{m[1]} {m[2]}" if m else "error: " + (out.stdout + out.stderr)[:200].replace("\n", " ")


def main() -> None:
    lines = [line.rstrip("\n").split("\t") for name in "ABCE" for line in (Path(sys.argv[1]) / f"{name}.find").open()]
    combos = {f[0]: int(f[9].split("/")[0]) for f in lines}
    last = {f[0]: int(f[14].split("/")[0]) for f in lines}
    picked = []
    for size in (10, 100, 1000, 2500, 4900):
        for kind in ("sum", "none"):
            picked.append(min((f for f in lines if f[4] == kind and combos[f[0]] <= 5000), key=lambda f: abs(combos[f[0]] - size)))
    picked += [min((f for f in lines if f[5] == kind), key=lambda f: abs(last[f[0]] - 490)) for kind in ("sum", "none")]
    picked += [f for f in lines if f[4] == f[5] == "stopped"][:2]
    print("\t".join(["system", "finder", "unknowns", "guards", "combinations", "with one last"] + [r[0] for r in RUNS]))
    for f in picked:
        row = [f[0], f[5], f[1], f[2], str(combos[f[0]]), str(last[f[0]])]
        for _, text in RUNS:
            row.append("-" if "{v}" in text and f[16] == "-" else run(text.format(n=f[1], s=f[18], v=f[16])))
        print("\t".join(row), flush=True)


main()
