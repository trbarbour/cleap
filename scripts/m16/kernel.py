#!/usr/bin/env python3
"""Step M16: what the bounds, the check and the finder cost in Lean's kernel.

    kernel.py DIR [COUNT]

DIR has the output of `run.sh` for the sets A, B, C and E. Every system that one sum refutes only above the raised bounds is timed, and for
comparison COUNT systems (8), drawn with a fixed seed, of those that a sum at zero refutes and of those that neither refutes. Three processes
with one thread each, the median of three, but a finder once. Milliseconds, tab separated, on standard output."""
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import median

from summary import System, marginal, read

HERE = Path(__file__).resolve().parent
HEAD = """import Measure
open Cleap.Bridge.LeastPoint Cleap.Bridge.M13Sum Cleap.Bridge.AbsCases Cleap.Bridge.M16Root
open Lean Elab Command Meta in
elab "time " k:num s:str t:term : command => liftTermElabM do
  let e ← Term.elabTermEnsuringType t (mkConst ``Bool); Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let mut out := s.getString
  let mut value := ""
  for _ in List.range k.getNat do
    let t0 ← IO.monoNanosNow
    let r ← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} e)
    let t1 ← IO.monoNanosNow
    out := out ++ s!" {(t1 - t0) / 1000}"
    value := s!"{r.isConstOf ``Bool.true}"
  IO.println s!"{out} {value}"
"""
# What is timed: a name, and a Boolean about the guards {g} of {n} unknowns, with the vector {v} and the raised bounds {r}.
RUNS = [
    ("bounds", "decide (rootBound {n} {g} = {r})"),
    ("rounds", "decide (byRounds {n} {g} = {q})"),
    ("sum at given bounds", "sumOk {g} {r} {v}"),
    ("sum at zero", "sumOk {g} (zeros {n}) {v}"),
    ("whole check", "rootOk {n} {g} {v}"),
    ("pairs at zero", "(Cleap.Bridge.M16Root.find? pairProposer {n} {g} .start).isSome"),
    ("pairs above", "(Cleap.Bridge.M16Root.find? pairProposer {n} {g} .raised).isSome"),
]


def timed(group: str, systems: list[System]) -> list[str]:
    text = HEAD
    for k, s in enumerate(systems):
        g = "[" + ", ".join(f"⟨{i + 1}, {cs}, {c}⟩" for i, (cs, c) in enumerate(s.guards)) + "]"
        for i, (_, t) in enumerate(RUNS):
            if "{v}" not in t or s.cert != "-":
                text += f'time {1 if "find?" in t else 3} "{k} {i}" ' + t.format(n=s.n, g=g, v=s.cert, r=s.raised, q=s.rounds) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean") as f:
        f.write(text)
        f.flush()
        out = subprocess.run(["lake", "env", "lean", "-j1", "-M", "8000", f.name], cwd=HERE, text=True, capture_output=True)
    assert out.returncode == 0, out.stdout[-2000:] + out.stderr[-2000:]
    cells: dict[tuple[int, int], str] = {}
    for line in out.stdout.splitlines():
        k, i, *ts, value = line.split()
        cells[int(k), int(i)] = f"{median(map(int, ts)) / 1000:.1f}" + ("" if value == "true" else " no")
    return ["\t".join([group, s.name, s.ends] + [cells.get((k, i), "-") for i in range(len(RUNS))]) for k, s in enumerate(systems)]


def main() -> None:
    where = Path(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    left = [s for name in "ABCE" for s in read(where, name) if s.old == "open"]
    rng = random.Random(16)
    groups: list[tuple[str, list[System]]] = [
        ("gain", [s for s in left if marginal(s)]),
        ("at zero", rng.sample([s for s in left if any(s.zero.values()) and any(s.raised)], count)),
        ("neither", rng.sample([s for s in left if not any(s.above.values())], count))]
    print("\t".join(["group", "system", "raising"] + [r[0] for r in RUNS]))
    with ThreadPoolExecutor(3) as pool:
        for lines in pool.map(timed, *zip(*groups)):
            print("\n".join(lines))


main()
