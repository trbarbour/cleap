#!/usr/bin/env python3
"""Step M17: what the stages cost in Lean's kernel, by how many combinations the elimination makes.

    kernel.py DIR

DIR has the output of `run.sh`; the requests are those of the table with `freeN` last. For each kind of ending the sample has the request with the
median and with the most combinations. Each computation runs in a process of its own, one at a time, with 30 seconds and 6 GB. Milliseconds in the
kernel, and whether there was a certificate (for the check: whether it is accepted), tab separated, on standard output."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from summary import lines

HERE = Path(__file__).resolve().parent
HEAD = """import Measure
open Cleap.Bridge.M17Both Cleap.Bridge.M14Find Cleap.Bridge.AbsCases Cleap.Bridge.ValRule Cleap.Bridge.M15Sum
open Lean Elab Command Meta in
elab "time " t:term : command => liftTermElabM do
  let e ← Term.elabTermEnsuringType t (mkConst ``Bool); Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let t0 ← IO.monoMsNow
  let r ← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} e)
  let t1 ← IO.monoMsNow
  IO.println s!"{t1 - t0} {r.isConstOf ``Bool.true}"
"""
Q = ".nil (query {n} {s})"
RUNS = {
    "table": ("(libXVChecker.check valueLast " + Q + " (.ofNat {v})).isSome", "(libXVChecker.absent anyLast " + Q + ").isSome"),
    "pairs for freeN": ("(findAtXS true pairProposer [] .freeN " + Q + ").isSome",) * 2,
    "stage 2": ("(guardReply (Cleap.Bridge.M14Find.elimSharp advised.guards) " + Q + ").vector.isSome",) * 2,
    "stage 3": ("(valueReply (Cleap.Bridge.M14Find.elimSharp advised.value) " + Q + " (.ofNat {v})).vector.isSome", None),
    "check": ("valueSumOk " + Q + " (.ofNat {v}) {ls}", None),
    "check of a guard sum": ("checkX (.freeN {n} {ls}) " + Q,) * 2,
}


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
    groups: dict[tuple[str, str, str], list[tuple[int, list[str]]]] = {}
    for f in [*lines(Path(sys.argv[1]), "value.*.out"), *lines(Path(sys.argv[1]), "any.*.out")]:
        if f[0] == "#" or f[1] == "pair only" or f[2] != "last":
            continue
        value = f[1] != "any"
        stage = f[8:11] if value and f[4] != "no result" else f[5:8]
        if stage[2] != "-":
            key = ("E" if f[0][0] == "E" else "A-C", "value" if value else "any", stage[0].split(":")[0] + (" of guards" if f[4] == "no result" else ""))
            groups.setdefault(key, []).append((int(stage[2].split("/")[0]), f))
    print("\t".join(["request", "value", "ending", "combinations", *RUNS]))
    for (_, what, ending), found in sorted(groups.items()):
        found.sort(key=lambda x: (x[0], x[1][0]))
        for combos, f in (found[len(found) // 2], found[-1]):
            row = [f[0], f[1], ending, str(combos)]
            ls = f[6] if f[4] == "no result" else f[9] if f[4] == "excluded" else None
            for title, (one, every) in RUNS.items():
                text = one if what == "value" else every
                wanted = title != "check" and title != "check of a guard sum" or ls is not None and (title == "check") == (f[4] == "excluded")
                if title == "stage 3" and f[4] == "no result":
                    wanted = False
                row.append(run(text.format(n=f[-2], s=f[-1], v=f[1], ls=ls)) if text and wanted else "-")
            print("\t".join(row), flush=True)


if __name__ == "__main__":
    main()
