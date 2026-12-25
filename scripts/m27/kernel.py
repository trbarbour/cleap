#!/usr/bin/env python3
"""Step M27: what the four ways cost in Lean's kernel, at 500.

    kernel.py DIR

DIR has the output of `run.sh`. The sample has open systems of set E at fixed places in each group, by the combinations of the old order, and
the ones that the report names. Each computation runs in a process of its own, one at a time, with 60 seconds and 6 GB. Milliseconds in
the kernel, tab separated, on standard output: the four ways, and the check of the vector."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from summary import BOTH, FEWEST, NAMED, OLD, SCAN, WAYS, Line, Run, Way, read  # noqa: E402

HEAD = """import Measure
open Cleap.Bridge Cleap.Bridge.M14Find Cleap.Bridge.AbsCases
def guards (s : List (List Int × Int)) : List Row := s.map fun (cs, k) => ⟨cs, some k, .le⟩
open Lean Elab Command Meta in
elab "time " t:term : command => liftTermElabM do
  let e ← Term.elabTermEnsuringType t (mkConst ``Bool); Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let t0 ← IO.monoMsNow
  let r ← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} e)
  let t1 ← IO.monoMsNow
  IO.println s!"{t1 - t0} {r.isConstOf ``Bool.true}"
"""
TERMS = {OLD: "elimSharp", FEWEST: "M22Pivot.elimFewest", SCAN: "M24Early.finder", BOTH: "M27Both.finder"}


def run(text: str) -> str:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(HEAD + "time " + text + "\n")
    try:
        out = subprocess.run(["lake", "env", "lean", "-j1", "-M", "6000", f.name], cwd=HERE, text=True, capture_output=True, timeout=60)
    except subprocess.TimeoutExpired:
        return "over 60 s"
    finally:
        Path(f.name).unlink()
    m = re.search(r"^(\d+) (true|false)$", out.stdout, re.M)
    assert m, out.stdout + out.stderr
    assert m[2] == "true", text
    return m[1]


def says(way: Way, x: Line, r: Run) -> str:
    """Whether the elimination says what the compiled one said; to decide that, the kernel runs all of it."""
    term, w = f"{TERMS[way]} (upTo 500) {len(x.rows[0][0])} (guards {x.rows})", r.work
    if r.kind == "stop":
        _, limit, at, need = r.ending.split(":")
        return f"decide ({term} = .stopped .{limit} (some {at}) {need} ⟨{w[0]}, {w[1]}, {w[2]}⟩)"
    first = "[]" if r.vector is None else f"[{r.vector}]"
    return f"(match {term} with | .done vs w => decide (vs.take 1 = {first} ∧ w = ⟨{w[0]}, {w[1]}, {w[2]}⟩) | _ => false)"


def main() -> None:
    lines, _ = read(Path(sys.argv[1]))
    picked: list[Line] = []
    for old in ("sum", "miss", "stop"):
        for now in ("sum", "miss"):
            some = sorted((x for x in lines if x.open and x.runs[500, OLD].kind == old and x.runs[500, BOTH].kind == now), key=lambda x: x.runs[500, OLD].work[0])
            picked += [some[len(some) * q // 100] for q in (50, 90, 99)] if some else []
    picked += [x for x in lines if x.name in (*NAMED, "E:1422", "E:4048") and x not in picked]
    print("\t".join(["system", *(f"{way}, combinations" for way in ("old", "fewest", "looking", "both")), "ms old", "ms fewest", "ms looking", "ms both", "ms check"]))
    for x in picked:
        runs = [x.runs[500, way] for way in WAYS]
        print("\t".join([x.name, *(f"{r.kind} {r.work[0]}" for r in runs), *(run(says(way, x, r)) for way, r in zip(WAYS, runs)),
                         run(f"rowsOk {len(x.rows[0][0])} (guards {x.rows}) {runs[-1].vector}") if runs[-1].vector else "-"]), flush=True)


if __name__ == "__main__":
    main()
