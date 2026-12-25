#!/usr/bin/env python3
"""Step M22: what the two orders cost in Lean's kernel, at 500.

    kernel.py DIR

DIR has the output of `run.sh`. The sample has the systems at fixed places in each group, by the combinations of the new order, and those that the
report names. Each computation runs in a process of its own, one at a time, with 60 seconds and 6 GB. Milliseconds in the kernel, tab
separated, on standard output: the elimination in the old order, with the fewest rows next, the same steps without choosing, and the
check of the vector."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.argv, where = [sys.argv[0]], Path(sys.argv[1])
from summary import Line, read  # noqa: E402

HEAD = """import Measure
open Cleap.Bridge.M14Find Cleap.Bridge.M22Pivot Cleap.Bridge.AbsCases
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


def ends(order: str, s: str, n: int, run_: object) -> str:
    """Whether the elimination says what the compiled one said; to decide that, the kernel runs all of it."""
    w = run_.work
    if run_.kind == "stop":
        _, limit, at, need = run_.ending.split(":")
        reply = f".stopped .{limit} (some {at}) {need} ⟨{w[0]}, {w[1]}, {w[2]}⟩"
        return f"decide (elimBy {order} at500 {n} (guards {s}) = {reply})"
    first = "[]" if run_.vector is None else f"[{run_.vector}]"
    return f"decide ((elimBy {order} at500 {n} (guards {s})).vectors.take 1 = {first} ∧ (elimBy {order} at500 {n} (guards {s})).used.combos = {w[0]})"


def main() -> None:
    lines = [*read(where, "guards.*.out")[0], *read(where, "values.out")[0], *read(where, "alone.out")[0]]
    picked: list[Line] = []
    for kind in ("sum", "miss"):
        for old in ("sum", "miss", "stop"):
            some = sorted((x for x in lines if x.name[0] == "E" and x.open and x.run("fewest", 500).kind == kind and x.run("old", 500).kind == old),
                          key=lambda x: x.run("fewest", 500).work[0])
            picked += [some[len(some) * q // 100] for q in (50, 90, 99)] if some else []
    picked += [max((x for x in lines if x.group == g), key=lambda x: x.run("old", 500).work[0]) for g in ("A-C any", "A-C value")]
    picked += [x for x in lines if x.name in ("E:926", "E:1592", "E:9137", "E:3740", "E:4048", "E:197", "E:341")]
    print("\t".join(["system", "old", "combinations", "fewest", "combinations", "ms old", "ms fewest", "ms the same without choosing", "ms check"]))
    for x in picked:
        a, b, n, s = x.run("old", 500), x.run("fewest", 500), len(x.rows[0][0]), str(x.rows)
        order = [m[0] for m in b.marks]
        order += [j for j in range(n) if j not in order]
        v = b.vector or a.vector
        print("\t".join([x.name + ("" if x.request == "any" else "@" + x.request), a.kind, str(a.work[0]), b.kind, str(b.work[0]),
                         run(ends("given", s, n, a)), run(ends("fewest", s, n, b)), run(ends(f"(along {order})", s, n, b)),
                         run(f"rowsOk {n} (guards {s}) {v}") if v else "-"]), flush=True)


if __name__ == "__main__":
    main()
