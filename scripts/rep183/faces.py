#!/usr/bin/env python3
"""Step REP183: how many tails a list for seven fields has at least, if it has the 973 tails of step REP94's early arrangement.

    python3 scripts/rep183/faces.py show EARLY     the bound of the linear program, in whole numbers
    python3 scripts/rep183/faces.py lean EARLY     the same, and writes Cleap/Tests/REP183Weights.lean

EARLY has the 973 tails, one on each line, with the fields 0 to 6; the empty one is an empty line. In Lean:

    #eval IO.println ("\\n".intercalate ((Cleap.Tests.REP94.words [] Cleap.Tests.REP94.early).map fun w => String.join (w.map toString)))

A demand is a field m and a tail u without it. A tail serves it if it is u once m is taken out. The program has a variable for each
tail outside of the 973, and a row for each demand that these don't serve. Its dual weights are rounded down to whole numbers, and
everything after that is checked in whole numbers: no tail outside carries more than CAP. Nothing in Lean relies on the program.
It takes half a minute, with highspy.
"""
import sys
from itertools import permutations
from pathlib import Path

FIELDS = "0123456"
CAP = 0xFFFF


def words(w=""):
    """All tails in the order of their numbers in Lean."""
    yield w
    for x in FIELDS:
        if x not in w:
            yield from words(w + x)


def program(rows, columns):
    import highspy
    import numpy as np
    h = highspy.Highs()
    for option, value in {"output_flag": False, "solver": "ipm", "run_crossover": "off"}.items():
        h.setOptionValue(option, value)
    p = highspy.HighsLp()
    p.num_col_, p.num_row_ = columns, len(rows)
    p.col_cost_, p.col_lower_, p.col_upper_ = np.ones(columns), np.zeros(columns), np.full(columns, np.inf)
    p.row_lower_, p.row_upper_ = np.ones(len(rows)), np.full(len(rows), np.inf)
    p.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
    p.a_matrix_.start_ = np.cumsum([0] + [len(r) for r in rows])
    p.a_matrix_.index_ = np.array([j for r in rows for j in r])
    p.a_matrix_.value_ = np.ones(sum(map(len, rows)))
    h.passModel(p)
    h.run()
    assert h.getModelStatus() == highspy.HighsModelStatus.kOptimal
    return list(h.getSolution().row_dual)


def main(what, file):
    fixed = set(Path(file).read_text().rstrip("\n").split("\n"))
    tails = ["".join(t) for n in range(8) for t in permutations(FIELDS, n)]
    assert len(fixed) == 973 and "" in fixed and fixed <= set(tails)
    asks = {w: [(m, w.replace(m, "")) for m in FIELDS] for w in tails}
    served = {d for w in fixed for d in asks[w]}
    place, rows, free = {}, [], [w for w in tails if w not in fixed]
    for j, w in enumerate(free):
        for d in asks[w]:
            if d not in served:
                if d not in place:
                    place[d] = len(rows)
                    rows.append([])
                rows[place[d]].append(j)
    dual = program(rows, len(free))
    big = 1 << 40
    weight = [max(0, int(big * v)) for v in dual]
    top = max(sum(weight[place[d]] for d in asks[w] if d in place) for w in free)
    weight = [v * CAP // max(top, big) for v in weight]
    assert max(sum(weight[place[d]] for d in asks[w] if d in place) for w in free) <= CAP
    total = sum(weight)
    least = 973 + -(-total // CAP)
    print(f"{len(free)} tails, {len(rows)} demands, weights {total} / {CAP} = {total / CAP:.3f}, at least {least} tails")
    if what != "lean":
        return
    found = [weight[place[(w[0], w[1:])]] if w and (w[0], w[1:]) in place else 0 for w in words()]
    lines = ["0x1" + "".join(format(v, "04x") for v in found[i:i + 30]) for i in range(0, len(found), 30)]
    Path("Cleap/Tests/REP183Weights.lean").write_text(f"""import Cleap.Tests.REP94Four
import Cleap.Bridge.REP176Bids
import Cleap.Tests.REP163Data

/-!
# Cleap.Tests.REP183Weights: weights for the demands that step REP94's early arrangement leaves (step REP183)

doc/TASK-LEAN-AFTER-1508.md; results in doc/reports/REPORT-REP183.md. From `scripts/rep183/faces.py`; nothing relies on how the weights were
found. **`done`**: no tail carries more than {CAP}, and the 973 tails of the arrangement carry nothing.
-/

namespace Cleap.Tests.REP183

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse REP163
open Cleap.Tests.REP94 (words early)

set_option Elab.async false
set_option maxRecDepth 100000
attribute [-instance] Fin.instLinearOrderPackage

/-- The weights, in the order of the words `m :: u`. -/
def weights : List Nat := read 16 [
  {(","+chr(10)+"  ").join(lines)}]

theorem done : Nat.beq (walk cap 7 [] (start (trie weights) fields) [] (words [] early)) ({total} + 1) = true := by decide +kernel

end Cleap.Tests.REP183
""")


main(*sys.argv[1:])
