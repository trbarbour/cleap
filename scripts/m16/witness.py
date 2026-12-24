#!/usr/bin/env python3
"""Step M16: the table `found` of Cleap/Bridge/M16Tests.lean from the output of `run.sh` (needs `z3-solver`). Usage: witness.py DIR SET...

For each system that one sum refutes above the raised bounds and that the limited proposers leave open at zero: its guards, those multipliers,
and at zero either multipliers that they missed or a solution in fractions, by which there are none. Lean checks each of them."""
import sys
from pathlib import Path

from summary import fraction, marginal, multipliers, read

where, names = Path(sys.argv[1]), sys.argv[2:]
rows = []
for s in (s for name in names for s in read(where, name)):
    if marginal(s):
        gs = ", ".join(f"⟨{i + 1}, {cs}, {k}⟩" for i, (cs, k) in enumerate(s.guards))
        missed = multipliers(s, [0] * s.n)
        if missed is not None:
            zero = f".missed {missed}"
        else:
            point = fraction(s, [0] * s.n)
            assert point is not None, s.name
            zero = f".none {point[0]} {point[1]}"
        rows.append(f'  ⟨"{s.name}", {s.n}, [{gs}],\n    {s.cert}, {zero}⟩')
print("def found : List Found := [\n" + ",\n".join(rows) + "]")
