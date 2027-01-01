#!/usr/bin/env python3
"""Step REP193: puts certificates into Cleap/Tests/REP193Search0.lean to REP193Search5.lean.

    python3 scripts/rep193/write.py FILE ...

The files are from search.rs. For each pair the shortest certificate is taken, and those that take the kernel longest get a theorem of
their own. A line of the modules has 40 demands with 11 bits each. If the grouping changes, `parts` in Cleap/Tests/REP193Four.lean has to
follow."""
import sys

best = {}
for path in sys.argv[1:]:
    for line in open(path):
        pair, answer = line.split(":")
        if "table" not in answer:
            q, c = pair.split()[1], [int(d) for d in answer.split()]
            if q not in best or len(c) < len(best[q]):
                best[q] = c
qs = [l.split()[1] for l in open("scripts/rep193/pairs.txt") if l.split()[1] in best]
MOST, MODULES = 30000, 6  # steps for one theorem, and modules
START = 20000             # the masks of a theorem take as long as so many steps


def steps(b): return sum(len(best[q]) for q in b)
def word(q): return "[" + ", ".join(q) + "]"


bins = []
for q in sorted(qs, key=lambda q: -len(best[q])):
    b = next((b for b in bins if steps(b) + len(best[q]) <= MOST), None)
    if b is None:
        bins.append([q])
    else:
        b.append(q)
modules = [[] for _ in range(MODULES)]
for b in sorted(bins, key=lambda b: -steps(b)):
    min(modules, key=lambda m: sum(steps(x) + START for x in m)).append(b)

for i, m in enumerate(modules):
    out = f"""import Cleap.Tests.REP193Check

/-!
# Cleap.Tests.REP193Search{i}: two absent lists of four fields, certificates (step REP193)

doc/trace/REP193.md; results in doc/reports/REPORT-REP193.md. One of the lists is `0, 1, 2, 3`, and `c0412` is the certificate for the other
one `0, 4, 1, 2`, and so on. `scripts/rep193/search.rs` found them, and nothing relies on that. A theorem takes some of them together, since
the kernel works out the masks of the words once for each theorem.
-/

namespace Cleap.Tests.REP193

set_option Elab.async false
set_option maxRecDepth 100000

"""
    for q in (q for b in m for q in b):
        c = best[q]
        ns = [f"0x{sum(d << (11 * k) for k, d in enumerate(c[j:j + 20])):x}" for j in range(0, len(c), 20)]
        out += f"/-- {len(c):,} steps. -/\ndef c{q} : List Nat := [\n  " + ",\n  ".join(", ".join(ns[j:j + 2]) for j in range(0, len(ns), 2)) + "]\n\n"
    for k, b in enumerate(m):
        out += f"/-- {steps(b):,} steps. -/\ndef part{i}_{k} : List Case := [" + ", ".join(f"({word(q)}, c{q})" for q in b) + "]\n\n"
        out += f"theorem right{i}_{k} : right part{i}_{k} = true := by decide +kernel\n\n"
    open(f"Cleap/Tests/REP193Search{i}.lean", "w").write(out + "end Cleap.Tests.REP193\n")
print(f"{len(qs)} certificates, {steps(qs):,} steps")
