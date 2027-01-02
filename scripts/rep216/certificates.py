#!/usr/bin/env python3
"""Step REP216: certificates that no table for six fields lacks two lists of four fields and one of three as in class E.

    python3 scripts/rep216/certificates.py --lines > LINES                                       444 choices, one for each class
    rustc --edition 2021 -O -C target-cpu=native -o /tmp/search203 scripts/rep203/search.rs      step REP203's search
    for h in 15 25 35 50 80 130; do /tmp/search203 $h < LINES > /tmp/out$h; done                 a minute each
    python3 scripts/rep216/certificates.py /tmp/out*                                             writes Cleap/Tests/REP216Search*.lean

For each class the shortest certificate is taken. The names and turns of three lists are step REP203's. Nothing in Lean relies on this.
"""
import sys
from pathlib import Path
from textwrap import fill

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts/rep203"))
from write import classes, data, renamed, turns, word  # noqa: E402  (step REP203's)

SHAPE = (4, 4, 3, 3, 2, 2, 1)
MOST = 12000              # steps for one theorem, 600 to 1,200 a second
START = 170               # a certificate takes as long as so many steps more
MODULES = 6


def cost(b):
    return sum(START + len(c) for _, c in b)


def packed(jobs):
    """The certificates in few groups that cost at most MOST each."""
    bins = []
    for j in sorted(jobs, key=lambda j: (-len(j[1]), j[0])):
        b = next((b for b in bins if cost([*b, j]) <= MOST), None)
        if b is None:
            bins.append([j])
        else:
            b.append(j)
    return bins


def main():
    if sys.argv[1:] == ["--lines"]:
        for t in classes(SHAPE)[0]:
            print(*t)
        return
    given = {}
    for path in sys.argv[1:]:
        for line in open(path):
            lists, answer = line.split(":")
            assert "table" not in answer, lists
            t, c = tuple(lists.split()), [int(d) for d in answer.split()]
            if t not in given or len(c) < len(given[t]):
                given[t] = c
    cs, count = classes(SHAPE)
    jobs = []
    for t in cs:
        best = min((u for u in turns(t, SHAPE) if u in given), key=lambda u: (len(given[u]), u))
        jobs.append((best, renamed(best, given[best])))
    print(f"{count} choices, {len(cs)} classes, {sum(len(c) for _, c in jobs):,} steps")
    bins = packed(jobs)
    for i in range(MODULES):
        out = f"""import Cleap.Tests.REP203Check

/-!
# Cleap.Tests.REP216Search{i}: certificates for two lists of four fields and one of three (step REP216)

doc/trace/REP216.md; results in doc/reports/REPORT-REP216.md. Step REP203's `search.rs` found them, `scripts/rep216/certificates.py` wrote
this module, and nothing relies on that. A theorem takes some certificates together, since the kernel works out the masks of the words once
for each theorem.{" This module waits for another one, so that Lake builds two of them at once." if i > 1 else ""}
-/

namespace Cleap.Tests.REP216

set_option Elab.async false
set_option maxRecDepth 100000

open Cleap.Trace.Obs.FieldsEnv
open Absent (Word)
open REP203 (Case lists right_sound)

"""
        if i > 1:
            out = out.replace("REP203Check", f"REP216Search{i - 2}", 1)
        for k in range(i, len(bins), MODULES):
            for (_, q, r), c in bins[k]:
                out += data(f"c{q}_{r}", c)
            cases = ", ".join(f"({word(q)}, {word(r)}, c{q}_{r})" for (_, q, r), _ in bins[k])
            out += f"/-- {sum(len(c) for _, c in bins[k]):,} steps. -/\ndef part{k} : List Case := [{cases}]\n\n"
            out += f"theorem right{k} : ∀ k ∈ part{k}.map lists, Three.Refuted 4 k.1 k.2 := right_sound (by decide) (by decide +kernel)\n\n"
        ks = range(i, len(bins), MODULES)
        out += "/-- The second and the third list of each certificate here. The first list is `0123`. -/\n"
        out += f"def kinds{i} : List (Word × Word) := [{', '.join(f'part{k}' for k in ks)}].flatMap (·.map lists)\n\n"
        proof = "List.forall_mem_nil _"
        for k in reversed(ks):
            proof = f"List.forall_mem_cons.mpr ⟨right{k}, {proof}⟩"
        out += f"theorem refuted{i} : ∀ k ∈ kinds{i}, Three.Refuted 4 k.1 k.2 := fun k h =>\n  have ⟨p, m, h⟩ := List.mem_flatMap.mp h\n"
        out += fill(f"(show ∀ p ∈ [{', '.join(f'part{k}' for k in ks)}], ∀ k ∈ p.map lists, Three.Refuted 4 k.1 k.2 from {proof}) p m k h", 146,
                    initial_indent="  ", subsequent_indent="    ") + "\n\n"
        (ROOT / f"Cleap/Tests/REP216Search{i}.lean").write_text(out + "end Cleap.Tests.REP216\n")
    print(len(bins), "theorems")


if __name__ == "__main__":
    main()
