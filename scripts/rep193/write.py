#!/usr/bin/env python3
"""Step REP193: puts certificates into Cleap/Tests/REP193Search0.lean to REP193Search5.lean.

    python3 scripts/rep193/write.py FILE ...

The files are from search.rs. For each pair the shortest certificate is taken, and those that take the kernel longest get a theorem of
their own. A certificate with more than MOST steps is cut into three parts, where few states are open. A line of the modules has 40 demands with 11 bits each. If the grouping changes, `parts` in Cleap/Tests/REP193Four.lean has to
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


# --- the search of Cleap/Bridge/REP192Full.lean, for the states where a certificate is cut ---

W = []


def grow(w):
    W.append(w)
    for x in range(6):
        if x not in w:
            grow((*w, x))


grow(())
CODE, N = {w: i for i, w in enumerate(W)}, len(W)


def mask(v):
    return sum(1 << b for b in {N + CODE[v], *(CODE[(m, *(x for x in v if x != m))] for m in range(6))})


M = [mask(v) for v in W]


def row(c):
    m, u = W[c][0], W[c][1:]
    return [M[CODE[u]]] + [M[CODE[(*u[:i], m, *u[i:])]] for i in range(len(u) + 1)]


def states(q, c):
    """The open states after each step, the next one last."""
    def branch(f, s, r, es, rest):
        return rest + [(f | e & s, s | e & r, r | e) for e in es if not f & e][::-1]
    a, b, low, full = mask((0, 1, 2, 3)), mask(tuple(map(int, q))), (1 << N) - 1, (1 << 2 * N) - 1
    now = branch((a | b) & ~low, full ^ (a | b) & low, full ^ a & b & low, [M[0]], [])
    for d in c:
        now = branch(*now[-1], row(d), now[:-1])
        yield now


def cut(q, c):
    """Two places near a third and two thirds, with the states there."""
    out = list(states(q, c))
    assert not out[-1]
    return [min(((i + 1, out[i]) for i in range(int(lo * len(c)), int(hi * len(c)))), key=lambda x: len(x[1])) for lo, hi in ((.28, .38), (.62, .72))]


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
    def certificate(name, c):
        ns = [f"0x{sum(d << (11 * k) for k, d in enumerate(c[j:j + 20])):x}" for j in range(0, len(c), 20)]
        return f"/-- {len(c):,} steps. -/\ndef {name} : List Nat := [\n  " + ",\n  ".join(", ".join(ns[j:j + 2]) for j in range(0, len(ns), 2)) + "]\n\n"

    if any(steps(b) > MOST for b in m):
        out += "open Cleap.Trace.Obs.FieldsEnv\nopen REP192 (unpack)\n\n"
    for q in (q for b in m if steps(b) > MOST for q in b):
        (i1, s1), (i2, s2) = cut(q, best[q])
        for x, part in zip("abc", (best[q][:i1], best[q][i1:i2], best[q][i2:])):
            out += certificate(f"c{q}{x}", part)
        for x, at in (1, s1), (2, s2):
            out += f"/-- The {len(at)} open states after part {x}. -/\ndef s{q}_{x} : Open.Full.Stack :=\n  " + "\n  ".join(
                f".cons 0x{f:x}\n    0x{s:x}\n    0x{r:x} <|" for f, s, r in reversed(at)) + "\n  .nil\n\n"
        out += (f"theorem first{q} : leads rows s{q}_1 (unpack c{q}a) (start {word(q)}) = true := by decide +kernel\n"
                f"theorem second{q} : leads rows s{q}_2 (unpack c{q}b) s{q}_1 = true := by decide +kernel\n"
                f"theorem third{q} : Open.Full.walk rows (unpack c{q}c) s{q}_2 = true := by decide +kernel\n\n"
                f"theorem refuted{q} : Two.Refuted 4 {word(q)} := cut_sound (by decide) (by decide) first{q} second{q} third{q}\n\n")
    m = [b for b in m if steps(b) <= MOST]
    for q in (q for b in m for q in b):
        out += certificate(f"c{q}", best[q])
    for k, b in enumerate(m):
        out += f"/-- {steps(b):,} steps. -/\ndef part{i}_{k} : List Case := [" + ", ".join(f"({word(q)}, c{q})" for q in b) + "]\n\n"
        out += f"theorem right{i}_{k} : right part{i}_{k} = true := by decide +kernel\n\n"
    open(f"Cleap/Tests/REP193Search{i}.lean", "w").write(out + "end Cleap.Tests.REP193\n")
print(f"{len(qs)} certificates, {steps(qs):,} steps")
