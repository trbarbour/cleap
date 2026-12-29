#!/usr/bin/env python3
"""Writes the certificates of step REP161 as Lean modules. Nothing trusts it: the kernel checks what it writes.

    rustc --edition 2021 -O -o /tmp/search161 scripts/rep161/search.rs
    mkdir /tmp/found161
    python3 scripts/rep161/modules.py codes | xargs -P 4 -I{} sh -c '/tmp/search161 01234 {} > /tmp/found161/{}'
    python3 scripts/rep161/modules.py write /tmp/found161

The signatures are read from `Cleap/Tests/REP161Data.lean`. Before it writes, the script goes through each certificate with the numbers
of the Lean program, and stops at a mistake. It cuts a long certificate into parts where few states are left.
"""
import re
import sys
from itertools import combinations, permutations

DATA = "Cleap/Tests/REP161Data.lean"
FIELDS = "012345"
GONE = ["01234"]
# The most steps of one theorem and of one module, and how far a cut may be from its place.
PART, MODULE, ROOM = 15000, 45000, 1000


def codes():
    text = open(DATA).read()
    return re.findall(r"0x1(\d{20})", text[text.index("def packed"):])


def grow(w):
    yield w
    for x in FIELDS:
        if x not in w:
            yield from grow(w + x)


WORDS = list(grow(""))
CODE = {w: i for i, w in enumerate(WORDS)}
SIZE = len(WORDS)


def asks(w):
    return sum(1 << CODE[m + w.replace(m, "")] for m in FIELDS)


MASK = {w: asks(w) | 1 << SIZE + CODE[w] for w in WORDS}


def row(d):
    m, u = WORDS[d][0], WORDS[d][1:]
    return [MASK[w] for w in [u] + [u[:i] + m + u[i:] for i in range(len(u) + 1)]]


def first(code):
    """The state with the words of a signature."""
    words = list(FIELDS)
    for t, d in zip(combinations(FIELDS, 3), code):
        words += [a + d + b for a, b in permutations([x for x in t if x != d])]
    s = sum(1 << SIZE + CODE[g] for g in GONE)
    f = (1 << 2 * SIZE) - 1
    for g in GONE:
        f &= ~asks(g)
    for w in words:
        assert s & MASK[w] == 0, (code, w)
        s, f = s | MASK[w] & f, f | MASK[w]
    return s, f


def walk(code, steps):
    """The states after each step."""
    stack = [first(code)]
    yield list(stack)
    for d in steps:
        s, f = stack.pop()
        assert d > 0 and not s >> d & 1, code
        stack += [(s | m & f, f | m) for m in reversed(row(d)) if s & m == 0]
        yield list(stack)


def cuts(code, steps):
    """The parts of a certificate, each with the states at its end, the next one first."""
    n = -(-len(steps) // PART)
    states = list(walk(code, steps))
    assert states[-1] == [], code
    at = [0]
    for i in range(1, n):
        middle = i * len(steps) // n
        at.append(min(range(middle - ROOM, middle + ROOM), key=lambda j: (len(states[j]), abs(j - middle))))
    at.append(len(steps))
    return [(steps[a:b], states[b][::-1]) for a, b in zip(at, at[1:])]


def packed(steps, indent):
    lines = ["0x1" + "".join("%03x" % d for d in steps[i:i + 36]) for i in range(0, len(steps), 36)]
    return "[\n" + ",\n".join(" " * indent + l for l in lines) + "]"


def stack(states):
    return "".join("\n  (.cons 0x%x\n    0x%x" % x for x in states) + " .nil" + ")" * len(states) if states else ".nil"


def digits(code):
    return "[" + ", ".join(code) + "]"


def long_one(k, code, parts):
    """A signature with several theorems."""
    out, name = [], "long%d" % k
    for i, (steps, states) in enumerate(parts, 1):
        if states:
            out.append("/-- What is left after part %d. -/\ndef %sGoal%d : Open.Stack :=%s" % (i, name, i, stack(states)))
        goal = "%sGoal%d" % (name, i) if states else ".nil"
        out.append("def %sSteps%d : List Nat := read 12 %s" % (name, i, packed(steps, 2)))
        what = "begins (read 4 [0x1%s]) %s %sSteps%d" % (code, goal, name, i) if i == 1 else \
            "goes %sGoal%d %s %sSteps%d" % (name, i - 1, goal, name, i)
        out.append("theorem %sDone%d : %s = true := by decide +kernel" % (name, i, what))
    proof = "void_nil"
    for i in range(len(parts), 1, -1):
        proof = "(void_goes %s %sDone%d)" % (proof, name, i)
    out.append("theorem %s : ∀ c ∈ [read 4 [0x1%s]], Excluded c := fun _ h =>\n  List.mem_singleton.mp h ▸ excluded_begins %s %sDone1"
               % (name, code, proof, name))
    return out


def write(folder):
    order = codes()
    assert len(order) == len(set(order)) == 106
    found = {}
    for code in order:
        lines = open(f"{folder}/{code}").read().split("\n")
        text = "".join(re.findall(r"0x1([0-9a-f]+)", "\n".join(lines[1:])))
        found[code] = [int(text[i:i + 3], 16) for i in range(0, len(text), 3)]
        assert lines[0] == "%s steps %d" % (code, len(found[code]))
    print(sum(map(len, found.values())), "steps, the longest", max(map(len, found.values())))
    units, bundle = [], []

    def close():
        if bundle:
            k = 1 + sum(1 for u in units if u[0].startswith("part"))
            entries = ",\n".join("  (0x1%s, %s)" % (c, packed(found[c], 4)) for c in bundle)
            units.append(("part%d" % k, sum(len(found[c]) for c in bundle), [
                "def certs%d : List (Nat × List Nat) := [\n%s]" % (k, entries),
                "theorem done%d : all certs%d = true := by decide +kernel" % (k, k),
                "theorem part%d : ∀ c ∈ names certs%d, Excluded c := excluded_all done%d" % (k, k, k)]))
            bundle.clear()

    for code in order:
        if len(found[code]) > PART:
            parts = cuts(code, found[code])
            print(code, len(found[code]), [(len(a), len(b)) for a, b in parts])
            k = 1 + sum(1 for u in units if u[0].startswith("long"))
            units.append(("long%d" % k, len(found[code]), long_one(k, code, parts)))
            continue
        assert list(walk(code, found[code]))[-1] == [], code
        if sum(len(found[c]) for c in bundle) + len(found[code]) > PART:
            close()
        bundle.append(code)
    close()
    modules = []
    for u in sorted(units, key=lambda u: -u[1]):
        room = [m for m in modules if sum(x[1] for x in m) + u[1] <= MODULE]
        if not room:
            modules.append([])
            room = modules[-1:]
        room[0].append(u)
    for i, m in enumerate(modules, 1):
        before = "Data" if i == 1 else "Cert%d" % (i - 1)
        body = "\n\n".join(t for u in m for t in u[2])
        open(f"Cleap/Tests/REP161Cert{i}.lean", "w").write(f"""import Cleap.Tests.REP161{before}

/-!
# Cleap.Tests.REP161Cert{i}: certificates {i} of {len(modules)} for the long signatures (step REP161)

doc/TASK-LEAN-AFTER-1379.md; results in doc/reports/REPORT-REP161.md. From `scripts/rep161/modules.py`; nothing relies on how they were
found. The modules import each other in a row, so that only one of them is built at a time.
-/

namespace Cleap.Tests.REP161

open Cleap.Trace.Obs.FieldsEnv Reuse

set_option Elab.async false
set_option maxRecDepth 100000

{body}

end Cleap.Tests.REP161
""")
        print(i, [(u[0], u[1]) for u in m])
    print(" ++ ".join("[read 4 [0x1%s]]" % u[2][-1].split("0x1")[1][:20] if u[0].startswith("long") else "names certs" + u[0][4:] for u in units))


if __name__ == "__main__":
    if sys.argv[1:] == ["codes"]:
        print("\n".join(codes()))
    else:
        assert sys.argv[1] == "write"
        write(sys.argv[2])
