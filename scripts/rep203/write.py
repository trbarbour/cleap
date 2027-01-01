#!/usr/bin/env python3
"""Step REP203: which three absent lists need a certificate, and the certificates as modules Cleap/Tests/REP203Search*.lean.

    python3 scripts/rep203/write.py --lines > LINES       three lists in a line, one line for each class
    python3 scripts/rep203/write.py FILE ...              FILE: what scripts/rep203/search.rs prints for LINES

For each class the shortest certificate is taken. A theorem has at most MOST steps, or one certificate. A certificate with more than that
is cut in two. Nothing in Lean relies on this program.
"""
import sys
from itertools import permutations

# the shape of three lists: how many fields they have, each two share, all three share
SHAPES = {"A": (3, 3, 3, 3, 2, 2, 2), "B": (4, 3, 3, 2, 2, 3, 2), "C": (4, 3, 3, 3, 3, 2, 2), "D": (4, 4, 3, 4, 2, 2, 2),
          "E": (4, 4, 4, 3, 3, 3, 2)}
MOST = 24000              # steps for one theorem
START = 20000             # the masks of a theorem take as long as so many steps
MODULES = 9
Three = tuple[str, str, str]


def shape(t):
    p, q, r = map(set, t)
    return len(p), len(q), len(r), len(p & q), len(p & r), len(q & r), len(p & q & r)


def names(t) -> str:
    return "".join(dict.fromkeys("".join(t) + "012345"))


def named(t):
    """The same lists with the names that the first gives, then the second, then the third."""
    f = str.maketrans(names(t), "012345")
    return tuple(w.translate(f) for w in t)


def turns(t, sh):
    """All orders of the lists with the shape, read forwards and backwards."""
    return {named(o) for v in (t, tuple(w[::-1] for w in t)) for o in permutations(v) if shape(o) == sh}


def choices(sh):
    """All choices of the second and third list, if the first is 0, 1, and so on."""
    first = "012345"[:sh[0]]
    for q in permutations("012345", sh[1]):
        for r in permutations("012345", sh[2]):
            t = (first, "".join(q), "".join(r))
            if shape(t) == sh and named(t) == t:
                yield t


def classes(sh):
    seen, out = set(), []
    for t in choices(sh):
        if t not in seen:
            out.append(t)
            seen |= turns(t, sh)
    return out, len(seen)


# --- the search of Cleap/Bridge/REP203Full.lean, for the states where a certificate is cut ---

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


def states(t, c):
    """The open states after each step, the next one last."""
    def branch(f, s, r, es, rest):
        return rest + [(f | e & s, s | e & r, r | e) for e in es if not f & e][::-1]
    low, full = (1 << N) - 1, (1 << 2 * N) - 1
    once = twice = 0
    for w in t:
        e = mask(tuple(map(int, w)))
        once, twice = once | e, twice | once & e
    now = branch(once & ~low, full ^ once & low, full ^ twice & low, [M[0]], [])
    for d in c:
        now = branch(*now[-1], row(d), now[:-1])
        yield now


def cut(t, c, parts):
    """Places near the ends of the parts, with the states there."""
    out = list(states(t, c))
    assert not out[-1]
    n = len(c)
    return [min(((i + 1, out[i]) for i in range(int((k / parts - .05) * n), int((k / parts + .05) * n))), key=lambda x: len(x[1]))
            for k in range(1, parts)]


def renamed(t, c):
    """A certificate for the lists with the names that they give. The branches keep their order."""
    f = str.maketrans(names(t), "012345")
    g = {ord(a): int(chr(b) if isinstance(b, int) else b) for a, b in ((chr(k), v) for k, v in f.items())}
    return [CODE[tuple(g[ord(str(x))] for x in W[d])] for d in c]


def word(w): return "[" + ", ".join(w) + "]"


def main():
    if sys.argv[1:] == ["--lines"]:
        for sh in SHAPES.values():
            for t in classes(sh)[0]:
                print(*t)
        return
    given = {}
    for path in sys.argv[1:]:
        for line in open(path):
            lists, answer = line.split(":")
            assert "table" not in answer, lists
            t, c = tuple(lists.split()), [int(d) for d in answer.split()]
            o = next(o for o in permutations(t) for sh in SHAPES.values() if shape(o) == sh)
            if named(o) not in given or len(c) < len(given[named(o)]):
                given[named(o)] = renamed(o, c)
    jobs = []
    for name, sh in SHAPES.items():
        cs, count = classes(sh)
        total = 0
        for t in cs:
            best = min((u for u in turns(t, sh) if u in given), key=lambda u: (len(given[u]), u))
            jobs.append((name, best, given[best]))
            total += len(given[best])
        print(f"{name} {sh}: {count} choices, {len(cs)} classes, {total:,} steps")
    emit(jobs)


def nums(c):
    return [f"0x{sum(d << (11 * k) for k, d in enumerate(c[j:j + 20])):x}" for j in range(0, len(c), 20)]


def emit(jobs):
    bins = []
    for j in sorted(jobs, key=lambda j: -len(j[2])):
        b = next((b for b in bins if b[0][0] == j[0] and sum(len(x[2]) for x in b) + len(j[2]) <= MOST), None)
        if b is None:
            bins.append([j])
        else:
            b.append(j)

    def cost(b): return sum(len(x[2]) for x in b) + START
    modules = [[] for _ in range(MODULES)]
    for b in sorted(bins, key=lambda b: -cost(b)):
        min(modules, key=lambda m: sum(map(cost, m))).append(b)
    where = {name: [] for name in SHAPES}
    for i, m in enumerate(modules):
        out = f"""import Cleap.Tests.REP203{"Check" if i < 2 else f"Search{i - 2}"}

/-!
# Cleap.Tests.REP203Search{i}: certificates for three absent lists (step REP203)

doc/trace/REP203.md; results in doc/reports/REPORT-REP203.md. `scripts/rep203/search.rs` found them, `scripts/rep203/write.py` wrote this
module, and nothing relies on that. A theorem takes some certificates together, since the kernel works out the masks of the words once for each
theorem. The modules make two chains, so that Lake builds two of them at once.
-/

namespace Cleap.Tests.REP203

set_option Elab.async false
set_option maxRecDepth 100000

open Cleap.Trace.Obs.FieldsEnv
open REP192 (unpack)

"""
        for b in m:
            for name, t, c in b:
                if len(c) > MOST:
                    me = f"{name}{t[1]}_{t[2]}"
                    (at, st), = cut(t, c, 2)
                    for x, part in ("a", c[:at]), ("b", c[at:]):
                        out += data(f"c{me}{x}", part)
                    out += f"/-- The {len(st)} open states after the first part. -/\ndef s{me} : Open.Full.Stack :=\n  " + "\n  ".join(
                        f".cons 0x{f:x}\n    0x{s:x}\n    0x{r:x} <|" for f, s, r in reversed(st)) + "\n  .nil\n\n"
                    out += (f"theorem first{me} : begins [List.range {len(t[0])}, {word(t[1])}, {word(t[2])}] (unpack c{me}a) s{me} = true := by decide +kernel\n\n"
                            f"theorem second{me} : Open.Full.walk REP193.rows (unpack c{me}b) s{me} = true := by decide +kernel\n\n"
                            f"theorem right{i}_{m.index(b)} : ∀ k ∈ [({word(t[1])}, {word(t[2])})], Three.Refuted {len(t[0])} k.1 k.2 :=\n"
                            f"  List.forall_mem_singleton.mpr (cut_sound (by decide) (by decide) first{me} second{me})\n\n")
                    where[name].append((f"{i}_{m.index(b)}", f"[({word(t[1])}, {word(t[2])})]"))
                    break
            else:
                name = b[0][0]
                for _, t, c in b:
                    out += data(f"c{name}{t[1]}_{t[2]}", c)
                n = f"{i}_{m.index(b)}"
                out += f"/-- {sum(len(c) for _, _, c in b):,} steps. -/\ndef part{n} : List Case := [" + ", ".join(
                    f"({word(t[1])}, {word(t[2])}, c{name}{t[1]}_{t[2]})" for _, t, _ in b) + "]\n\n"
                out += f"theorem right{n} : ∀ k ∈ part{n}.map lists, Three.Refuted {len(b[0][1][0])} k.1 k.2 := right_sound (by decide) (by decide +kernel)\n\n"
                where[name].append((n, f"part{n}.map lists"))
        open(f"Cleap/Tests/REP203Search{i}.lean", "w").write(out + "end Cleap.Tests.REP203\n")
        print(f"module {i}: {sum(len(x[2]) for b in m for x in b):,} steps, {len(m)} theorems")
    out = "".join(f"import Cleap.Tests.REP203Search{i}\n" for i in range(MODULES)) + """
/-!
# Cleap.Tests.REP203Kinds: the refuted choices of three absent lists (step REP203)

doc/trace/REP203.md; results in doc/reports/REPORT-REP203.md. `scripts/rep203/write.py` wrote this module. It gathers the
certificates for each shape of the three lists: `kindsA` are the second and third lists for the first shape, and so on.
-/

namespace Cleap.Tests.REP203

open Cleap.Trace.Obs.FieldsEnv
open Absent (Word)

"""
    for name, parts in where.items():
        a = SHAPES[name][0]
        for k, (n, text) in enumerate(parts):
            rest = f" ++ kinds{name}{k + 1}" if k + 1 < len(parts) else ""
            parts[k] = (f"def kinds{name}{k or ''} : List (Word × Word) := {text}{rest}\n",
                        f"theorem refuted{name}{k or ''} : ∀ k ∈ kinds{name}{k or ''}, Three.Refuted {a} k.1 k.2 := " + (
                            f"fun k h =>\n  (List.mem_append.mp h).elim (right{n} k) (refuted{name}{k + 1} k)\n" if rest else f"right{n}\n"))
        sh = ", ".join(map(str, SHAPES[name]))
        out += f"/-! ## {name}: the shape {sh} -/\n\n" + "".join(x + "\n" + y + "\n" for x, y in reversed(parts))
    open("Cleap/Tests/REP203Kinds.lean", "w").write(out + "end Cleap.Tests.REP203\n")


def data(name, c):
    ns = nums(c)
    return f"/-- {len(c):,} steps. -/\ndef {name} : List Nat := [\n  " + ",\n  ".join(", ".join(ns[j:j + 2]) for j in range(0, len(ns), 2)) + "]\n\n"


if __name__ == "__main__":
    main()
