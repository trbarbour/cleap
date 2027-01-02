#!/usr/bin/env python3
"""Step REP217: the certificates for class F as modules Cleap/Tests/REP217Search*.lean and Cleap/Tests/REP217Kinds.lean.

    python3 scripts/rep217/write.py --lines > LINES            the 288 choices `p r q`, one of each pair that reading backwards exchanges
    (ulimit -s unlimited; /tmp/search203 HALF < LINES > FILE)  scripts/rep203/search.rs, for some values of HALF, such as 20, 50, 110
    (ulimit -s unlimited; python3 scripts/rep217/write.py /tmp/search217 FILE ...)      search217: scripts/rep217/search.rs

For each choice the shortest certificate is taken. Four choices have a table, and so do these four read backwards. For them the program
looks for a face that refutes the table with few steps, or for two if each of them does so for some orders of the fourth list. Nothing in Lean relies on this program.
"""
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import permutations

MOST = 24000              # steps for one theorem
START = 20000             # the masks of a theorem take as long as so many steps
MODULES = 10
P = "012"
PLACED = [a for s in ("012", "120", "201", "210") for a in (s + "34", "34" + s)]
FOURTH = [w.translate(str.maketrans("34", u)) for w in PLACED for u in ("56", "65")]

W: list[str] = []


def grow(w: str) -> None:
    W.append(w)
    for x in "012345":
        if x not in w:
            grow(w + x)


grow("")
NUMBER = {w: i for i, w in enumerate(W)}


def back(t):
    """The choice read backwards, with the names that p gives, then r, then q."""
    t = tuple(w[::-1] for w in t)
    names = str.maketrans("".join(dict.fromkeys("".join(t))), "012345")
    return tuple(w.translate(names) for w in t)


def choices():
    return [(P, r, "".join(q)) for r in PLACED for x in P for q in permutations(x + "345")]


def classes():
    return [t for t in choices() if t <= back(t)]


def down(c: str, w: str) -> str:
    return "".join(str(int(x) - (x > c)) for x in w)


def search(program, gone, known, find, half):
    line = ";".join(" ".join(w or "-" for w in l) for l in (gone, known, find))
    out = subprocess.run([program, str(half)], input=line + "\n", capture_output=True, text=True, check=True).stdout
    return [p.split() for p in out.strip().split(";")]


def best(program, gone, known, find):
    """The shortest certificate, or none if there is a table."""
    found = (search(program, gone, known, find, half)[0] for half in (20, 50, 110))
    return min((c for c in found if c != ["table"]), key=len, default=None)


def ending(program, t):
    """Endings that cover all orders of s. Each has a field to leave out, the words that are needed, the certificate for them, and a
    certificate for each choice of the other lists."""
    p, r, q = t
    kind, table = search(program, t, [""], [], 50)
    assert kind == ["table"]
    table = [W[int(n)] for n in table]
    ways = {}                       # field: (words, {lists: used words}, {order of s: lists})
    for c in "01234":
        words = [w for w in table if c not in w]
        rest, lists = {}, {}
        for s in FOURTH:
            gone = tuple(down(c, l) for l in (p, r, q, s) if c not in l)
            if gone not in rest:
                rest[gone] = search(program, gone, [down(c, w) for w in words], [], 50)
            if rest[gone][0] != ["table"]:
                lists[s] = gone
            elif c in "012":
                break
        ways[c] = words, rest, lists

    def finish(c, orders):
        words, rest, lists = ways[c]
        gones = dict.fromkeys(lists[s] for s in orders)
        need = sorted({NUMBER[w] for w in words for g in gones if str(NUMBER[down(c, w)]) in rest[g][1]})
        needed = [W[n] for n in need]
        return t, c, need, best(program, t, [""], needed), {g: best(program, g, [down(c, w) for w in needed], []) for g in gones}

    def size(es): return sum(len(e[3]) + sum(map(len, e[4].values())) for e in es)
    found = [[finish(c, FOURTH)] for c in ways if len(ways[c][2]) == len(FOURTH)]
    if not found:                   # some orders need one face, and the others another
        found = [[finish(a, ways[a][2]), finish(b, [s for s in FOURTH if s not in ways[a][2]])] for a, b in ("34", "43")
                 if all(s in ways[a][2] or s in ways[b][2] for s in FOURTH)]
    return min(found, key=size)


def word(w): return "[" + ", ".join(w) + "]"


def nums(c):
    c = [int(d) for d in c]
    return [f"0x{sum(d << (11 * k) for k, d in enumerate(c[j:j + 20])):x}" for j in range(0, len(c), 20)]


def data(name, c):
    ns = nums(c)
    return f"/-- {len(c):,} steps. -/\ndef {name} : List Nat := [\n  " + ",\n  ".join(", ".join(ns[j:j + 2]) for j in range(0, len(ns), 2)) + "]\n\n"


def packed(items, size):
    """Groups of at most MOST steps."""
    bins = []
    for x in sorted(items, key=lambda x: -size(x)):
        b = next((b for b in bins if sum(map(size, b)) + size(x) <= MOST), None)
        if b is None:
            bins.append([x])
        else:
            b.append(x)
    return bins


def write_ending(i, e) -> str:
    (p, r, q), c, need, found, rest = e
    me = f"e{i}"
    out = data(f"{me}found", found)
    for j, x in enumerate(rest.values()):
        out += data(f"{me}c{j}", x)
    lists = [f"([{', '.join(map(word, g))}], {me}c{j})" for j, g in enumerate(rest)]
    rows = "\n".join("    " + ", ".join(map(str, need[k:k + 24])) + "," for k in range(0, len(need), 24)).rstrip(",")
    out += (f"/-- The lists `{p}`, `{r}` and `{q}`. The other face is the one without field {c}, and {len(need)} words are in both. -/\n"
            f"def {me} : Ending where\n  r := {word(r)}\n  q := {word(q)}\n  out := {c}\n  need := [\n{rows}]\n"
            f"  found := {me}found\n  rest := [" + ",\n    ".join(lists) + "]\n\n")
    parts = [[]]
    for j, x in enumerate(rest.values()):
        if parts[-1] and sum(len(x) for _, x in parts[-1]) + len(x) > MOST:
            parts.append([])
        parts[-1].append((j, x))
    out += (f"theorem {me}clean : {me}.clean = true := by decide +kernel\n"
            f"theorem {me}first : {me}.first = true := by decide +kernel\n")
    if len(parts) == 1:
        out += f"theorem {me}second : {me}.second {me}.rest = true := by decide +kernel\n\n"
    else:
        for k, part in enumerate(parts):
            out += f"theorem {me}second{k} : {me}.second [" + ", ".join(lists[j] for j, _ in part) + "] = true := by decide +kernel\n"
        out += (f"theorem {me}second : {me}.second {me}.rest = true := Ending.second_of (ps := [" + ", ".join(
            "[" + ", ".join(lists[j] for j, _ in part) + "]" for part in parts) + "])\n  (" + "".join(
            f"List.forall_mem_cons.mpr ⟨{me}second{k}, " for k in range(len(parts) - 1)) +
            f"List.forall_mem_singleton.mpr {me}second{len(parts) - 1}" + "⟩" * (len(parts) - 1) + ") rfl\n\n")
    return out


def main():
    cs = classes()
    if sys.argv[1:] == ["--lines"]:
        for t in cs:
            print(*t)
        return
    program, *files = sys.argv[1:]
    given, tables = {}, set()
    for path in files:
        for line in open(path):
            lists, answer = line.split(":")
            a, b, c = lists.split()
            t = (a, *sorted((b, c), key=lambda w: -len(w)))
            k = min(t, back(t))
            assert k in cs, t
            if "table" in answer:
                tables |= {t, back(t)}
            elif k not in given or len(answer.split()) < len(given[k][1]):
                given[k] = t, answer.split()
    assert set(given) | tables >= set(cs) and len(tables) == 8
    given = dict(given.values())
    with ThreadPoolExecutor(4) as pool:
        ends = [e for es in pool.map(lambda t: ending(program, t), sorted(tables)) for e in es]
    for t, c, need, found, rest in ends:
        print(*t, f"without {c}: {len(need)} words, {len(found):,} steps for them, {len(rest)} cases with {sum(map(len, rest.values())):,}")
    print(f"{len(given)} choices, {sum(map(len, given.values())):,} steps, at most {max(map(len, given.values())):,}")
    bins = packed(sorted(given.items()), lambda x: len(x[1]))

    def cost(b): return sum(len(x[1]) for x in b) + START
    modules = [[] for _ in range(MODULES)]
    for b in sorted(bins, key=lambda b: -cost(b)):
        min(modules, key=lambda m: sum(map(cost, m))).append(b)
    for i, m in enumerate(modules):
        out = f"""import Cleap.Tests.REP217{"Check" if i < 2 else f"Search{i - 2}"}

/-!
# Cleap.Tests.REP217Search{i}: certificates for the face with three absent lists (step REP217)

doc/trace/REP217.md; results in doc/reports/REPORT-REP217.md. `scripts/rep203/search.rs` found them, `scripts/rep217/write.py` wrote this
module, and nothing relies on that. The modules make two chains, so that Lake builds two of them at once.
-/

namespace Cleap.Tests.REP217

set_option Elab.async false
set_option maxRecDepth 100000

open REP203 (Case lists right_sound)

"""
        for k, b in enumerate(m):
            for (_, r, q), c in b:
                out += data(f"c{r}_{q}", c)
            out += f"/-- {sum(len(c) for _, c in b):,} steps. -/\ndef part{i}_{k} : List Case := [" + ", ".join(
                f"({word(r)}, {word(q)}, c{r}_{q})" for (_, r, q), _ in b) + "]\n\n"
            out += (f"theorem right{i}_{k} : ∀ k ∈ part{i}_{k}.map lists, Cleap.Trace.Obs.FieldsEnv.Three.Refuted 3 k.1 k.2 := "
                    "right_sound (by decide) (by decide +kernel)\n\n")
        open(f"Cleap/Tests/REP217Search{i}.lean", "w").write(out + "end Cleap.Tests.REP217\n")
        print(f"module {i}: {sum(len(x[1]) for b in m for x in b):,} steps, {len(m)} theorems")
    for n in range(2):
        out = f"""import Cleap.Tests.REP217Check

/-!
# Cleap.Tests.REP217End{n}: choices with which one face has a table (step REP217)

doc/trace/REP217.md; results in doc/reports/REPORT-REP217.md. `scripts/rep217/search.rs` found the certificates, `scripts/rep217/write.py` wrote
this module, and nothing relies on that. Each choice has an `Ending`.
-/

namespace Cleap.Tests.REP217

set_option Elab.async false
set_option maxRecDepth 100000

"""
        out += "".join(write_ending(i, e) for i, e in enumerate(ends) if i % 2 == n)
        open(f"Cleap/Tests/REP217End{n}.lean", "w").write(out + "end Cleap.Tests.REP217\n")
    parts = [f"{i}_{k}" for i, m in enumerate(modules) for k in range(len(m))]
    out = "".join(f"import Cleap.Tests.REP217Search{i}\n" for i in range(MODULES - 2, MODULES)) + """import Cleap.Tests.REP217End0
import Cleap.Tests.REP217End1

/-!
# Cleap.Tests.REP217Kinds: all certificates of step REP217 together

doc/trace/REP217.md; results in doc/reports/REPORT-REP217.md. `scripts/rep217/write.py` wrote this module.
-/

namespace Cleap.Tests.REP217

open Cleap.Trace.Obs.FieldsEnv
open Absent (Word)
open REP203 (lists)

/-- **The refuted choices**: the lists `r` and `q`. -/
def kinds : List (Word × Word) := [
  """ + ",\n  ".join(f"part{p}.map lists" for p in parts) + """].flatten

"""
    out += "theorem refuted : ∀ k ∈ kinds, Three.Refuted 3 k.1 k.2 := fun k h =>\n  have ⟨l, hl, hk⟩ := List.mem_flatten.mp h\n  have all : ∀ l ∈ ["
    out += ", ".join(f"part{p}.map lists" for p in parts) + "], ∀ k ∈ l, Three.Refuted 3 k.1 k.2 :=\n    "
    for p in parts[:-1]:
        out += f"List.forall_mem_cons.mpr ⟨right{p}, "
    out += f"List.forall_mem_singleton.mpr right{parts[-1]}" + "⟩" * (len(parts) - 1) + "\n  all l hl k hk\n\n"
    out += "/-- **The other choices**, with their endings. -/\ndef endings : List Ending := [" + ", ".join(f"e{i}" for i in range(len(ends))) + "]\n\n"
    out += "theorem ended : ∀ e ∈ endings, e.Right := "
    for i in range(len(ends) - 1):
        out += f"List.forall_mem_cons.mpr ⟨⟨e{i}clean, e{i}first, e{i}second⟩, "
    out += f"List.forall_mem_singleton.mpr ⟨e{i + 1}clean, e{i + 1}first, e{i + 1}second⟩" + "⟩" * (i + 1) + "\n\nend Cleap.Tests.REP217\n"
    open("Cleap/Tests/REP217Kinds.lean", "w").write(out)


if __name__ == "__main__":
    main()
