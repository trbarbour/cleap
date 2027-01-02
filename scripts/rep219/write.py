"""Lean modules from the lessons and tables of search.rs, and certificates for the fifth face (step REP219). Nothing trusts this program.

    python3 scripts/rep219/write.py lessons.txt          (2 minutes, one core)

It writes Cleap/Tests/REP219Lessons.lean, REP219Tables.lean and REP219Fifth.lean, and prints the counts of the plan.
"""
import pathlib
import random
import sys
from itertools import permutations

sys.setrecursionlimit(10000)
random.seed(1)
DIGITS = 47  # of 11 bits, in one number
CHARS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
COST = 20000  # of one theorem, about 8 seconds
TABLES = 2047 * 2048
HERE = pathlib.Path(__file__).resolve().parents[2] / "Cleap/Tests"
NAMES = [(3, 4, 5), (3, 5, 4), (4, 3, 5), (4, 5, 3), (5, 3, 4), (5, 4, 3)]
W = sorted(p for k in range(7) for p in permutations(range(6), k))
IX = {w: i for i, w in enumerate(W)}


def without(m, w):
    return tuple(x for x in w if x != m)


def text(digits):
    """The digits as text, in lines."""
    out = []
    for i in range(0, len(digits), DIGITS):
        n = 1
        for d in reversed(digits[i:i + DIGITS]):
            assert 0 <= d < 2048
            n = n << 11 | d
        out += [CHARS[n >> 6 * k & 63] for k in range(87)]
    s = "".join(out)
    return "\\\n  ".join(s[i:i + 130] for i in range(0, len(s), 130))


def turn(t, w):
    """Step REP194's names number t."""
    f = ((0, 1, 2) if t < 6 else (2, 1, 0)) + NAMES[t % 6]
    v = tuple(f[x] for x in w)
    return v if t < 6 else v[::-1]


def number(t):
    return sum(1 << IX[w] for w in t)


def head(name, imports, title, doc):
    return "\n".join(f"import Cleap.{m}" for m in imports) + f"""

/-!
# Cleap.Tests.{name}: {title} (step REP219)

{doc}
-/

namespace Cleap.Tests.REP219

"""


END = "end Cleap.Tests.REP219\n"


def load(path):
    """Tables and lessons, the lessons of the four lists last. A table gets its place among those of its list."""
    tables, lessons = [], []
    for line in open(path):
        ps = line.split("|")
        if ps[0] == "table":
            tables.append([int(x) for x in ps[1].split()])
        else:
            lessons.append(tuple([int(x) for x in p.split()] for p in ps))
    roots = [i for i, x in enumerate(lessons) if not x[0]]
    place, sides = {}, []
    rest = [i for i in range(len(lessons)) if i not in roots]
    for n, i in enumerate(rest + roots):
        place[i] = n

    def code(c, own):
        if not c & 1:
            return c
        n = c >> 1
        if n >= TABLES:
            k = n - TABLES
            if k not in own:
                own.append(k)
            n = TABLES + own.index(k)
        else:
            assert n // 12 not in roots
            n = 12 * place[n // 12] + n % 12
        return 2 * n + 1

    out = []
    for i in rest + roots:
        own = []
        ws, qs, cs = lessons[i]
        out.append((ws, qs, [code(c, own) for c in cs]))
        assert bool(own) == (i in roots)
        if own:
            sides.append((W[qs[0]], [[W[n] for n in tables[k]] for k in own]))
    assert sum(len(ts) for _, ts in sides) == len(tables)
    return out, len(rest), sides


def steps(cs):
    out = []
    for c in cs:
        n = c >> 1
        out += [0, n >> 11, n & 2047] if c & 1 else [n]
    return out


def write_lessons(ls, count):
    out = head("REP219Lessons", ["Bridge.REP219Listed", "Tests.REP194Start"], "the lessons and their certificates",
               "doc/trace/REP219.md. `scripts/rep219/search.rs` found them, and nothing relies on that. Each lesson has some words and some lists: no table\n"
               "without `0, 1, 2` and one of these lists has all of the words. The last four have no words, and their certificates end in tables.")
    out += "open REP194 (lessonAt allMatch nth numbers unpack)\n\nset_option Elab.async false\nset_option maxRecDepth 1000000\n\n"
    out += f"/-- {len(ls):,} lessons. -/\nnoncomputable def lessons : List (List (List (Nat × Nat))) := lessons% \"\\\n  "
    out += text([d for ws, qs, _ in ls for d in [*ws, 0, *qs, 0]]) + "\"\n\n"
    out += "/-- The number of each, and its lists as one number. -/\nnoncomputable def data (i : Nat) : Nat := (lessonAt lessons i).1\n"
    out += "noncomputable def sets (i : Nat) : Nat := (lessonAt lessons i).2\n\n"
    n = (len(ls) + 1023) // 1024
    for g in range(n):
        out += f"theorem sets{g} : allMatch (nth [] lessons {g}) = true := by decide +kernel\n"
    out += "\n/-- **The second number has the lists of the first.** -/\n"
    out += "theorem sets_ : ∀ i, sets i = Cleap.Trace.Obs.FieldsEnv.Open.Shared.together ((REP194.course data sets).lists i) :=\n"
    out += "  REP194.sets_right (List.forall_mem_cons.mpr <| " + "".join(f"⟨sets{g}, " + ("List.forall_mem_cons.mpr <| " if g + 1 < n else "nofun") for g in range(n)) + "⟩" * n + ")\n\n"
    groups, n = [[0, 0]], 0
    for i, (ws, qs, cs) in enumerate(ls[:count]):
        c = len(cs) + 10 + len(qs)
        if n and n + c > COST:
            groups.append([i, 0])
            n = 0
        groups[-1][1] += 1
        n += c
    for g, (a, k) in enumerate(groups):
        out += f"/-- {sum(len(cs) for _, _, cs in ls[a:a + k]):,} steps. -/\nnoncomputable def c{g} : List Nat := packed% \"\\\n  {text([d for _, _, cs in ls[a:a + k] for d in steps(cs)])}\"\n\n"
        out += f"theorem done{g} : (REP194.course data sets).teach {a} {k} (numbers (unpack c{g})) = true := by decide +kernel\n\n"
    out += f"/-- **All lessons before the last four hold.** -/\ntheorem all_told : ∀ i < {count}, (REP194.course data sets).Told i :=\n  "
    out += " <| ".join(f"REP194.more sets_ done{g}" for g in reversed(range(len(groups)))) + " <| nofun\n\n"
    for g, (_, _, cs) in enumerate(ls[count:]):
        out += f"/-- {len(cs):,} steps, for one of the four lists. -/\nnoncomputable def e{g} : List Nat := packed% \"\\\n  {text(steps(cs))}\"\n\n"
    (HERE / "REP219Lessons.lean").write_text(out + END)
    print(len(ls), "lessons,", sum(len(x[2]) for x in ls), "steps,", len(groups), "theorems, for the four lists", [len(x[2]) for x in ls[count:]])


# ---- the 40 tables and how they agree ----
# A face without field 6, 5, 4 or 3 gets the fields 0 to 5 by these names. For 6 and 5 the list is 0,1,2,3,4 in some order, and for 4 and 3 it is so too.
NAME = {6: {3: 3, 4: 4, 5: 5}, 5: {3: 3, 4: 4, 6: 5}, 4: {5: 3, 6: 4, 3: 5}, 3: {5: 3, 6: 4, 4: 5}}
# for two faces: the field that the first one drops, and the names that bring the second one to those of the first
MEET = {(6, 4): (4, 5), (6, 3): (3, 4), (5, 4): (4, 3), (5, 3): (3, 1)}


def write_tables(sides):
    forty = []
    for s, (q, ts) in enumerate(sides):
        for k, t in enumerate(ts):
            for n in (0, 2, 6, 8):
                forty.append((s, k, n, turn(n, q), frozenset(turn(n, w) for w in t)))
    cut = lambda t, x: frozenset(w for w in t if x not in w)
    img = lambda n, t: frozenset(turn(n, w) for w in t)
    pairs = [(a, b) for a in range(40) for b in range(40) if forty[a][3] == forty[b][3] and cut(forty[a][4], 5) == cut(forty[b][4], 5)]
    T = [f[4] for f in forty]
    memo = {}

    def meet(o, p, a, b):
        x, n = MEET[o, p]
        if (o, p, a, b) not in memo:
            memo[o, p, a, b] = cut(T[a], x) == cut(img(n, T[b]), x)
        return memo[o, p, a, b]
    quads = [(a, b, c, d) for a, b in pairs for c, d in pairs if meet(6, 4, a, c) and meet(6, 3, a, d) and meet(5, 4, b, c) and meet(5, 3, b, d)]
    print(len(forty), "tables,", len(pairs), "pairs,", len(quads), "quadruples")
    out = head("REP219Tables", ["Tests.REP194Start"], "the tables of a face, as numbers",
               "doc/trace/REP219.md. From `scripts/rep219/write.py`, which nothing relies on: `REP219Sides` checks each number.")
    out += "open Cleap.Trace.Obs.FieldsEnv.Absent (Word)\n\n"
    out += "/-- The four lists that count, and the tables for six fields without `0, 1, 2` and this list. Bit `i` is the word with number `i`. -/\ndef sides : List (Word × List Nat) := [\n  "
    out += ",\n  ".join(f"({list(q)}, [\n    " + ",\n    ".join(hex(number(t)) for t in ts) + "])" for q, ts in sides) + "]\n\n"
    out += "/-- A table under names that keep field 5: the place of its list in `sides`, its own place there, the names, its list and its number. The last\nfour numbers are the same table under the names 5, 4, 3 and 1, for the comparison with other faces. -/\n"
    out += "structure Face where\n  side : Nat\n  place : Nat\n  names : Nat\n  list : Word\n  table : Nat\n  n₅ : Nat\n  n₄ : Nat\n  n₃ : Nat\n  n₁ : Nat\n\n"
    out += "def forty : List Face := [\n  "
    out += ",\n  ".join(f"⟨{s}, {k}, {n}, {list(q)},\n    " + ",\n    ".join(hex(number(x)) for x in (t, img(5, t), img(4, t), img(3, t), img(1, t))) + "⟩"
                        for s, k, n, q, t in forty) + "]\n\n"
    row = lambda l, n: ",\n  ".join(", ".join(l[i:i + n]) for i in range(0, len(l), n))
    out += "/-- Two faces of one side, by their places in `forty`. -/\ndef pairs : List (Nat × Nat) := [\n  " + row([f"({a}, {b})" for a, b in pairs], 14) + "]\n\n"
    out += "/-- Four faces, without the fields 6, 5, 4 and 3. -/\ndef quads : List (Nat × Nat × Nat × Nat) := [\n  " + row([str(q) for q in quads], 8) + "]\n\n"
    out += "/-- The words without field 3, 4 or 5. -/\ndef lacking : Nat → Nat\n" + "".join(
        f"  | {x} => {hex(number(w for w in W if x not in w))}\n" for x in (3, 4, 5)) + "  | _ => 0\n\n"
    (HERE / "REP219Tables.lean").write_text(out + END)
    return T, quads


# ---- the fifth face: a search for a table that lacks nothing ----
ROWS = [[]] + [[IX[w[1:]]] + [IX[w[1:i + 1] + (w[0],) + w[i + 1:]] for i in range(len(w))] for w in W[1:]]
MASK = [1 << (1957 + i) | sum(1 << IX[(m,) + without(m, w)] for m in range(6)) for i, w in enumerate(W)]


def search(f):
    """The demands in order, each followed by what its words lead to. It has to end."""
    out = []
    while True:
        best = (9, 0)
        for d in range(1, 1957):
            if not f >> d & 1:
                n = sum(not f & MASK[v] for v in ROWS[d])
                if n < best[0]:
                    best = (n, d)
                    if n == 0:
                        break
        n, d = best
        assert n < 9, "a table"
        if n < 2:
            out.append(d)
            if n == 0:
                return out
            f |= next(MASK[v] for v in ROWS[d] if not f & MASK[v])
            continue
        some = [(d, vs) for d in range(1, 1957) if not f >> d & 1 for vs in [[v for v in ROWS[d] if not f & MASK[v]]] if len(vs) == n]

        def gain(g):
            c, more = 0, True
            while more and c < 60:
                more = False
                for e in range(1, 1957):
                    if not g >> e & 1:
                        vs = [v for v in ROWS[e] if not g & MASK[v]]
                        if not vs:
                            return 1000 - c
                        if len(vs) == 1:
                            g |= MASK[vs[0]]
                            c += 1
                            more = True
            return c
        d, vs = max(random.sample(some, min(len(some), 10)), key=lambda c: sum(gain(f | MASK[v]) for v in c[1]))
        out.append(d)
        for v in vs:
            out += search(f | MASK[v])
        return out


def accepted(ws, cs):
    f = 0
    for w in ws:
        if not f & MASK[w]:
            f |= MASK[w]
    stack = [f]
    for c in cs:
        if not stack:
            return False
        f = stack.pop()
        if f >> c & 1:
            return False
        stack += [f | MASK[v] for v in reversed(ROWS[c]) if not f & MASK[v]]
    return not stack


def write_fifth(T, quads):
    certs, size, known = [], 0, 0
    for q in quads:
        for x in range(3):
            where = {}
            for o, a in zip((6, 5, 4, 3), q):
                back = {v: k for k, v in NAME[o].items()} | {0: 0, 1: 1, 2: 2}
                for w in T[a]:
                    v = tuple(back[y] for y in w)
                    if x not in v:
                        where.setdefault(IX[tuple(y - (y > x) for y in v)], (o, IX[w]))
            core = sorted(where)
            f = 0
            for w in core:
                assert not f & MASK[w]
                f |= MASK[w]
            cs = search(f)
            k = len(core)
            while k:
                j = 0
                while j < len(core):
                    if accepted(core[:j] + core[j + k:], cs):
                        core = core[:j] + core[j + k:]
                    else:
                        j += k
                k //= 2
            assert accepted(core, cs)
            size, known = size + len(cs), known + len(core)
            certs.append([d for o in (6, 5, 4, 3) for d in [c + 1 for p, c in map(where.get, core) if p == o] + [0]] + cs)
    out = head("REP219Fifth", ["Tests.REP194Start"], "why no quadruple has a fifth face",
               "doc/trace/REP219.md. From `scripts/rep219/write.py`, which nothing relies on. Three certificates for each quadruple, for the faces without field 0, 1\n"
               "and 2. Each has the words that it uses, by the face that has them (without field 6, 5, 4, 3), and then the demands to go on at.")
    out += "set_option maxRecDepth 1000000\n\n"
    for g in range(4):
        part = certs[36 * g:36 * g + 36]
        out += f"/-- For the quadruples from number {12 * g} on. -/\nnoncomputable def fifth{g} : List (List Nat) := [\n  " + ",\n  ".join(f"packed% \"\\\n  {text(c)}\"" for c in part) + "]\n\n"
    (HERE / "REP219Fifth.lean").write_text(out + END)
    print(len(certs), "certificates for the fifth face,", size, "steps from", known, "words, the longest with", max(map(len, certs)), "digits")


if __name__ == "__main__":
    lessons, count, sides = load(sys.argv[1])
    write_lessons(lessons, count)
    write_fifth(*write_tables(sides))
