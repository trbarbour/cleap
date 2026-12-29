"""The ways and the searches of step REP151B, and the Lean module with the certificates. Nothing trusts this program: the kernel checks
what it writes.

    lake env lean scripts/rep151b/tables.lean > tables.txt
    python3 scripts/rep151b/ways.py six tables.txt > six.txt
    /tmp/search151b 6 4000 5 3 < six.txt > six.out                          # 10 minutes with 3 threads
    python3 scripts/rep151b/ways.py seven tables.txt six.txt six.out > seven.txt     # the ways that no such search ends
    /tmp/search151b 7 3000 4 3 < seven.txt > seven.out
    python3 scripts/rep151b/ways.py write tables.txt six.txt six.out seven.txt seven.out > Cleap/Tests/REP151BData.lean

A way is what `Cleap.Tests.REP151B.ways` lists: which fields the three lists have, and the faces that lack one list at most. A case is one
more face, or all seven fields: the words that a way gives it, and for each absent list the lists that it can be.
"""
import collections
import itertools
import math
import sys

TURNS = (0, 6, 3, 1, 5, 2, 4)
PATTERNS = list(itertools.product((True, False), repeat=3))


def grow(n, w=()):
    yield w
    for x in range(n):
        if x not in w:
            yield from grow(n, (*w, x))


WORDS = {n: list(grow(n)) for n in (6, 7)}
CODE = {n: {w: i for i, w in enumerate(WORDS[n])} for n in (6, 7)}


def back(w, n=6):
    return tuple(n - 1 - x for x in reversed(w))


def raised(a, w):
    return tuple(x + (x >= a) for x in w)


def lowered(a, w):
    return tuple(x - (x > a) for x in w)


def tables(path):
    """All tables for six fields that lack one list at most: the list and the words, in the order of `labelled`."""
    lines = open(path).read().splitlines()
    whole = [(None, int(n)) for n in lines[0].split()]
    one = []
    for line in lines[1:]:
        q, ns = line.split("|")
        one += [(tuple(map(int, q.split())), int(n)) for n in ns.split()]
    code = CODE[6]
    flip = lambda n: sum(1 << code[back(w)] for i, w in enumerate(WORDS[6]) if n >> i & 1)
    more = [(back(q), flip(n)) for q, n in one]
    rows = whole + one + [x for x in more if x not in one]
    return [(q, frozenset(w for i, w in enumerate(WORDS[6]) if n >> i & 1)) for q, n in rows]


def ways(rows):
    """The ways, in the order of `Cleap.Tests.REP151B.ways`: the fields of each list, each list if it is known, the faces."""
    lifted = {a: [(q and raised(a, q), frozenset(raised(a, w) for w in ws)) for q, ws in rows] for a in TURNS}
    ids = {}
    key = {(a, i, c): ids.setdefault(frozenset(w for w in ws if c not in w), len(ids))
           for a in TURNS for i, (_, ws) in enumerate(lifted[a]) for c in TURNS if c != a}
    value = lambda done, w: sum(2 ** i for i, x in enumerate(reversed(done)) if x in w)
    found = [(((), None, 0),) * 3 + ((),)]
    done = ()
    for a in TURNS:
        rest = 6 - len(done)
        done = (*done, a)
        level = [(q, value(done, q or ()), i) for i, (q, _) in enumerate(lifted[a])]
        new = []
        for *lists, faces in found:
            for has in PATTERNS:
                if any(known is not None and (a in known) != h for (_, known, _), h in zip(lists, has)):
                    continue
                ls = [((a, *fs) if h else fs, known, 2 * v + h) for (fs, known, v), h in zip(lists, has)]
                if not ls[0][2] >= ls[1][2] >= ls[2][2] or any(len(fs) + rest < 4 for fs, _, _ in ls):
                    continue
                if sum(has) <= 1:
                    new.append((*ls, faces))
                    continue
                j = None if all(has) else has.index(False)
                for q, v, i in level:
                    if (q is None) != (j is None):
                        continue
                    if j is not None and (v != ls[j][2] or ls[j][1] not in (None, q)):
                        continue
                    if all(key[a, i, c] == key[c, k, a] for c, k in faces):
                        l2 = [(fs, q if k == j else known, v) for k, (fs, known, v) in enumerate(ls)]
                        new.append((*l2, ((a, i), *faces)))
        found = new
    return [([fs for fs, _, _ in ls], [known for _, known, _ in ls], [a for a, _ in faces],
             frozenset().union(*(lifted[a][i][1] for a, i in faces))) for *ls, faces in found]


def case(way, g):
    """The words of the face without `g`, and what is known about its absent lists. With `g = 7` all seven fields."""
    fields, known, faces, ws = way
    spec = tuple(sorted((k is not None, lowered(g, k) if k is not None else lowered(g, sorted(fs)))
                        for fs, k in zip(fields, known) if g not in fs))
    return spec, frozenset(lowered(g, w) for w in ws if g not in w)


def mirror(c):
    spec, ws = c
    return tuple(sorted((k, back(w) if k else tuple(sorted(back(w)))) for k, w in spec)), frozenset(map(back, ws))


def show(c, n):
    spec, ws = c
    code = CODE[n]
    sets = [[w] if k else itertools.permutations(w) for k, w in spec]
    return " ".join(str(code[w]) for w in sorted(ws, key=lambda w: (len(w), w))) + " | " + " ; ".join(
        " ".join(str(code[w]) for w in s) for s in sets)


def size(spec):
    return sum(1 if k else math.factorial(len(w)) for k, w in spec)


def lessons(cases, path, n):
    """The searches that were found: the lists, the words and the steps."""
    out = []
    for line in open(path):
        i, found = line.split(": ", 1)
        if "|" in found:
            ws, steps = found.split("|")
            out.append((cases[int(i)][0], frozenset(WORDS[n][int(x)] for x in ws.split()), [int(x) for x in steps.split()]))
    return out


def six_cases(all_ways):
    """The faces that lack two lists or three, each once: either it or its mirror image."""
    seen = {}
    for way in all_ways:
        for g in TURNS:
            c = case(way, g)
            if len(c[0]) > 1 and size(c[0]) < 1000:
                key = min(c, mirror(c), key=lambda c: (c[0], sorted(c[1])))
                seen.setdefault((key[0], key[1]), None)
    return list(seen)


def main():
    kind, path, *rest = sys.argv[1:]
    all_ways = ways(tables(path))
    print(len(all_ways), "ways", file=sys.stderr)
    cases = six_cases(all_ways)
    if kind == "six":
        print("\n".join(show(c, 6) for c in cases))
        return
    six = lessons(cases, rest[1], 6)
    by = collections.defaultdict(list)
    for j, (spec, ws, _) in enumerate(six):
        by[spec].append((ws, 2 * j))
        spec, ws = mirror((spec, ws))
        by[spec].append((ws, 2 * j + 1))
    memo = {}

    def fits(way):
        """The lessons that end this way: the face, twice the number of the lesson, and one more for its mirror image."""
        out = []
        for g in TURNS:
            c = case(way, g)
            if len(c[0]) > 1:
                if c not in memo:
                    memo[c] = [j for ws, j in by.get(c[0], ()) if ws <= c[1]]
                out += [(g, j) for j in memo[c]]
        return out

    found = [fits(w) for w in all_ways]
    big = list(dict.fromkeys(case(w, 7) for w, f in zip(all_ways, found) if not f))
    if kind == "seven":
        print(len(big), "cases for seven fields", file=sys.stderr)
        print("\n".join(show(c, 7) for c in big))
        return
    seven = lessons(big, rest[3], 7)
    number = 2 * len(six)
    for i, w in enumerate(all_ways):
        if not found[i]:
            c = case(w, 7)
            found[i] = [(7, number + 2 * j) for j, (spec, ws, _) in enumerate(seven) if spec == c[0] and ws <= c[1]]
            assert found[i], i
    every = six + seven
    cost = [len(steps) + len(ws) / 4 + 3 for _, ws, steps in every]
    users = collections.defaultdict(set)
    for i, f in enumerate(found):
        for _, j in f:
            users[j // 2].add(i)
    left, chosen = set(range(len(all_ways))), []
    while left:
        j = max(users, key=lambda j: len(users[j] & left) / cost[j])
        chosen.append(j)
        left -= users[j]
    for j in sorted(chosen, key=lambda j: -cost[j]):        # those that the others make superfluous go
        if all(any(k // 2 != j and k // 2 in chosen for _, k in found[i]) for i in users[j]):
            chosen.remove(j)
    chosen.sort(key=lambda j: (j >= len(six), every[j][0]))
    write(every, chosen, len(six), found)


def write(every, chosen, n_six, found):
    place = {j: i for i, j in enumerate(chosen)}
    n = sum(j < n_six for j in chosen)
    print(n, "lessons for six fields,", len(chosen) - n, "for seven;", sum(len(every[j][2]) for j in chosen), "steps",
          file=sys.stderr)
    hints = []
    for f in found:
        g, j = min(((g, j) for g, j in f if j // 2 in place), key=lambda x: (len(every[x[1] // 2][1]), x))
        hints.append(8 * (place[j // 2] - n if g == 7 else place[j // 2] + n * (j % 2)) + g)
    parts = {}
    for name, group in (("six", [j for j in chosen if j < n_six]), ("seven", [j for j in chosen if j >= n_six])):
        code = CODE[len(name) == 5 and 7 or 6]
        parts[name + "Known"] = ",\n".join("  ([" + ", ".join(f"({str(k).lower()}, {list(w)})" for k, w in spec) + f"], {len(list(js))})"
                                           for spec, js in itertools.groupby(group, key=lambda j: every[j][0]))
        ordered = [sorted(every[j][1], key=lambda w: (len(w), w)) for j in group]
        parts[name + "Words"] = (pack([x for ws in ordered for x in [*(code[w] + 1 for w in ws), 0]]) if name == "six" else
                                 pack([x for ws in ordered for x in [*(int("1" + "".join(map(str, w)), 8) + 1 for w in ws), 0]], 24))
        parts[name + "Steps"] = pack([x for j in group for x in [*(c + 1 for c in every[j][2]), 0]])
    print(HEAD.format(hints=pack(hints), **parts), end="")


def pack(xs, width=14):
    """Some numbers of so many bits in each, after a 1."""
    out = []
    for i in range(0, len(xs), 504 // width):
        n = 1
        for x in xs[i:i + 504 // width]:
            n = n << width | x
        out.append(f"  0x{n:x}")
    return ",\n".join(out)


HEAD = """import Cleap.Bridge.REP72Search

/-!
# Cleap.Tests.REP151BData: the certificates of step REP151B

doc/trace/REP151B.md; results in doc/reports/REPORT-REP151B.md. Written by `scripts/rep151b/ways.py`. Nothing relies on it:
`Cleap/Tests/REP151BSix.lean` and `Cleap/Tests/REP151BSeven.lean` check it.
-/

namespace Cleap.Tests.REP151B

open Cleap.Trace.Obs.FieldsEnv Reuse

/-- What is known about an absent list: the list (`true`), or only its fields (`false`). -/
abbrev Known := Bool × List Nat

/-- Lessons, by what is known about the absent lists. Each has the numbers of its words, or the words, and a search. -/
abbrev Lessons (β : Type) := List (List Known × List (List β × List Nat))

/-- The lessons for each entry, so many as it says. -/
def grouped {{β : Type}} : List (List Known × Nat) → List (List β × List Nat) → Lessons β
  | [], _ => []
  | (k, n) :: gs, xs => (k, xs.take n) :: grouped gs (xs.drop n)

/-- What the lessons for six fields say about the absent lists, and for how many lessons. -/
def sixKnown : List (List Known × Nat) := [
{sixKnown}]

/-- Their words: the number of each and 1 more, and 0 after each lesson. -/
def sixWords : List Nat := read 14 [
{sixWords}]

/-- Their searches, in the same form. -/
def sixSteps : List Nat := read 14 [
{sixSteps}]

/-- What the lessons for seven fields say about the absent lists. -/
def sevenKnown : List (List Known × Nat) := [
{sevenKnown}]

/-- Their words: the letters of each after a 1, 3 bits for a letter. Then 1 more, and 0 after each lesson. -/
def sevenWords : List Nat := read 24 [
{sevenWords}]

/-- Their searches. -/
def sevenSteps : List Nat := read 14 [
{sevenSteps}]

/-- Lessons for six fields. -/
def six : Lessons Nat := grouped sixKnown ((split sixWords []).zip (split sixSteps []))

/-- Lessons for seven fields. -/
def seven : Lessons (List Nat) :=
  grouped sevenKnown (((split sevenWords []).map (List.map fun n => unpack 3 60 n [])).zip (split sevenSteps []))

/-- For each way a lesson that ends it: 8 times its number among those for six or for seven fields, and the field of the face, or 7. The
mirror images have numbers too, after the lessons for six fields. -/
def hints : List Nat := read 14 [
{hints}]

end Cleap.Tests.REP151B
"""

if __name__ == "__main__":
    main()
