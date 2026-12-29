"""The searches of step REP151, and the Lean module with their certificates. Nothing trusts this program: the kernel checks what it
writes.

    echo 'import Cleap.Tests.REP152Tables
    #eval IO.println (" ".intercalate (Cleap.Tests.REP152.none₆.map toString))' > six.lean
    lake env lean six.lean > six.txt
    python3 scripts/rep151/faces.py cases six.txt > cases.txt
    /tmp/search151 40 1 < cases.txt > found1.txt
    python3 scripts/rep151/faces.py left six.txt found1.txt > left.txt      # the cases of the starts that no search ends
    /tmp/search151 300 1 < left.txt > found2.txt                            # and so on, with a higher limit
    python3 scripts/rep151/faces.py write six.txt found1.txt found2.txt ... > Cleap/Tests/REP151Data.lean

A start is a choice of the faces without 0, 1 and 2 that fit together. A case is one more face: the words that a start gives it.
"""
import collections
import heapq
import itertools
import sys

LETTERS = 3
BITS = 11
NAMES = range(6)


def grow(w=()):
    yield w
    for x in NAMES:
        if x not in w:
            yield from grow((*w, x))


WORDS = list(grow())
CODE = {w: i for i, w in enumerate(WORDS)}
# The three ways to share the fields 3 to 6 between the two long lists. For each: the fields of one list, another field, the one left out.
SPLITS = [[(3, 4, 5, 6), (3, 4, 6, 5), (5, 6, 3, 4), (5, 6, 4, 3)],
          [(3, 5, 4, 6), (3, 5, 6, 4), (4, 6, 3, 5), (4, 6, 5, 3)],
          [(3, 6, 4, 5), (3, 6, 5, 4), (4, 5, 3, 6), (4, 5, 6, 3)]]


def starts(path):
    """The starts, in the order of `Cleap.Tests.REP151.starts`: each as its words over 0 to 6."""
    tables = [int(x) for x in open(path).read().split()]
    orders = [w for w in WORDS if len(w) == 6 and [x for x in w if x >= 2] == [2, 3, 4, 5]]
    faces = []
    for o in orders:
        faces += [frozenset(tuple(o[x] for x in w) for i, w in enumerate(WORDS) if n >> i & 1) for n in tables]
    raised = [[frozenset(tuple(x + (x >= a) for x in w) for w in f) for f in faces] for a in range(3)]
    key = [[[frozenset(w for w in f if c not in w) for c in range(3)] for f in raised[a]] for a in range(3)]
    n = range(len(faces))
    return [raised[0][i] | raised[1][j] | raised[2][k] for i in n for j in n if key[0][i][1] == key[1][j][0]
            for k in n if key[0][i][2] == key[2][k][0] and key[1][j][2] == key[2][k][1]]


def case(start, way):
    """The words of one more face."""
    name = {x: i for i, x in enumerate((0, 1, 2, *way[:3]))}
    return frozenset(CODE[tuple(name[x] for x in w)] for w in start if all(x in name for x in w))


def load(paths):
    found = set()
    for path in paths:
        for line in open(path):
            if "|" in line:
                words, steps = ([int(x) for x in part.split()] for part in line.split("|"))
                found.add((frozenset(words) - {0}, tuple(steps)))
    return sorted(found, key=lambda x: (len(x[1]), len(x[0]), sorted(x[0]), x[1]))


def cover(cases, lessons):
    """For each start and way to share, the lessons that apply, with the number of the face."""
    where = {c: [j for j, (ws, _) in enumerate(lessons) if ws <= c] for c in {c for s in cases for ways in s for c in ways}}
    return [[{j: i for i, c in enumerate(ways) for j in where[c]} for ways in s] for s in cases]


def choose(cover, lessons):
    """Few and short lessons for all."""
    use = collections.defaultdict(set)
    todo = {(k, i) for k, s in enumerate(cover) for i in range(3)}
    for k, i in todo:
        for j in cover[k][i]:
            use[j].add((k, i))
    price = {j: len(lessons[j][0]) + 2 * len(lessons[j][1]) + 3 for j in use}
    heap = [(-len(use[j]) / price[j], j) for j in use]
    heapq.heapify(heap)
    chosen = []
    while todo:
        _, j = heapq.heappop(heap)
        gain = -len(use[j] & todo) / price[j]
        if heap and gain > heap[0][0]:
            heapq.heappush(heap, (gain, j))
        else:
            chosen.append(j)
            todo -= use[j]
    # The last ones may have made others superfluous.
    for j in sorted(chosen, key=lambda j: -price[j]):
        rest = [x for x in chosen if x != j]
        if all(any((k, i) in use[x] for x in rest) for k, i in use[j]):
            chosen = rest
    return chosen


def pack(bits, flat):
    """As `Reuse.read` reads them."""
    assert all(0 <= x < 1 << bits for x in flat)
    size, big = min(60, 468 // bits), []
    for i in range(0, len(flat), size):
        n = 1
        for x in flat[i:i + size]:
            n = n << bits | x
        big.append(hex(n))
    return f"read {bits} [\n  " + ",\n  ".join(big) + "]"


def write(cases, lessons):
    ways = cover(cases, lessons)
    chosen = choose(ways, lessons)
    uses = collections.Counter(j for s in ways for w in s for j in chosen if j in w)
    chosen.sort(key=lambda j: -uses[j])
    hints = [next(4 * n + w[j] for n, j in enumerate(chosen) if j in w) for s in ways for w in s]
    words = [x for j in chosen for w in [*sorted(WORDS[c] for c in lessons[j][0]), ()] for x in [*(l + 1 for l in w), 0]]
    steps = [x for j in chosen for x in [*lessons[j][1], 0]]
    print(f"lessons: {len(chosen)}, words: {sum(len(lessons[j][0]) for j in chosen)}, steps: {len(steps) - len(chosen)}, "
          f"starts: {len(cases)}, uses: {len(set(hints))}", file=sys.stderr)
    print(HEAD.format(words=pack(LETTERS, words), steps=pack(BITS, steps), hints=pack(BITS, hints)), end="")


HEAD = """\
import Cleap.Bridge.REP72Search

/-!
# Cleap.Tests.REP151Data: the certificates of step REP151

doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP151.md. Written by `scripts/rep151/faces.py`. Nothing relies on this data:
`Cleap/Tests/REP151Six.lean` and `REP151Seven.lean` check it.
-/

namespace Cleap.Tests.REP151

open Cleap.Trace.Obs.FieldsEnv Reuse

/-- The letters of the words of all lessons, one more than each, with 0 after each word and one more 0 after each lesson. -/
def letters : List Nat := {words}

/-- The demands of the searches, with 0 after each search. -/
def steps : List Nat := {steps}

/-- For each start and each way to share the fields 3 to 6: four times the number of a lesson, and the number of the face. -/
def hints : List Nat := {hints}

end Cleap.Tests.REP151
"""


def main():
    command, six, *paths = sys.argv[1:]
    cases = [[[case(s, way) for way in ways] for ways in SPLITS] for s in starts(six)]
    if command == "write":
        return write(cases, load(paths))
    found = cover(cases, load(paths))
    left = {tuple(sorted(c)) for s, f in zip(cases, found) for ways, w in zip(s, f) if not w for c in ways}
    print(len(cases), "starts,", len(left), "cases", file=sys.stderr)
    for c in sorted(left):
        print(*c)


main()
