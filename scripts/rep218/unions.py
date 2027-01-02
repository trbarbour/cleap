#!/usr/bin/env python3
"""Step REP218: the proper parts for class G, found anew, and the data of Cleap/Tests/REP218Seven.lean.

    pip install python-sat; python3 scripts/rep218/unions.py [PART OF]      (about 2 minutes as three parts 0 3, 1 3, 2 3)

Unlike the plan's program (doc/NOTE-LEAN-1702-EIGHT.md) this joins no six-field tables. It takes the 400 orders of the three
absent lists beside 0,1,2 that step REP194's eight orders allow, up to names and reading backwards, and asks a SAT solver for
every set of words with at most six of seven fields that meets each demand with at most five fields. Nothing relies on
it: the kernel checks the union that it finds. That there is no other one is the solver's word only."""
import sys, time
from itertools import combinations, permutations
from pysat.solvers import Solver

F = 7
words = [w for k in range(F) for w in permutations(range(F), k)]
number = {w: i + 1 for i, w in enumerate(words)}
without = lambda m, w: tuple(x for x in w if x != m)
demands = [(m, u, [number[u]] + [number[u[:i] + (m,) + u[i:]] for i in range(len(u) + 1)])
           for u in words if len(u) <= 5 for m in range(F) if m not in u]


def clauses(gone):
    out = [[number[()]]] + [[-number[g]] for g in gone]
    absent = {number[g] for g in gone}
    for m, u, vs in demands:
        k = 1 + sum(without(m, g) == u for g in gone)
        vs = [v for v in vs if v not in absent]
        out += [[-v for v in c] for c in combinations(vs, k + 1)]
        out += [list(c) for c in combinations(vs, len(vs) - k + 1)]
    return out


def turns():
    for a in permutations((0, 1, 2)):
        for x, y in (((3, 4), (5, 6)), ((5, 6), (3, 4))):
            for p in permutations(x):
                for q in permutations(y):
                    for back in (False, True):
                        yield a + p + q, back


def turn(t, w):
    v = tuple(t[0][x] for x in w)
    return v[::-1] if t[1] else v


def classes():
    """The orders of REP194 for two lists of five fields with 0,1,2 in common, and all orders of the four other fields."""
    eight = [tuple(map(int, w)) for w in '01234 12034 20134 21034 34012 34120 34201 34210'.split()]
    named = lambda a, b: [tuple({3: x, 4: y}.get(c, c) for c in w) for w in eight for x, y in ((a, b), (b, a))]
    keep = [t for t in turns() if turn(t, (0, 1, 2)) == (0, 1, 2)]
    seen = {}
    for a in named(3, 4):
        for b in named(5, 6):
            for c in permutations((3, 4, 5, 6)):
                seen.setdefault(min((tuple(sorted((turn(t, a), turn(t, b)))), turn(t, c)) for t in keep), (a, b, c))
    return [seen[k] for k in sorted(seen)]


def pack(table):
    ws = sorted((''.join(map(str, w)) for w in table), key=lambda w: (len(w), w))
    return ['0x' + ''.join('%06x' % int('1' + w, 8) for w in reversed(ws[i:i + 22])) for i in range(0, len(ws), 22)]


if __name__ == '__main__':
    part, of = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (0, 1)
    found, conflicts, start = [], 0, time.time()
    cs = classes()
    for i, (a, b, c) in enumerate(cs):
        if i % of == part:
            gone = ((0, 1, 2), a, b, c)
            with Solver(name='cadical153', bootstrap_with=clauses(gone)) as s:
                while s.solve():
                    m = s.get_model()[:len(words)]
                    found.append((gone, frozenset(words[v - 1] for v in m if v > 0)))
                    print('class', i, 'lacks', gone, flush=True)
                    s.add_clause([-v for v in m])
                conflicts += s.accum_stats()['conflicts']
    print(len(cs), 'classes,', len(found), 'tables in this part,', conflicts, 'conflicts,', round(time.time() - start), 's')
    for gone, table in found:
        images = {frozenset(turn(t, w) for w in table) for t in turns()}
        kept = {frozenset(turn(t, w) for w in table) for t in turns() if (0, 1, 2) in {turn(t, g) for g in gone}}
        print('images', len(images), 'for the absent list 0,1,2:', len(kept))
        want = {(0, 1, 2), (3, 4, 6, 5), (0, 1, 2, 4, 3), (0, 1, 2, 5, 6)}
        for t in turns():
            if {turn(t, g) for g in gone} == want:
                lean = open('Cleap/Tests/REP218Seven.lean').read()
                print('the same data as in the Lean file:', ',\n  '.join(pack([turn(t, w) for w in table])) in lean)
