#!/usr/bin/env python3
"""REP92: are the orders of `sixteen` in Cleap/Tests/REP92Third.lean enough outside of its environments? A finite search.

Two fields over three coins, and all pieces up to depth 2, with those that ask or toss once more before two equal ones (the
model of Cleap/Bridge/REP38Model.lean). For each set of the two fields there is one order: the fields with one value before
the result, and those with two values after it. The order that asks for both fields first is added. The script looks for two
pieces that agree in these orders and not in all 10. Trees are compared as they are, without hashes.

    python3 scripts/rep92/search.py            # ten seconds
"""
import itertools as it, random
from collections import Counter

START = (None,) * 3


def read(f, S):
    """A field is a bool, or (coin, field, field). A leaf is a tuple (value, state), a node a list of two trees."""
    if isinstance(f, bool):
        return (f, S)
    j, f0, f1 = f
    if S[j] is not None:
        return read(f1 if S[j] else f0, S)
    return [read(f0, S[:j] + (0,) + S[j + 1:]), read(f1, S[:j] + (1,) + S[j + 1:])]


def bind(t, k):
    return k(t) if isinstance(t, tuple) else [bind(t[0], k), bind(t[1], k)]


def leaves(t):
    return [t] if isinstance(t, tuple) else leaves(t[0]) + leaves(t[1])


def run(e, F, S):
    if e[0] == "out":
        return (e[1], S)
    if e[0] == "ask":
        return bind(read(F[e[1]], S), lambda x: run(e[2], F, x[1]))
    return [run(e[1], F, S), run(e[2], F, S)]


def reads(F, g, S, seen):
    return bind(read(F[g[0]], S), lambda x: reads(F, g[1:], x[1], seen + (x[0],))) if g else (seen, S)


def observe(F, e, g, t):
    return repr(bind(reads(F, g, START, ()), lambda x: bind(run(e, F, x[1]), lambda y:
                bind(reads(F, t, y[1], x[0] + (y[0],)), lambda z: (z[0],)))))


OUT = [("out", False), ("out", True)]


def deeper(es, pairs):
    return OUT + [("ask", i, e) for i in (0, 1) for e in es] + [("toss", a, b) for a, b in pairs]


ONE = deeper(OUT, it.product(OUT, OUT))
TWO = deeper(ONE, it.product(ONE, ONE))
PIECES = list(dict.fromkeys(TWO + deeper(TWO, [(e, e) for e in TWO])))
ORDERS = [(g, t) for g in ((), (0,), (1,), (0, 1)) for m in range(3)
          for t in it.permutations([i for i in (0, 1) if i not in g], m)]


def enough(F):
    two = [len({v for v, _ in leaves(read(f, START))}) == 2 for f in F]
    few = [(tuple(i for i in X if not two[i]), tuple(i for i in X if two[i])) for X in ((), (0,), (1,), (0, 1))] + [((0, 1), ())]
    found = {}
    for e in PIECES:
        key = tuple(observe(F, e, *o) for o in few)
        if key not in found:
            found[key] = e
        elif any(observe(F, e, *o) != observe(F, found[key], *o) for o in ORDERS):
            return False
    return True


def some_field(r, coins, d):
    if d == 0 or r.random() < 0.25:
        return r.random() < 0.5
    j = r.choice(coins)
    rest = [x for x in coins if x != j]
    return (j, some_field(r, rest, d - 1), some_field(r, rest, d - 1))


def main():
    assert len(ORDERS) == 10
    print(len(PIECES), "pieces")
    for F in it.product(((0, True, True), (0, False, True)), ((1, True, True), (1, False, True))):
        assert enough(F), F
    print("coins of their own: enough in all 4 environments")
    shared = ((0, True, (2, True, False)), (2, False, (0, False, True)))
    assert not enough(shared)
    r, seen = random.Random(3), set()
    while len(seen) < 120:
        F = (some_field(r, [0, 1, 2], 2), some_field(r, [0, 1, 2], 2))
        if not any(isinstance(f, bool) for f in F):
            seen.add(F)
    print("random fields:", dict(Counter("enough" if enough(F) else "not enough" for F in sorted(seen, key=repr))))


if __name__ == "__main__":
    main()
