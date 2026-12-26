#!/usr/bin/env python3
"""REP86: which of the two last orders is needed for two fields `a` and `b`, if the environment is known?

A finite search, not a proof. All other fields are known, so there is one state and an environment with two fields over
three coins. All pieces up to a depth are built, with the tree of each in each order (the model of
Cleap/Bridge/REP38Model.lean): up to depth 3 with both results, and up to depth 4 with the result `false` only, since there
would be too many with both. The order "b, the result, a" is needed if two of the pieces differ in it and in no other order.
The environments are sorted by how many values a field shows once the other one is known: both in each state (u), both in
some state (e), or one in each (-). Trees are compared by 64-bit hashes.

    python3 scripts/rep86/search.py            # about a minute on four cores, needs numpy
"""
import collections, itertools as it, random, sys
from multiprocessing import Pool
import numpy as np

np.seterr(over="ignore")
U = np.uint64


def mix(x):
    x = np.asarray(x, dtype=U).copy()
    x ^= x >> U(30); x *= U(0xBF58476D1CE4E5B9); x ^= x >> U(27); x *= U(0x94D049BB133111EB)
    return x ^ (x >> U(31))


def node(a, b):
    return mix(np.asarray(a, U) * U(0x9E3779B97F4A7C15) + mix(np.asarray(b, U) + U(12345)))


def leaf(vs):
    n = 1
    for v in vs:
        n = 2 * n + int(v)
    return mix(U(n + 1000003))


def read(f, S):
    """A field is a bool, or (coin, field, field). The result is a leaf (value, state) or a list of two trees."""
    if isinstance(f, bool):
        return (f, S)
    j, f0, f1 = f
    if S[j] is not None:
        return read(f1 if S[j] else f0, S)
    return [read(f0, S[:j] + (0,) + S[j + 1:]), read(f1, S[:j] + (1,) + S[j + 1:])]


def leaves(t):
    return [t] if isinstance(t, tuple) else leaves(t[0]) + leaves(t[1])


def graft(t, k):
    return k(t) if isinstance(t, tuple) else node(graft(t[0], k), graft(t[1], k))


def orders(n):
    return [(g, t) for k in range(n + 1) for g in it.combinations(range(n), k)
            for m in range(n - k + 1) for t in it.permutations([i for i in range(n) if i not in g], m)]


def table(F, coins, depth, results):
    """For each order a row with the hash of each piece's trees. The pieces give one of `results`."""
    S0 = (None,) * coins
    states, todo = {S0}, [S0]
    while todo:
        S = todo.pop()
        for f in F:
            for _, S2 in leaves(read(f, S)):
                if S2 not in states:
                    states.add(S2); todo.append(S2)
    O = orders(len(F))

    def tail(t, S, acc):
        return leaf(acc) if not t else graft(read(F[t[0]], S), lambda x: tail(t[1:], x[1], acc + (x[0],)))

    keys = [(S, t) for S in states for t in {t for _, t in O}]
    base = {(S, t): np.array([tail(t, S, (r,)) for r in results], dtype=U) for S, t in keys}
    H = base
    for _ in range(depth):
        N = {}
        for S, t in keys:
            a = H[S, t]
            N[S, t] = np.concatenate([base[S, t]] + [graft(read(f, S), lambda x: H[x[1], t]) for f in F]
                                     + [node(np.repeat(a, len(a)), np.tile(a, len(a)))])
        ks=list(N); r=np.zeros(len(N[ks[0]]),U)
        for k in ks: r=mix(r*U(31)+N[k])
        _,first=np.unique(r,return_index=True)
        H={k:v[first] for k,v in N.items()}
    rows = []
    for g, t in O:
        cur = {S0}
        for i in g:
            cur = {S2 for S in cur for _, S2 in leaves(read(F[i], S))}
        r = np.zeros(len(H[S0, ()]), U)
        for S in sorted(cur, key=str):
            r = mix(r * U(31) + H[S, t])
        rows.append(r)
    col = np.stack(rows)
    _, first = np.unique(join(col, range(len(col))), return_index=True)
    return O, col[:, first]


def join(col, X):
    r = np.zeros(col.shape[1], U)
    for x in X:
        r = mix(r * U(31) + col[x])
    return r


def decides(col, X):
    return len(np.unique(join(col, X))) == col.shape[1]


def wait(j):
    return (j, True, True)


def show(j):
    return (j, False, True)


SHAPES = [wait(0), wait(1), show(0), show(1), (0, show(1), False), (0, show(1), (1, True, False)), (0, show(1), show(1)),
          (1, show(0), (0, True, False)), (2, show(0), False), (2, show(1), False), (2, show(0), wait(0)),
          (2, wait(1), show(1)), (2, show(0), show(1)), (1, show(2), (2, True, False)), (1, show(2), show(2))]


def some_field(r, coins, d):
    if d == 0 or not coins or r.random() < 0.25:
        return r.random() < 0.5
    j = r.choice(coins)
    rest = [x for x in coins if x != j]
    return (j, some_field(r, rest, d - 1), some_field(r, rest, d - 1))


def kind(F, a, b):
    """How many values `a` shows once `b` is known."""
    n = {len({v for v, _ in leaves(read(F[a], S))}) for _, S in leaves(read(F[b], (None,) * 3))}
    return "u" if n == {2} else "e" if 2 in n else "-"


RUNS = [(3, (False, True)), (4, (False,))]


def study(job):
    F, (depth, results) = job
    O, col = table(F, 3, depth, results)
    at = {o: i for i, o in enumerate(O)}
    needed = [not decides(col, [x for x in range(len(O)) if x != at[(b,), (a,)]]) for a, b in ((0, 1), (1, 0))]
    return (kind(F, 0, 1), kind(F, 1, 0)), tuple(needed), col.shape[1]


def main():
    r = random.Random(7)
    envs = []
    while len(envs) < 160:
        F = tuple(some_field(r, [0, 1, 2], 3) for _ in range(2)) if r.random() < 0.4 else tuple(r.sample(SHAPES, 2))
        if not any(isinstance(f, bool) for f in F):
            envs.append(F)
    for run in RUNS:
        with Pool(4) as pool:
            got = pool.map(study, [(F, run) for F in envs], chunksize=4)
        print(f"depth {run[0]}, results {run[1]}: up to", max(m for _, _, m in got), "pieces for each of", len(envs),
              "environments")
        for (k, n), m in sorted(collections.Counter((k, n) for k, n, _ in got).items()):
            print(f"  a after b: {k[0]}, b after a: {k[1]}, needed (a last, b last): {n}, environments: {m}")
            assert n != (True, True), "both orders are needed in one state"
            assert not n[0] or (k[0] != "-" and k[1] == "-"), "a last is needed otherwise"
            assert not n[1] or (k[1] != "-" and k[0] == "-"), "b last is needed otherwise"


if __name__ == "__main__":
    sys.exit(main())
