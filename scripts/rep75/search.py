#!/usr/bin/env python3
"""REP75: how many orders does a tester need that knows the environment in advance?

A finite search, not a proof. For a small environment all pieces up to a depth are built, with the tree of each in
each order (the model of Cleap/Bridge/REP38Model.lean). An order set decides if pieces with the same trees in it have the
same trees in all orders. From the sets of orders in which two pieces differ, and from what `hide_iff` and `veil_iff` make
of the pieces, a least set of orders that meets them is computed. It is then tried on all pieces, and each miss gives one
more set to meet, until nothing is missed. So the number is exact for the pieces built. Trees are compared by 64-bit
hashes.

    python3 scripts/rep75/search.py            # about 45 seconds, needs numpy
"""
import collections, itertools as it, random, sys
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


def table(F, coins, depth):
    """For each order a row with the hash of each piece's trees."""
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
    base = {(S, t): np.array([tail(t, S, (False,))], dtype=U) for S, t in keys}
    H = base
    for _ in range(depth):
        N = {}
        for S, t in keys:
            a = H[S, t]
            N[S, t] = np.concatenate([base[S, t]] + [graft(read(f, S), lambda x: H[x[1], t]) for f in F]
                                     + [node(np.repeat(a, len(a)), np.tile(a, len(a)))])
        H = N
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


def difference(col, X, rng):
    """`X` does not decide. A least set of orders in which two pieces differ, none of them in `X`."""
    Y = list(X)
    for y in rng.permutation(len(col)):
        if y not in Y and not decides(col, Y + [y]):
            Y.append(int(y))
    return frozenset(range(len(col))) - set(Y)


def differences(col, tries, rng):
    return {difference(col, [], rng) for _ in range(tries)} if not decides(col, []) else set()


def own(F):
    """The fields that only wait for a coin of their own."""
    def coins(f):
        return set() if isinstance(f, bool) else {f[0]} | coins(f[1]) | coins(f[2])
    return [i for i, f in enumerate(F) if not isinstance(f, bool) and isinstance(f[1], bool) and f[1] == f[2]
            and all(f[0] not in coins(h) for j, h in enumerate(F) if j != i)]


def tables(O, col, keys):
    """What `hide_iff` and `veil_iff` make of all pairs of pieces: a client sees the difference only if it asks for the
    fields `I` before the result and for none of the fields `J`. Then the fields `J` count as known."""
    at = {o: i for i, o in enumerate(O)}
    for kinds in it.product((0, 1, 2), repeat=len(keys)):
        I = {i for i, k in zip(keys, kinds) if k == 1}
        J = {i for i, k in zip(keys, kinds) if k == 2}
        new = np.zeros_like(col)
        for x, (g, t) in enumerate(O):
            if I <= set(g) and not J & set(g):
                new[x] = col[at[tuple(sorted(J.union(g))), tuple(z for z in t if z not in J)]]
        _, first = np.unique(join(new, range(len(new))), return_index=True)
        yield new[:, first]


def minimal(Ds):
    out = []
    for D in sorted(Ds, key=len):
        if D and not any(x <= D for x in out):
            out.append(D)
    return out


def least(Ds):
    """A least set of orders with one in each of the sets."""
    def fits(Ds, k):
        if not Ds:
            return []
        if k == 0:
            return None
        for x in sorted(min(Ds, key=len)):
            X = fits([D for D in Ds if x not in D], k - 1)
            if X is not None:
                return [x] + X
        return None
    k = 0
    while (X := fits(Ds, k)) is None:
        k += 1
    return X


def cost(F, coins, depth, tries, rng):
    """The least number of orders that decides all pieces built, and what `tables` makes of them."""
    O, col = table(F, coins, depth)
    all_tables = list(tables(O, col, own(F)))
    Ds = {D for c in all_tables for D in differences(c, tries, rng)}
    while True:
        X = least(minimal(Ds))
        missed = {difference(c, X, rng) for c in all_tables if not decides(c, X)}
        if not missed:
            return len(X)
        assert all(D and not D & set(X) for D in missed)
        Ds |= missed


def wait(j):
    return (j, True, True)


def some_field(r, coins, d):
    if d == 0 or not coins or r.random() < 0.25:
        return r.random() < 0.5
    j = r.choice(coins)
    rest = [x for x in coins if x != j]
    return (j, some_field(r, rest, d - 1), some_field(r, rest, d - 1))


def main():
    r, rng = random.Random(5), np.random.default_rng(0)
    show = (0, False, True)
    fixed = [("one field, waits", (wait(0),), 2), ("one field, shows its coin", (show,), 2),
             ("two fields, both wait", (wait(0), wait(1)), 4), ("two fields, one shows its coin", (show, wait(1)), 4),
             ("two fields, both show their coins", (show, (1, False, True)), 2),
             ("three fields, all wait", (wait(0), wait(1), wait(2)), 8)]
    for name, F, want in fixed:
        got = cost(F, 4, 3, 40, rng)
        print(f"{name}: {got}")
        assert got == want, (name, got, want)
    shapes = [lambda j: wait(j), lambda j: (j, False, True), lambda j: (j, wait((j + 1) % 4), True),
              lambda j: (j, wait((j + 1) % 4), wait((j + 2) % 4)), lambda j: (j, wait((j + 1) % 4), False)]
    for name, n, envs in (
            ("two random fields", 2, [tuple(some_field(r, [0, 1, 2], 3) for _ in range(2)) for _ in range(300)]),
            ("a random field and one that waits", 2, [(wait(3), some_field(r, [0, 1, 2], 3)) for _ in range(100)]),
            ("three fields of simple shapes", 3, [tuple(r.choice(shapes)(r.randrange(4)) for _ in range(3)) for _ in range(40)])):
        got = collections.Counter(cost(F, 4, 3, 40, rng) for F in envs)
        print(f"{name}, {len(envs)} environments, orders needed: {sorted(got.items())}")
        assert max(got) <= 2 ** n, "more than one order for each set of fields"


if __name__ == "__main__":
    sys.exit(main())
