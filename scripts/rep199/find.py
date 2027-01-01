#!/usr/bin/env python3
"""Step REP199: a balanced tree of one piece behind a part of x2, where the one run that waits is inside the part.

Needs numpy and scipy. Nothing in Lean relies on this program: Cleap/Tests/REP199Inner.lean has the tables, and the kernel checks them.

    python3 scripts/rep199/find.py            the tables of the test, two minutes
    python3 scripts/rep199/find.py 18 22 0    the same without the search for a short one

Weights are polynomials in x and y, as dictionaries from (i, j) to the factor of x^i y^j.
  s  the ends of the piece, a  those that stop (the others ask for x1), m  the least term of a
  t  the runs of the part, k  the one of them that waits, q  what it leaves
By section 5 of doc/reports/REPORT-REP189.md balance says (q - 1) ((a / m)^2 - s k) = s t - 1. For a given piece and k this is LINEAR in q and t.
A polynomial is that of a tree exactly if q = 1 + (x + y - 1) Q, where Q counts the choices at each place and no place has more than the ways to it.
That is linear in Q too. So a solver for linear programs in whole numbers finds q and t, or says that there are none up to the given degrees.
"""
import sys
from collections.abc import Iterable

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

Place = tuple[int, int]
Pol = dict[Place, int]
Linear = tuple[dict[int, int], int]  # the factors of the unknowns, and a constant
ONE: Pol = {(0, 0): 1}
MORE: Pol = {(1, 0): 1, (0, 1): 1, (0, 0): -1}  # what one choice adds

STOP: Pol = {(1, 0): 1, (2, 2): 1, (3, 1): 1, (4, 2): 1, (4, 3): 1, (2, 3): 1, (3, 4): 1}
PIECE: Pol = {**STOP, (0, 2): 1, (1, 3): 1}
WAITS: Place = (2, 2)


def add(p: Pol, q: Pol, c: int = 1) -> Pol:
    r = {k: p.get(k, 0) + c * q.get(k, 0) for k in {**p, **q}}
    return {k: v for k, v in r.items() if v}


def mul(p: Pol, q: Pol) -> Pol:
    r: Pol = {}
    for (a, b), v in p.items():
        for (c, d), w in q.items():
            r[a + c, b + d] = r.get((a + c, b + d), 0) + v * w
    return {k: v for k, v in r.items() if v}


def shift(p: Pol, k: Place) -> Pol:
    return mul(p, {k: 1})


def before(c: Place) -> list[Place]:
    return [(c[0] - 1, c[1]), (c[0], c[1] - 1)]


def choices(p: Pol) -> Pol:
    """How many choices a tree with these ends has at each place. Fails if there is no such tree."""
    deg = max(i + j for i, j in p)
    out: Pol = {}
    for n in range(deg + 1):
        for i in range(n + 1):
            c = (i, n - i)
            k = sum(out.get(b, 0) for b in before(c)) + (c == (0, 0)) - p.get(c, 0)
            assert k >= 0 and p.get(c, 0) >= 0, c
            if k:
                out[c] = k
    assert add(mul(MORE, out), ONE) == p
    return out


def places(s: Pol, a: Pol, k: Place) -> tuple[Place, Place, Pol]:
    """The least term of `a`, the place of the part in the tree of x2, and the factor of q - 1."""
    m = min(i for i, _ in a), min(j for _, j in a)
    assert m in a
    root = shift(a, (-m[0], -m[1]))
    return m, (k[0] + 2 * m[0], k[1] + 2 * m[1]), add(mul(root, root), shift(s, k), -1)


def solve(s: Pol, a: Pol, k: Place, dq: int, dt: int, short: bool) -> tuple[Pol, Pol]:
    """The choices of q and of t, up to these degrees. `short`: as few runs as possible."""
    _, o, factor = places(s, a, k)
    unknown = [(z, (i, j)) for z, d in enumerate((dq, dt)) for i in range(d + 1) for j in range(d + 1 - i)]
    index = {u: n for n, u in enumerate(unknown)}
    rows: list[dict[int, int]] = []
    low: list[float] = []
    high: list[float] = []

    def need(f: Linear, lo: float, hi: float) -> None:
        rows.append(f[0])
        low.append(lo - f[1])
        high.append(hi - f[1])

    def form(parts: Iterable[tuple[int, Pol]], const: Pol) -> dict[Place, Linear]:
        out: dict[Place, Linear] = {c: ({}, v) for c, v in const.items()}
        for z, pol in parts:
            for (z2, c), n in index.items():
                if z2 == z:
                    for e, w in pol.items():
                        f = out.setdefault((c[0] + e[0], c[1] + e[1]), ({}, 0))[0]
                        f[n] = f.get(n, 0) + w
        return out

    def ends(f: dict[Place, Linear], c: Place) -> Linear:
        g: dict[int, int] = {}
        const = int(c == (0, 0))
        for b, sign in [(c, -1), *((b, 1) for b in before(c))]:
            h = f.get(b, ({}, 0))
            const += sign * h[1]
            for x, w in h[0].items():
                g[x] = g.get(x, 0) + sign * w
        return g, const

    def tree(f: dict[Place, Linear], room: Place | None) -> None:
        for c in set(f) | {(i + 1, j) for i, j in f} | {(i, j + 1) for i, j in f}:
            need(f.get(c, ({}, 0)), 0, np.inf)
            need(ends(f, c), int(c == room), np.inf)

    # (q - 1) factor = s t - 1, divided by x + y - 1
    for f in form([(0, factor), (1, {c: -v for c, v in s.items()})], {c: -v for c, v in choices(s).items()}).values():
        need(f, 0, 0)
    tree(form([(0, ONE)], {}), None)
    tree(form([(1, ONE)], {}), k)
    rest = add(s, {o: 1}, -1)  # x2 with the part as one end
    tree(form([(1, rest), (0, shift(rest, k))], choices(s)), o)
    at = [(r, c, w) for r, row in enumerate(rows) for c, w in row.items() if w]
    matrix = coo_matrix(([w for *_, w in at], ([r for r, *_ in at], [c for _, c, _ in at])), shape=(len(rows), len(unknown)))
    found = milp(np.array([float(short and z == 1) for z, _ in unknown]), constraints=LinearConstraint(matrix, low, high),
                 integrality=np.ones(len(unknown)), bounds=Bounds(0, np.inf), options={"time_limit": 900})
    assert found.x is not None, found.message
    value = [round(x) for x in found.x]
    out = tuple({c: value[n] for (z2, c), n in index.items() if z2 == z and value[n]} for z in (0, 1))
    return out[0], out[1]


def check(s: Pol, a: Pol, k: Place, cq: Pol, ct: Pol) -> None:
    """Everything again, in whole numbers without a limit. Prints the sizes."""
    q, t = add(mul(MORE, cq), ONE), add(mul(MORE, ct), ONE)
    m, o, factor = places(s, a, k)
    assert mul(add(q, ONE, -1), factor) == add(mul(s, t), ONE, -1)
    assert choices(q) == cq and choices(t) == ct and t[k] >= 1
    extra = add(q, ONE, -1)
    whole = mul(s, add(t, shift(extra, k)))
    runs = add(whole, shift(extra, (o[0] + k[0], o[1] + k[1])), -1)
    held = add(whole, mul(shift(a, k), extra), -1)
    rest = add(add(runs, shift(t, o), -1), {o: 1})
    choices(rest)
    assert rest[o] >= 1
    for name, p in (("piece", s), ("what waits", q), ("part of x2", t), ("runs of x2", runs), ("tree of the piece", held), ("start", whole)):
        print(f"-- {name}: {sum(p.values())} ends")
    print(f"-- the run that waits is at {k} in the part, the part at {o}")


def lean(p: Pol) -> str:
    n = max(i for i, _ in p) + 1
    rows = ([p.get((i, j), 0) for j in range(max((b for a, b in p if a == i), default=-1) + 1)] for i in range(n))
    return "[" + ",\n  ".join(str(r) for r in rows) + "]"


def main() -> None:
    dq, dt, short = [*map(int, sys.argv[1:4])] or (18, 22, 1)
    cq, ct = solve(PIECE, STOP, WAITS, dq, dt, bool(short))
    check(PIECE, STOP, WAITS, cq, ct)
    print(f"def restC : Pol₂ := {lean(cq)}\ndef partC : Pol₂ := {lean(ct)}")


if __name__ == "__main__":
    main()
