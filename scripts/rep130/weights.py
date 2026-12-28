#!/usr/bin/env python3
"""Step REP130: weights for one kind of faces and a fixed pair of surplus lists.

    python3 scripts/rep130/weights.py            # checks the 8 stored sets with whole numbers, some seconds, without Lean
    python3 scripts/rep130/weights.py --make     # finds the weights again and prints the code; needs scipy, some minutes
    python3 scripts/rep130/weights.py --values   # the least further surplus of each kind and pair; needs scipy, 40 minutes
    python3 scripts/rep130/weights.py --others   # solver only: the other patterns of step REP120; needs scipy, an hour

Letters are fields, words are tails, as in scripts/rep120/weights.py, which this script uses. A demand is a letter m and a word
u without it, and the words that give u when m is erased serve it. A table whose surplus lists are p and q has one word for
each demand, and one more for each demand that p serves, and one more for each that q serves.

The check: a word weighs as much as the demands that it serves. No word with the letters 2, 3 and 4 weighs more than 0. The
demands weigh more than the known words, p and q together. So the table can't be balanced. The last set is used only if p
and q aren't in the table, and there p and q themselves may weigh more than 0.

The search is a linear program with fractions, and then rounded with whole numbers. Nothing relies on the solver.
"""
import re
import sys
import time
from pathlib import Path
from typing import Callable

sys.path.insert(0, str(Path(__file__).parent.parent / "rep120"))
from kinds import ALL, ROOT, Kind, flip, lean_lists, lines, numbers  # noqa: E402
from weights import Demand, Weights, demands, program, solve, words  # noqa: E402

Pair = tuple[str, str]
DATA = ROOT / "Cleap/Tests/REP130Data.lean"

# Single lists that a table for six fields can lack, by the solver of scripts/rep121/places.py, which prints them.
PLACES = set("""3210 4321 5432
01435 02134 02145 02453 12435 20135 32501 34012 34501 34512 43210 45012 45032 54321
012345 012534 102354 103254 105234 120345 123054 125034 204153 210543 304152 324150 325410 452301 453201 504132 513240 524130
534120 541032 543210""".split())
SIZES = [(4, 4), (5, 4), (5, 5), (6, 4)]  # with three common letters
SETS: list[tuple[int, Callable[[Pair], bool]]] = [  # the kind, and the pairs of each set
    (0, lambda x: x[1] == "4321"), (0, lambda x: x != EQUAL and x[1] != "4321"), (1, lambda x: True),
    (2, lambda x: x == CLOSE), (2, lambda x: x != CLOSE), (3, lambda x: True), (4, lambda x: True), (0, lambda x: x == EQUAL)]
CLOSE, EQUAL = ("4320", "4321"), ("4321", "5432")


def back(w: str) -> str:
    return "".join(str(6 - int(x)) for x in reversed(w))


def common(p: str, q: str) -> tuple[int, ...]:
    return tuple(sorted(int(x) for x in set(p) & set(q)))


def pairs() -> list[Pair]:
    """The pairs with three common letters that step REP121 leaves. Without a letter that only one list has, the other one is
    among PLACES, with the letters numbered again."""
    def fine(w: str, a: str) -> bool:
        return "".join(str(int(x) - (x > a)) for x in w) in PLACES
    lists = {k: [(w, {a for a in ALL if a not in w and fine(w, a)}) for w in words() if len(w) == k] for k in (4, 5, 6)}
    return [(p, q) for i, j in SIZES for p, sp in lists[i] if sp for q, sq in lists[j]
            if len(set(p) & set(q)) == 3 and set(p) - set(q) <= sq and set(q) - set(p) <= sp]


def ways(x: Pair) -> list[Pair]:
    """The mirror image, and the exchange of two lists of the same length."""
    p, q = x
    both = [x, (back(p), back(q))]
    return both + [(b, a) for a, b in both] if len(p) == len(q) else both


def middle() -> list[Pair]:
    """Those with the common letters 2, 3 and 4, one for each class."""
    return [x for x in pairs() if common(*x) == (2, 3, 4) and x == min(ways(x))]


def surplus(x: Pair, places: list[Demand]):  # a numpy array
    """What the two lists serve."""
    import numpy as np
    place = {d: i for i, d in enumerate(places)}
    v = np.zeros(len(places))
    for w in x:
        for d in demands(w):
            if d in place:
                v[place[d]] += 1
    return v


def dual(a, b, room, cap: float | None = None):  # numpy arrays
    """The program behind both numbers and weights. Without `room` the value is the least further surplus, as fractions, with
    the best mixture of the pairs, one for each row of `b`. The weights are its dual: no free word weighs more than `- room`
    or less than `room - 1`, no demand more than `cap` up to sign, and the least row weighs as much as possible, which is the
    value."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix, hstack, identity, vstack
    (n, d), m = a.shape, len(b)
    room = room * np.ones(n)
    columns, cost = [a.T, -a.T, csr_matrix(-b.T)], [-room, 1 - room, np.zeros(m)]
    if cap:
        columns += [identity(d), -identity(d)]
        cost.append(cap * np.ones(2 * d))
    cost = np.concatenate(cost)
    one = np.zeros(len(cost))
    one[2 * n:2 * n + m] = 1
    r = linprog(cost, bounds=(0, None), A_eq=vstack([hstack(columns), csr_matrix(one)]).tocsr(), b_eq=np.r_[np.zeros(d), 1],
                method="highs-ipm", options={"time_limit": 300})
    return (r.fun, r.eqlin.marginals[:-1]) if r.status == 0 else (float("nan"), None)


def rows(k: Kind, xs: list[Pair], known, most: int, absent: bool):
    """The program for a kind and some pairs. If they are absent, their words aren't free."""
    import numpy as np
    letters = "".join(str(m) for m, _ in k)
    a, b, places = program(letters, most, [k], known)
    if absent:
        free = [w for w in words(min(most + 1, 7)) if all(c in w for c in letters)]
        a = a[[i for i, w in enumerate(free) if all(w not in x for x in xs)]]
    return a, np.array([b[0] + surplus(x, places) for x in xs]), places


def least(k: Kind, xs: list[Pair], known, most: int = 6, absent: bool = False) -> float:
    """The least further surplus. Over 0 one set of weights excludes all the pairs."""
    a, b, _ = rows(k, xs, known, most, absent)
    return dual(a, b, 0.0)[0]


def check(weight: Weights, k: Kind, xs: list[Pair], known, absent: bool) -> tuple[int, int]:
    """The least weight of a free word, and by how much the demands and the lightest pair weigh more than the known words."""
    def weigh(w: str) -> int:
        return sum(weight.get(d, 0) for d in demands(w))
    out = {w for x in xs for w in x} if absent else set()
    free = [weigh(w) for w in words() if set("234") <= set(w)]
    assert all(weigh(w) <= 0 for w in words() if set("234") <= set(w) and w not in out)
    more = sum(weight.values()) - sum(map(weigh, known[k])) + min(weigh(p) + weigh(q) for p, q in xs)
    assert more > 0
    return min(free), more


def find(k: Kind, xs: list[Pair], known, absent: bool) -> Weights:
    import numpy as np
    for most in (5, 6):
        a, b, places = rows(k, xs, known, most, absent)
        value, _ = dual(a, b, 0.0)
        if not value > 1e-6:
            continue
        few = solve(a, b, 1.0, goal=value * 0.7) if most == 5 else None  # few weights, but too slow for longer words
        use = np.nonzero(abs(few[1]) > 1e-7)[0] if few else np.arange(len(places))
        a, b = a[:, use], b[:, use]
        a = a[np.nonzero(a.getnnz(axis=1))[0]]
        served = a.getnnz(axis=1)
        for scale in (125, 250, 500, 1000, 2000, 4000, 8000, 16000) if few else (8000, 16000):
            _, y = dual(a, b, np.where(served > 1, served / 2, 0) / scale, cap=2.0)
            if y is None:
                continue
            y = np.round(y * scale).astype(int)
            if (a @ y).max() <= 0 and (b @ y).min() > 0:
                return {places[i]: int(v) for i, v in zip(use, y) if v}
    raise AssertionError("no weights")


def least_old(k: Kind, known) -> float:
    """The number of step REP120: the least surplus if the lists aren't known. It excludes two lists only if it is over 2."""
    a, b, _ = program("".join(str(m) for m, _ in k), 6, [k], known)
    return dual(a, b, 0.0)[0]


def others(known, left: list[Kind]) -> None:
    """Solver only, nothing of it is proved: the other patterns, one of each two mirror images."""
    same = {w: k for k, w in known.items()}
    for k in sorted({min(k, same[flip(known[k])]) for k in left}):
        letters = tuple(m for m, _ in k)
        if letters == (2, 3, 4):
            continue
        xs = [x for x in pairs() if common(*x) == letters and (len(x[0]) != len(x[1]) or x[0] < x[1])]
        value = least(k, xs, known)
        print(f"{k}: {len(xs)} pairs, together {value:.4f}", flush=True)
        if value < 1e-6:
            bad = [x for x in xs if least(k, [x], known, 5) < 1e-6 and least(k, [x], known, 6, True) < 1e-6]
            print("  the program excludes each pair alone, apart from", *bad, flush=True)


def coded(sets: list[Weights]) -> list[str]:
    """The code that `Make.decode` of step REP120 reads, lowest digit first, with 40 digits or a bit more in a number."""
    done, n = [], ""
    for d in sorted(words())[1:]:
        for j, y in enumerate(sets):
            v = y.get((d[0], d[1:]), 0)
            if v:
                assert abs(v) < 32768
                n = f"{v + 32768:04x}{j + 1:x}" + n
        n = "0" + n
        if len(n) >= 100:
            done.append("0x1" + n)
            n = ""
    return done + ["0x1" + n]


def loads(sets: list[Weights]) -> list[str]:
    """What the demands with each first letter weigh together, a digit for each set."""
    return [hex(sum((sum(v for (m, _), v in y.items() if m == x) + 32768 * 1957) << 32 * j for j, y in enumerate(sets)))
            for x in ALL]


def stored() -> list[Weights]:
    """The code of `Make.decode`: from the lowest digit on, 0 ends a demand, and j + 1 comes before a weight of the set j."""
    text = re.search(r"def coded .*?\[(.*?)\]", DATA.read_text(), re.S)
    assert text
    places = iter(sorted(words())[1:])
    sets: list[Weights] = [{} for _ in SETS]
    d = next(places)
    for n in re.findall(r"0x1([0-9a-f]+)", text[1]):
        i = len(n)
        while i:
            i -= 1
            if n[i] == "0":
                last, d = d, next(places, "")
            else:
                sets[int(n[i], 16) - 1][(d[0], d[1:])] = int(n[i - 4:i], 16) - 32768
                i -= 4
    assert d == "" and last == "6543210"
    return sets


def main() -> None:
    good, _, left = lean_lists()
    to = numbers(good)
    known = {tuple((m, to[b]) for m, b in k): w for k, w in lines().items()}
    kinds = [k for k in left if [m for m, _ in k] == [2, 3, 4]]
    xs = middle()
    print(f"{len(kinds)} kinds and {len(xs)} pairs")
    if "--values" in sys.argv:
        for i, k in enumerate(kinds):
            one = {x: least(k, [x], known, 6, True) for x in xs}
            old = least_old(k, known)
            print(f"{k}: without lists {old:.4f}, with a pair {min(one.values()):.4f} to {max(one.values()):.4f} more")
    elif "--others" in sys.argv:
        others(known, left)
    elif "--make" in sys.argv:
        sets = [find(kinds[i], [x for x in xs if use(x)], known, j == 7) for j, (i, use) in enumerate(SETS)]
        print("coded:", *coded(sets), "loads:", *loads(sets), sep="\n")
    else:
        seen = set()
        for j, ((i, use), y) in enumerate(zip(SETS, stored())):
            mine = [x for x in xs if use(x)]
            low, more = check(y, kinds[i], mine, known, j == 7)
            seen |= {(i, x) for x in mine}
            print(f"set {j}: kind {i}, {len(mine)} pairs, {len(y)} weights, free words weigh {low} at least, {more} too much")
        assert len(seen) == len(kinds) * len(xs)
        print(f"all {len(seen)} combinations are excluded")


if __name__ == "__main__":
    main()
