#!/usr/bin/env python3
"""Step REP120: the weights in Cleap/Tests/REP120Data.lean, without Lean.

    python3 scripts/rep120/weights.py            # checks the 15 stored sets with whole numbers, some seconds
    python3 scripts/rep120/weights.py --find 6   # finds weights for the kinds of the set 6 again; needs scipy
    python3 scripts/rep120/weights.py --values   # the least surplus of each kind with a linear order; needs scipy, 10 minutes

Letters are fields, words are tails. A kind says which words without 2, 3 or 4 (or 4, 5 or 6) a table has: the known ones. A
demand is a letter m and a word u without it, and the words that give u when m is erased serve it. A table with a surplus
list r has one word for each demand, and one more for each demand that r serves.

The check: a word weighs as much as the demands that it serves. No word with all three letters weighs more than 0 or less
than -s. For each of its kinds the demands weigh over 2 * s more than the known words. So two lists can't make up for it.

The search is a linear program: the least sum of surplus words, as fractions, that makes the known words and some words with
all three letters serve each demand evenly. Its dual gives the weights. --find leaves room for the rounding, and checks the
rounded weights with whole numbers. Nothing relies on the solver: if it fails, or finds nothing over 2, nothing is excluded.
"""
import re
import sys
import time
from itertools import permutations

from kinds import ALL, ROOT, Kind, flip, lean_lists, lines, numbers

Demand = tuple[str, str]
Weights = dict[Demand, int]


def words(most: int = 7) -> list[str]:
    return ["".join(p) for j in range(most + 1) for p in permutations(ALL, j)]


def demands(w: str) -> list[Demand]:
    return [(m, w.replace(m, "")) for m in ALL]


def stored() -> list[Weights]:
    """The code of `Make.decode`: from the lowest digit on, 0 ends a demand, and j + 1 comes before a weight of the set j."""
    text = (ROOT / "Cleap/Tests/REP120Data.lean").read_text()
    numbers = re.findall(r"0x1([0-9a-f]+)", re.search(r"def coded .*?\[(.*?)\]", text, re.S)[1])
    places = iter(sorted(words())[1:])  # alphabetic order, without the empty word
    sets: list[Weights] = [{} for _ in range(15)]
    d = next(places)
    for n in numbers:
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


def bounds() -> list[int]:
    text = (ROOT / "Cleap/Tests/REP120Data.lean").read_text()
    return [int(s) for s in re.search(r"def bound : List Nat := \[(.*?)\]", text)[1].split(",")]


def check(weight: Weights, s: int, kinds: list[Kind], known: dict[Kind, frozenset[str]]) -> tuple[int, int, int]:
    """The least and the greatest weight of a free word, and by how much the demands of the lightest kind weigh more."""
    missing = {tuple(str(m) for m, _ in k) for k in kinds}
    assert len(missing) == 1
    letters = missing.pop()

    def weigh(w: str) -> int:
        return sum(weight.get(d, 0) for d in demands(w))
    free = [weigh(w) for w in words() if all(m in w for m in letters)]
    more = min(sum(weight.values()) - sum(map(weigh, known[k])) for k in kinds)
    assert -s <= min(free) and max(free) <= 0 and more > 2 * s
    return min(free), max(free), more


def program(letters: str, most: int, kinds: list[Kind], known: dict[Kind, frozenset[str]]):  # numpy arrays
    """Demands with words up to `most` letters. For each free word the demands that it serves, and for each kind the demands
    less those that the known words serve."""
    import numpy as np
    from scipy.sparse import csr_matrix
    place: dict[Demand, int] = {}
    rows, columns = [], []
    free = [w for w in words(min(most + 1, 7)) if all(m in w for m in letters)]
    for i, w in enumerate(free):
        for d in demands(w):
            if len(d[1]) <= most:
                rows.append(i)
                columns.append(place.setdefault(d, len(place)))
    a = csr_matrix((np.ones(len(rows)), (rows, columns)), (len(free), len(place)))
    b = np.ones((len(kinds), len(place)))
    for i, k in enumerate(kinds):
        for w in known[k]:
            for d in demands(w):
                if d in place:
                    b[i, place[d]] -= 1
    return a, b, list(place)


def solve(a, b, cost: float, room=0.0, goal: float | None = None):
    """Weights so that no free word weighs less than -1 or more than 0, with `room` to spare. Without `goal` the least kind
    weighs as much as possible. With it all kinds weigh so much, and the sum of all weights up to sign is as small as possible."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix, hstack, vstack
    k, n = a.shape
    g = len(b)
    b = csr_matrix(b)
    level = csr_matrix(np.ones((g, 1)))
    left = vstack([hstack([a, -a, csr_matrix((k, 1))]), hstack([-a, a, csr_matrix((k, 1))]), hstack([-b, b, level])]).tocsr()
    most = (goal, goal) if goal else (None, 50)
    r = linprog(np.r_[cost * np.ones(2 * n), 0 if goal else -1], A_ub=left,
                b_ub=np.r_[-room * np.ones(k), 1 - room * np.ones(k), np.zeros(g)],
                bounds=[(0, None)] * (2 * n) + [most], method="highs-ipm", options={"time_limit": 300})
    return None if r.x is None else (r.x[-1], r.x[:n] - r.x[n:2 * n])


def find(j: int, kinds: list[Kind], known: dict[Kind, frozenset[str]]) -> None:
    import numpy as np
    start = time.time()
    letters = "".join(str(m) for m, _ in kinds[0])
    most = 5 if j < 13 else 6  # shorter words are enough for the first 13 sets
    a, b, places = program(letters, most, kinds, known)
    value, y = solve(a, b, 0.0)
    print(f"set {j}: {len(kinds)} kinds, the least value is {value:.4f}, and over 2 is needed")
    few = solve(a, b, 1.0, goal=min(2.6, 2 + (value - 2) * 0.7)) if most == 5 else None  # too slow for the last two
    use = np.nonzero(abs(few[1]) > 1e-7)[0] if few else np.arange(len(places))
    a, b = a[:, use], b[:, use]
    a = a[np.nonzero(a.getnnz(axis=1))[0]]
    served = a.getnnz(axis=1)
    for scale in (125, 250, 500, 1000, 2000, 4000, 8000, 16000, 30000) if few else (4000, 16000, 30000):
        solved = solve(a, b, 0.0, room=np.where(served > 1, served / 2, 0) / scale)
        if solved is None:
            continue
        y = np.round(solved[1] * scale).astype(int)
        s = -int((a @ y).min())
        if (a @ y).max() <= 0 and min(b @ y) > 2 * s:
            weight = {places[i]: int(v) for i, v in zip(use, y) if v}
            print(f"  {len(weight)} weights, s = {s}, checked: {check(weight, s, kinds, known)}, {time.time() - start:.0f} s")
            return
    print("  no scale is large enough: this says nothing about the kinds")


def values(known: dict[Kind, frozenset[str]], left: list[Kind]) -> None:
    from scipy.optimize import linprog
    import numpy as np
    from scipy.sparse import hstack
    same = {w: k for k, w in known.items()}
    for k in sorted(known):
        if k > same[flip(known[k])]:
            continue
        a, b, _ = program("".join(str(m) for m, _ in k), 6, [k], known)
        n = a.shape[0]
        # the words with all three letters, as many as there are, less the surplus
        r = linprog(np.r_[np.zeros(n), np.ones(n)], A_eq=hstack([a.T, -a.T]).tocsr(), b_eq=b[0], bounds=(0, None),
                    method="highs-ipm", options={"time_limit": 200})
        print(k, "left" if k in left else "excluded", r.message if r.fun is None else f"{r.fun:.4f}", flush=True)


if __name__ == "__main__":
    good, certs, left = lean_lists()
    to = numbers(good)
    known = {tuple((m, to[b]) for m, b in k): w for k, w in lines().items()}
    if "--find" in sys.argv:
        for j in map(int, sys.argv[sys.argv.index("--find") + 1:] or range(15)):
            find(j, certs[j], known)
    elif "--values" in sys.argv:
        values(known, left)
    else:
        for j, (weight, s) in enumerate(zip(stored(), bounds())):
            least, most, more = check(weight, s, certs[j], known)
            print(f"set {j}: {len(certs[j])} kinds, {len(weight)} weights, free words weigh {least} to {most}, "
                  f"the demands weigh {more} more, and two lists can balance {2 * s}")
