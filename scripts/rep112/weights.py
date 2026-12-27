#!/usr/bin/env python3
"""Step REP112: the weights in Cleap/Tests/REP112Data.lean, without Lean.

Letters are fields, words are tails. The four faces of REP94's first template lack 1, 2, 3 or 4. Here only the words without
5 count. A demand is a letter m and a word u without it, and the words that give u when m is erased serve it. A table with
two lists too many has one word for each demand, and one more for each list that gives u.

    python3 scripts/rep112/weights.py          # checks the stored weights, a second
    python3 scripts/rep112/weights.py --find   # finds some again, needs scipy, some seconds

The check: a word weighs as much as the demands that it serves. No word with 1, 2, 3 and 4 weighs more than 0 or less than
-2020. The demands weigh over 2 * 2020 more than the words that are known. So two lists can't make up for the difference.

The search is a linear program: the least sum of weights, up to sign, so that no list weighs less than -1 or more than 0, and
the demands weigh over 2 more than the known words. Its solution is a list of fractions. --find leaves some room and rounds.
The stored one is another solution, from many tries with random costs. All its fractions have the denominator 2020.
"""
import re
import sys
from itertools import permutations
from pathlib import Path

ROOT = Path(__file__).parent.parent.parent
FIELDS, MISSING = "012346", "1234"


def words(letters):
    return ["".join(p) for j in range(len(letters) + 1) for p in permutations(letters, j)]


def free(w):
    return all(c in w for c in MISSING)


def template():
    """The words of REP94's first template without 5, from the tables that scripts/rep74/check.py searches for."""
    sys.path.insert(0, str(ROOT / "scripts" / "rep74"))
    sys.dont_write_bytecode = True
    import check
    tables = [frozenset(t) for t in check.normal_tables(6)]
    faces = {m: [frozenset(w.translate(str.maketrans("abcdef", "0123456".replace(m, ""))) for w in t) for t in tables]
             for m in MISSING}
    found = [set()]
    for i, m in enumerate(MISSING):
        # two faces go together if they have the same words without both missing letters
        found = [ws | f for ws in found for f in faces[m]
                 if all({w for w in ws if m not in w and c not in w} == {w for w in f if c not in w} for c in MISSING[:i])]
    assert len(found) == 1 and len(found[0]) == 973, [len(f) for f in found]
    return {w for w in found[0] if "5" not in w}


def demands(w):
    return [(m, w.replace(m, "")) for m in FIELDS]


known = template()
every = sorted({d for w in words(FIELDS) for d in demands(w)})


def check_weights(weight, least, lists):
    def weigh(w):
        return sum(weight.get(d, 0) for d in demands(w))
    of_free = [weigh(w) for w in words(FIELDS) if free(w)]
    assert least <= min(of_free) and max(of_free) <= 0
    more = sum(weight.get(d, 0) for d in every) - sum(map(weigh, known))
    print(f"{len(known)} known words, {len(of_free)} others that weigh {min(of_free)} to {max(of_free)}")
    print(f"the demands weigh {more} more than the known words, {lists} lists can balance {-least * lists}")
    assert more > -least * lists


def stored():
    text = (ROOT / "Cleap/Tests/REP112Data.lean").read_text()
    digits = re.search(r"def coded .*?\[(.*?)\]", text, re.S)[1]
    numbers = [int(row[i:i + 3], 16) - 2048 for row in re.findall(r"0x1([0-9a-f]+)", digits) for i in range(0, len(row), 3)]
    places = sorted(words(FIELDS))  # alphabetic order
    assert len(numbers) == len(places)
    return {(w[0], w[1:]): n for w, n in zip(places, numbers) if n}


def find():
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix, hstack, vstack
    others = [w for w in words(FIELDS) if free(w)]
    column = {d: i for i, d in enumerate(sorted({d for w in others for d in demands(w)}))}
    n = len(column)
    serve = lil_matrix((len(others), n))
    for row, w in enumerate(others):
        for d in demands(w):
            serve[row, column[d]] = 1
    need = np.ones(n)
    for w in known:
        for d in demands(w):
            if d in column:
                need[column[d]] -= 1
    serve, need = serve.tocsr(), lil_matrix(need).tocsr()
    left = vstack([hstack([serve, -serve]), hstack([-serve, serve]), hstack([-need, need])]).tocsr()
    scale = 10000
    room = 3 / scale  # six weights of a word, each rounded by a half at most
    right = np.r_[np.full(len(others), -room), np.full(len(others), 1 - room), -2.02]
    r = linprog(np.ones(2 * n), A_ub=left, b_ub=right, bounds=(0, None), method="highs")
    y = np.round((r.x[:n] - r.x[n:]) * scale).astype(int)
    check_weights({d: int(y[i]) for d, i in column.items()}, -scale, 2)


check_weights(stored(), -2020, 2)
if "--find" in sys.argv:
    find()
