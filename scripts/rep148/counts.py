#!/usr/bin/env python3
"""Step REP148: the three extra lists that are left for the template `early`, counted without Lean.

    python3 scripts/rep148/counts.py         # the counts, from the root of the repository, some seconds
    python3 scripts/rep148/counts.py --list  # also the 13,269 choices, one on a line

It reads the weights of step REP112 from Cleap/Tests/REP112Data.lean. The 38 lists of steps REP121, REP127 and REP128 are
written here. Each choice of three is counted once, and two lists can be equal. Nothing in Lean relies on this program.
"""
import re
import sys
from collections import Counter
from itertools import combinations_with_replacement, permutations

FIELDS, COMMON = (0, 1, 2, 3, 4, 6), {1, 2, 3, 4}  # no list has the field 5
GAP = 4242
PLACES = {tuple(map(int, w)) for w in """3210 4321 5432 01435 02134 02145 02453 12435 20135 32501 34012 34501 34512 43210 45012
    45032 54321 012345 012534 102354 103254 105234 120345 123054 125034 204153 210543 304152 324150 325410 452301 453201 504132
    513240 524130 534120 541032 543210""".split()}


def weights():
    """The weight of a demand, by its field and its word. The numbers have 12 bits each, after a leading 1."""
    text = open("Cleap/Tests/REP112Data.lean").read()
    text = text[text.index("def coded"):]
    numbers = []
    for code in re.findall(r"0x([0-9a-f]+)", text[:text.index("]")]):
        bits = bin(int(code, 16))[3:]
        assert len(bits) % 12 == 0
        numbers += [int(bits[i:i + 12], 2) - 2048 for i in range(0, len(bits), 12)]
    words = sorted(w for k in range(len(FIELDS) + 1) for w in permutations(FIELDS, k))
    assert len(words) == len(numbers)
    return dict(zip(words, numbers))


def points(x, v):
    """0 for a list with the field x, 2 for one without it whose places are possible for a single list, and 1 for the others."""
    return 0 if x in v else 2 if tuple(y - (y > x) for y in v) in PLACES else 1


weight = weights()
charge = {v: -sum(weight[(m, *(x for x in v if x != m))] for m in FIELDS)
          for k in range(4, 7) for v in permutations(FIELDS, k) if COMMON <= set(v)}
most = max(charge.values())
print(f"{len(charge)} lists, with charges from {min(charge.values())} to {most}")
kept = sorted((v for v in charge if charge[v] >= GAP - 2 * most), key=lambda v: (-charge[v], v))
print(f"{len(kept)} lists with a charge of {GAP - 2 * most} or more")
points0, points6 = ({v: points(x, v) for v in kept} for x in (0, 6))
charged, left, sizes = 0, [], Counter()
for t in combinations_with_replacement(kept, 3):
    if sum(charge[v] for v in t) >= GAP:
        charged += 1
        if sum(points0[v] for v in t) >= 2 and sum(points6[v] for v in t) >= 2:
            left.append(t)
            sizes[tuple(sorted(map(len, t)))] += 1
print(f"{charged} choices of three with a charge of {GAP} or more together")
print(f"{len(left)} of them pass the check of the faces without 0 and without 6")
for lengths, count in sorted(sizes.items()):
    print("  lengths", *lengths, count)
print(f"  with two equal lists {sum(len(set(t)) == 2 for t in left)}, with three {sum(len(set(t)) == 1 for t in left)}")
if "--list" in sys.argv:
    for t in left:
        print(" ".join("".join(map(str, v)) for v in t))
