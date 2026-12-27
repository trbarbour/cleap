#!/usr/bin/env python3
"""Step REP94: how many six-field faces of one set of tails for seven fields are tight together? Without Lean.

Every tight table for six fields is tried as a face, under all 720 names of its fields. Two faces go together if they have the
same tails without both missing fields. No table is left out for any other reason. The tables come from scripts/rep74/check.py,
which searches for them. By a renaming the first face is a normal table, without the field g.
"""
import sys
from collections import defaultdict
from itertools import combinations, permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent / "rep74"))
sys.dont_write_bytecode = True
import check  # noqa: E402

ALL, FIRST = "abcdefg", "abcdef"
tables = [frozenset(t) for t in check.normal_tables(6)]


def without(table, letter):
    """The tails that don't have the letter."""
    return frozenset(w for w in table if letter not in w)


def renamed(table, letters):
    names = str.maketrans(FIRST, "".join(letters))
    return frozenset(w.translate(names) for w in table)


# faces[m]: the tight faces without m, by their tails without g
faces = {m: defaultdict(list) for m in FIRST}
for m in FIRST:
    for p in permutations(ALL.replace(m, "")):
        for t in tables:
            face = renamed(t, p)
            faces[m][without(face, "g")].append(face)


def more(choice, m):
    """The choices with one more face, without m."""
    for face in faces[m][without(choice["g"], m)]:
        if all(without(face, x) == without(other, m) for x, other in choice.items()):
            yield {**choice, m: face}


def kind(choice):
    """The tails with the fields named in the order of their pairs, and the places of the missing fields in that order. Two
    choices have the same kind if and only if a renaming of all fields makes them equal."""
    tails = frozenset().union(*choice.values())
    first = {x: sum(x + y in tails for y in ALL if y != x) for x in ALL}
    order = sorted(ALL, key=lambda x: -first[x])
    assert sorted(first.values()) == list(range(7))
    return renamed_all(tails, order), "".join(sorted(str(order.index(m) + 1) for m in choice))


def renamed_all(tails, order):
    names = str.maketrans("".join(order), ALL)
    return frozenset(w.translate(names) for w in tails)


level = {(): [{"g": t} for t in tables]}
print("faces 1: choices", len(tables))
last = []
for size in range(1, 7):
    level = {ms: found for ms in combinations(FIRST, size)
             if (found := [d for c in level.get(ms[:-1], []) for d in more(c, ms[-1])])}
    count = sum(map(len, level.values()))
    print(f"faces {size + 1}: choices {count}, sets of missing fields {len(level)}")
    if not count:
        break
    last = [c for found in level.values() for c in found]

kinds = defaultdict(int)
for c in last:
    kinds[kind(c)] += 1
for (tails, places), n in sorted(kinds.items(), key=lambda k: k[0][1]):
    print(f"kind: {len(tails)} tails, missing places {places}, choices {n}")
(a, _), (b, _) = kinds
back = frozenset(w.translate(str.maketrans(ALL, ALL[::-1]))[::-1] for w in a)
print("the kinds are each other backwards:", back == b)
