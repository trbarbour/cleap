#!/usr/bin/env python3
"""Step REP47: a witness for each group of orders for four shared fields, found and checked without Lean.

    python3 scripts/rep47/groups.py

doc/TASK-LEAN-AFTER-726.md; results in doc/reports/REPORT-REP47.md. The theorems are in Cleap/Tests/REP47Groups.lean.
The interpreter for the pieces is that of scripts/rep38/orders.py, which shares no code with Lean. The program

* searches for the witness that step REP38 doesn't have: two fields a and b whose looks at three coins cost the same
  alone and as b, a, and not as a, b;
* runs the twelve witnesses in all 168 orders, those with every field included, and compares the orders in which the
  pieces differ with the group;
* finds that the groups can be met by 57 orders and by no fewer.
"""
from __future__ import annotations

import re
import sys
from itertools import combinations, permutations
from pathlib import Path
from typing import Final, Optional

ROOT: Final = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "rep38"))

from orders import FIELDS, Ask, Field, Order, Piece, See, also, hide, rename, run, swap, wait  # noqa: E402

Look = Optional[tuple[int, "Look", "Look"]]
Shape = Optional[tuple["Shape", "Shape"]]
Group = frozenset[Order]


def left(before: tuple[int, ...]) -> list[int]:
    return [i for i in FIELDS if i not in before]


def words(fields: list[int]) -> list[tuple[int, ...]]:
    return [t for n in range(len(fields) + 1) for t in permutations(fields, n)]


UNIVERSE: Final[list[Order]] = [(g, t) for k in range(5) for g in combinations(FIELDS, k) for t in words(left(g))]


def group(before: tuple[int, ...], word: tuple[int, ...], skip: Optional[int]) -> Group:
    return frozenset((g, t) for g, t in UNIVERSE if g == before and tuple(i for i in t if i != skip) == word)


def requirements() -> list[tuple[tuple[int, ...], tuple[int, ...], Optional[int]]]:
    found: list[tuple[tuple[int, ...], tuple[int, ...], Optional[int]]] = []
    for k in range(5):
        for g in combinations(FIELDS, k):
            found.append((g, (), None))
            rest = left(g)
            if len(rest) == 1:
                found.append((g, (rest[0],), None))
            else:
                found += [(g, u, m) for m in rest for u in words([i for i in rest if i != m]) if u]
    return found


# The search.

def looks(coins: tuple[int, ...]) -> list[Look]:
    """All ways to look at some of the coins, each at most once."""
    found: list[Look] = [None]
    for c in coins:
        inner = looks(tuple(d for d in coins if d != c))
        found += [(c, x, y) for x in inner for y in inner]
    return found


def shape(fields: tuple[Look, ...], known: dict[int, bool]) -> Shape:
    """The tree of the choices when the fields are asked for one after another."""
    if not fields:
        return None
    if fields[0] is None:
        return shape(fields[1:], known)
    coin, no, yes = fields[0]
    if coin in known:
        return shape((yes if known[coin] else no, *fields[1:]), known)
    return shape((no, *fields[1:]), {**known, coin: False}), shape((yes, *fields[1:]), {**known, coin: True})


def search(coins: int) -> tuple[int, int]:
    """How many pairs of fields there are, and how many classes that agree on a, on b and on b, a but not on a, b."""
    fields = looks(tuple(range(coins)))
    classes: dict[tuple[Shape, Shape, Shape], set[Shape]] = {}
    alone = [shape((f,), {}) for f in fields]
    for i, a in enumerate(fields):
        for j, b in enumerate(fields):
            classes.setdefault((alone[i], alone[j], shape((b, a), {})), set()).add(shape((a, b), {}))
    return len(fields) ** 2, sum(len(found) > 1 for found in classes.values())


# The witnesses of the Lean module, by the numbers of fields before and after the result.

def witness(before: int, after: int, skip: bool) -> tuple[list[Field], tuple[Piece, Piece]]:
    pieces: tuple[Piece, Piece]
    shows: Field = See(0, False, True)
    three = wait(0, 1, 2)
    if after == 0:
        rest: list[Field] = [wait(0)] * (4 - before)
        pieces = (False, True) if before == 4 else (Ask(before, False), False)
    elif not skip:
        rest, pieces = [shows], swap(3)
    else:
        one: Field = See(0, wait(1), wait(1, 2))
        first = See(1, wait(2), See(2, wait(3), True))
        second = See(2, wait(1), See(1, wait(3), True))
        rest = {
            (0, 1): [one, wait(0), wait(1, 2), wait(1, 2)],
            (0, 2): [wait(0, 1), See(0, first, second), wait(0), wait(0, 1, 2, 3)],
            (0, 3): [wait(0, 1), See(0, wait(1, 3, 2), wait(2, 3, 1)), also(1, also(2, See(3, False, True))), wait(0)],
            (1, 1): [one, wait(0), three],
            (1, 2): [See(0, wait(2), wait(1)), See(1, wait(2), also(2, False)), wait(0)],
            (2, 1): [shows, wait(0)],
        }[before, after]
        pieces = swap(before + after)
    for field in reversed(range(before)):
        pieces = hide(field, pieces)
    return [wait(coin) for coin in range(4 - before, 4)] + rest, pieces


def differ(fields: dict[int, Field], pieces: tuple[Piece, Piece]) -> Group:
    """The orders in which the pieces differ. A run is followed as far as it goes, choice by choice."""
    def same(order: Order, ks: tuple[bool, ...]) -> bool:
        one, two = (run(fields, piece, order, ks) for piece in pieces)
        if one is None and two is None:
            return all(same(order, (*ks, k)) for k in (False, True))
        return one == two
    return frozenset(o for o in UNIVERSE if not same(o, ()))


def main() -> None:
    needs = requirements()
    assert (len(UNIVERSE), len(needs), len({group(*r) for r in needs})) == (168, 140, 140)

    for coins in (2, 3):
        pairs, found = search(coins)
        print(f"{coins} coins: {pairs} pairs of fields, {found} classes with a difference in a, b only")
        assert (found > 0) == (coins == 3)

    # Every name where at most one field comes first. The names have no part in a run (theorem Wit.move), so one naming
    # stands for all where more fields come first and the runs are long.
    done: dict[tuple[int, int, bool], int] = {}
    for before, word, skip in needs:
        kind = (len(before), len(word), skip is not None)
        done[kind] = done.get(kind, 0) + 1
        if len(before) > 1 and done[kind] > 1:
            continue
        names = (*before, *word, *(() if skip is None else (skip,)))
        names = (*names, *(i for i in FIELDS if i not in names))
        fields, pieces = witness(*kind)
        found_ = differ({names[i]: f for i, f in enumerate(fields)}, (rename(pieces[0], names), rename(pieces[1], names)))
        assert found_ == group(before, word, skip), (before, word, skip, sorted(found_))
    for (before_, word_, skip_), count in sorted(done.items()):
        print(f"{before_} before, {word_} after{', one field anywhere' if skip_ else ''}: {count} groups, each with a witness")
    assert len(done) == 12

    # At least 57: disjoint groups. At most: the tails of the review.
    apart = [group(*r) for r in needs if r[2] is None or r[2] == left(r[0])[0]]
    assert len(apart) == 57 and sum(map(len, apart)) == len(frozenset().union(*apart))
    text = (ROOT / "doc" / "REVIEW-LEAN-AFTER-726.md").read_text(encoding="utf-8")
    table = {int(k): ["", *([] if ws == "none" else ws.split())]
             for k, ws in re.findall(r"^\| (\d) \| ([a-e ]+|none) \|$", text, re.M)}
    family = {(g, tuple(left(g)["abcd".index(x)] for x in w))
              for k in range(5) for g in combinations(FIELDS, k) for w in table[4 - k]}
    assert len(family) == 57 and all(family & group(*r) for r in needs)
    print("57 disjoint groups, and 57 orders that meet all 140")


if __name__ == "__main__":
    main()
