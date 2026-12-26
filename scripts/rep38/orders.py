#!/usr/bin/env python3
"""Step REP38: which orders four shared fields need, computed again without Lean.

doc/TASK-LEAN-AFTER-654.md; results in doc/reports/REPORT-REP38.md. The theorems are in Cleap/Tests/REP38Four.lean.
This program shares no code with them. It runs each witness for every list of alternatives up to a length at which
every run ends, for every naming of the four fields, and compares the orders in which the two pieces differ with what
the theorems say. It then finds the least families by going through all choices that the witnesses leave open.

Fields are the numbers 0 to 3. An order is (fields before the result, fields after it).
"""
from __future__ import annotations

from itertools import combinations, permutations, product
from typing import Final, NamedTuple, Optional, Union

Order = tuple[tuple[int, ...], tuple[int, ...]]


class See(NamedTuple):
    """A look at a coin of the environment."""
    coin: int
    no: "Field"
    yes: "Field"


class Ask(NamedTuple):
    """A piece that asks for a field and ignores its value."""
    field: int
    then: "Piece"


class Toss(NamedTuple):
    """A piece that tosses a coin of its own."""
    no: "Piece"
    yes: "Piece"


Field = Union[bool, See]
Piece = Union[bool, Ask, Toss]
Run = Optional[tuple[tuple[bool, ...], int]]

FIELDS: Final = range(4)


def also(coin: int, field: Field) -> Field:
    return See(coin, field, field)


def wait(*coins: int) -> Field:
    field: Field = True
    for coin in reversed(coins):
        field = also(coin, field)
    return field


def run(fields: dict[int, Field], piece: Piece, order: Order, alternatives: tuple[bool, ...]) -> Run:
    """The bits that the client sees with the number of alternatives left, or None if the list ends first."""
    known: dict[int, bool] = {}
    seen: list[bool] = []
    at = 0

    def read(field: Field) -> Optional[bool]:
        nonlocal at
        while isinstance(field, See):
            if field.coin not in known:
                if at == len(alternatives):
                    return None
                known[field.coin] = alternatives[at]
                at += 1
            field = field.yes if known[field.coin] else field.no
        return field

    def result(piece: Piece) -> Optional[bool]:
        nonlocal at
        while not isinstance(piece, bool):
            if isinstance(piece, Ask):
                if read(fields[piece.field]) is None:
                    return None
                piece = piece.then
            else:
                if at == len(alternatives):
                    return None
                piece = piece.yes if alternatives[at] else piece.no
                at += 1
        return piece

    before, after = order
    for step in (*before, None, *after):
        value = result(piece) if step is None else read(fields[step])
        if value is None:
            return None
        seen.append(value)
    return tuple(seen), len(alternatives) - at


def orders(n: int = 4) -> list[Order]:
    """The orders of step REP29: after the result at most one field, or not all that are left."""
    return [(before, after) for k in range(n + 1) for before in combinations(range(n), k)
            for m in range(n - k + 1) if m <= 1 or m < n - k
            for after in permutations([i for i in range(n) if i not in before], m)]


def chosen(n: int) -> list[Order]:
    """Every second length, from one less than what is left; and the result with nothing after it."""
    return [(g, t) for g, t in orders(n) if not t or n - len(g) <= 1 or (n - len(g) - len(t)) % 2 == 1]


def differ(fields: dict[int, Field], one: Piece, two: Piece, bound: int) -> set[Order]:
    lists = [ks for n in range(bound + 1) for ks in product((False, True), repeat=n)]
    for piece in (one, two):
        for order in orders():
            assert all(run(fields, piece, order, ks) is not None for ks in lists if len(ks) == bound), "bound too low"
    return {o for o in orders() if any(run(fields, one, o, ks) != run(fields, two, o, ks) for ks in lists)}


def swap(field: int) -> tuple[Piece, Piece]:
    """Ask for the field and toss, or toss and ask for the field."""
    return Ask(field, Toss(False, False)), Toss(Ask(field, False), Ask(field, False))


def hide(field: int, pieces: tuple[Piece, Piece]) -> tuple[Piece, Piece]:
    """Only those who ask for the field before the result see a difference."""
    one, two = pieces
    inner = Toss(Ask(field, one), Ask(field, two))
    return Ask(field, Toss(Toss(one, one), Toss(two, two))), Toss(inner, inner)


def witness(before: int, after: int) -> tuple[list[Field], tuple[Piece, Piece]]:
    """The witness of Cleap/Tests/REP38Four.lean for so many fields before and after the result."""
    own = range(4 - before, 4)
    shows: Field = See(0, False, True)
    pieces: tuple[Piece, Piece]
    if after == 0:
        rest: list[Field] = [wait(0)] * (4 - before)
        pieces = (False, True) if before == 4 else (Ask(before, False), False)
    else:
        rest = {
            3: [also(0, wait(1)), See(0, also(1, also(3, wait(2))), also(2, also(3, wait(1)))),
                also(1, also(2, See(3, False, True))), wait(0)],
            2: [See(0, wait(2), wait(1)), See(1, wait(2), also(2, False)), wait(0)],
            1: [shows, wait(0)][:4 - before],
        }[after]
        pieces = swap(3)
    for field in reversed(range(before)):
        pieces = hide(field, pieces)
    return [wait(coin) for coin in own] + rest, pieces


def rename(piece: Piece, names: tuple[int, ...]) -> Piece:
    if isinstance(piece, Ask):
        return Ask(names[piece.field], rename(piece.then, names))
    if isinstance(piece, Toss):
        return Toss(rename(piece.no, names), rename(piece.yes, names))
    return piece


def main() -> None:
    all_orders = orders()
    fewer = [(g, t) for g, t in all_orders if len(t) != 1 or 4 - len(g) <= 2]
    assert [len(orders(n)) for n in (1, 2, 3, 4)] == [3, 8, 26, 108]
    assert [len(chosen(n)) for n in (1, 2, 3, 4)] == [3, 8, 23, 84]
    assert len(fewer) == 92
    needed = [(g, t) for g, t in chosen(4) if g or len(t) != 1]
    assert len(needed) == 80

    # Each of the 80 is the one order in which its witness differs. The runs with many hidden fields are long, so there
    # one naming stands for all: the names of the fields have no part in a run (theorem Wit.move).
    for before, after in sorted({(len(g), len(t)) for g, t in needed}):
        fields, pieces = witness(before, after)
        targets = [(g, t) for g, t in needed if (len(g), len(t)) == (before, after)]
        bound = {0: 6, 1: 7, 2: 9, 3: 11, 4: 12}[before]
        for g, t in targets if before <= 1 else targets[:1]:
            names = (*g, *t, *(i for i in FIELDS if i not in g + t))
            found = differ({names[i]: f for i, f in enumerate(fields)}, rename(pieces[0], names),
                           rename(pieces[1], names), bound)
            assert found == {(g, t)}, (g, t, found)
        print(f"{before} before and {after} after the result: {len(targets)} orders, each needed")

    # The result and then a, alone or with m.
    clauses: list[set[Order]] = []
    for a, m in permutations(FIELDS, 2):
        k, l = (i for i in FIELDS if i not in (a, m))
        both = wait(1, 2)
        fields = {a: See(0, wait(1), both), m: wait(0), k: both, l: both}
        clause = {((), (a,)), ((), (a, m)), ((), (m, a))}
        assert differ(fields, *swap(m), 5) == clause
        clauses.append(clause)

    # All families: the 80, and any part of the other 16 that meets the twelve clauses.
    open_orders = [((), t) for m in (1, 2) for t in permutations(FIELDS, m)]
    sizes: dict[tuple[int, bool], int] = {}
    for part in range(1 << len(open_orders)):
        family = {o for i, o in enumerate(open_orders) if part >> i & 1}
        if all(family & clause for clause in clauses):
            key = (80 + len(family), not any(len(t) == 1 for _, t in family))
            sizes[key] = sizes.get(key, 0) + 1
    least = min(size for size, _ in sizes)
    least_fewer = min(size for size, pairs_only in sizes if pairs_only)
    print(f"least size {least}: {sum(n for (s, _), n in sizes.items() if s == least)} family")
    print(f"least size among the 92 orders of REP32 {least_fewer}: {sizes[least_fewer, True]} families")
    assert (least, sizes[least, False], least_fewer, sizes[least_fewer, True]) == (84, 1, 86, 64)
    print("all as proved")


if __name__ == "__main__":
    main()
