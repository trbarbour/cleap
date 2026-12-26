#!/usr/bin/env python3
"""Step REP45: which orders five shared fields need, computed again without Lean.

doc/TASK-LEAN-AFTER-692.md; results in doc/reports/REPORT-REP45.md. The theorems are in Cleap/Tests/REP45Five.lean.
This program shares no code with them. It computes what a client sees of each witness as a tree of choices, for all 552
orders, and compares the orders in which the two pieces differ with what the theorems say. Fields that come before the
result are hidden in the pieces themselves, not by a rule. It then counts the least families.

Fields are the numbers 0 to 4. An order is (fields before the result, fields after it).
"""
from __future__ import annotations

from itertools import combinations, permutations
from typing import Callable, Final, Mapping, NamedTuple, Sequence, Union

N: Final = 5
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
Known = Mapping[int, bool]
# What a client sees is a tree: values, or a choice and what follows. A tree is a number, the same for equal trees.
Seen = int
_numbers: Final[dict[Union[tuple[bool, ...], tuple[str, Seen, Seen]], Seen]] = {}


def leaf(values: tuple[bool, ...]) -> Seen:
    return _numbers.setdefault(values, len(_numbers))


def choice(no: Seen, yes: Seen) -> Seen:
    return _numbers.setdefault(("choice", no, yes), len(_numbers))


def look(f: Field, known: Known, go: Callable[[bool, Known], Seen]) -> Seen:
    if isinstance(f, bool):
        return go(f, known)
    if f.coin in known:
        return look(f.yes if known[f.coin] else f.no, known, go)
    return choice(look(f.no, {**known, f.coin: False}, go), look(f.yes, {**known, f.coin: True}, go))


def seen(env: Sequence[Field], piece: Piece, order: Order) -> Seen:
    def fields(left: tuple[int, ...], out: tuple[bool, ...], known: Known,
               go: Callable[[tuple[bool, ...], Known], Seen]) -> Seen:
        if not left:
            return go(out, known)
        return look(env[left[0]], known, lambda v, k: fields(left[1:], out + (v,), k, go))

    before, after = order
    done: dict[tuple[int, tuple[bool, ...], frozenset[tuple[int, bool]]], Seen] = {}

    def run(p: Piece, out: tuple[bool, ...], known: Known) -> Seen:
        """The piece and then the later fields. A part of a piece that occurs twice is run once from each state."""
        if isinstance(p, bool):
            return fields(after, out + (p,), known, lambda all_, _: leaf(all_))
        key = (id(p), out, frozenset(known.items()))
        if key not in done:
            done[key] = (look(env[p.field], known, lambda _, k: run(p.then, out, k)) if isinstance(p, Ask)
                         else choice(run(p.no, out, known), run(p.yes, out, known)))
        return done[key]

    return fields(before, (), {}, lambda out, known: run(piece, out, known))


def orders(n: int) -> list[Order]:
    """Step REP29's orders: at most one field after the result, or not all of those that are left."""
    return [(g, t) for size in range(n + 1) for g in combinations(range(n), size)
            for r in range(n - size + 1) if r <= 1 or r < n - size
            for t in permutations([i for i in range(n) if i not in g], r)]


def wait(*coins: int, end: Field = True) -> Field:
    for c in reversed(coins):
        end = See(c, end, end)
    return end


def swap(i: int) -> tuple[Piece, Piece]:
    return Ask(i, Toss(False, False)), Toss(Ask(i, False), Ask(i, False))


class Witness(NamedTuple):
    env: tuple[Field, ...]
    pieces: tuple[Piece, Piece]


def hide(hidden: int, w: Witness, n: int = N) -> Witness:
    """Put `hidden` fields before those of `w`, each with a coin of its own, and hide the pieces behind them."""
    def move(p: Piece) -> Piece:
        if isinstance(p, bool):
            return p
        if isinstance(p, Ask):
            return Ask(p.field + hidden, move(p.then))
        return Toss(move(p.no), move(p.yes))

    e, f = map(move, w.pieces)
    for i in reversed(range(hidden)):
        e, f = (Ask(i, Toss(Toss(e, e), Toss(f, f))),
                Toss(Toss(Ask(i, e), Ask(i, f)), Toss(Ask(i, e), Ask(i, f))))
    env = tuple(wait(100 + i) for i in range(hidden)) + w.env[:n - hidden]
    assert len(env) == n
    return Witness(env, (e, f))


# The witnesses, each for the fields that are left. The last one is the known field, for the pieces of `swap`.
FOUR_AFTER: Final = Witness((wait(0, 1), See(0, wait(1, 3, 2), wait(2, 3, 1)),
                             wait(0, 1, 2, end=See(3, wait(4, 5), wait(5, 4))),
                             wait(0, 1, 2, 3, end=See(4, wait(5, end=False), wait(5))), wait(0)), swap(4))
THREE_AFTER: Final = Witness((wait(0, 1), See(0, wait(1, 3, 2), wait(2, 3, 1)), wait(1, 2, end=See(3, False, True)),
                              wait(0)), swap(3))
TWO_AFTER: Final = Witness((See(0, wait(2), wait(1)), See(1, wait(2), wait(2, end=False)), wait(0)), swap(2))
ONE_AFTER: Final = Witness((See(0, False, True), wait(0)), swap(1))
LAST: Final = Witness((See(0, False, True),), swap(0))
NONE_AFTER: Final = Witness((wait(0),) * N, (Ask(0, False), False))
ALL_BEFORE: Final = Witness((), (False, True))
ONE_OR_TWO: Final = Witness((See(0, wait(1), wait(1, 2)), wait(0)) + (wait(1, 2),) * 3, swap(1))
TWO_OR_THREE: Final = Witness((wait(0, 1),
                               See(0, See(2, wait(1), See(1, wait(3), True)), See(1, wait(2), See(2, wait(3), True))),
                               wait(0), wait(0, 1, 2, 3), wait(0, 1, 2, 3)), swap(2))


def differs(w: Witness) -> set[Order]:
    return {o for o in orders(N) if seen(w.env, w.pieces[0], o) != seen(w.env, w.pieces[1], o)}


def least_families() -> tuple[int, int]:
    """The least number of orders with no field before the result and one to three after it, and in how many ways.

    A pair `a, b` settles (a, b) beside three other fields `m`. Three fields settle three such cases. So twenty orders
    are needed for the sixty cases, and twenty are enough only if no case is settled twice."""
    settles: dict[tuple[int, ...], frozenset[tuple[int, int, int]]] = {}
    for a, b in permutations(range(N), 2):
        settles[a, b] = frozenset((a, b, m) for m in range(N) if m not in (a, b))
    for x, y, z in permutations(range(N), 3):
        settles[x, y, z] = frozenset({(x, y, z), (x, z, y), (y, z, x)})
    assert all(len(cases) == 3 for cases in settles.values())
    every = frozenset(permutations(range(N), 3))
    assert frozenset().union(*settles.values()) == every
    ways = 0

    def cover(left: frozenset[tuple[int, int, int]], used: tuple[tuple[int, ...], ...]) -> None:
        nonlocal ways
        if not left:
            assert len(used) == len(every) // 3
            # `a` alone or with `m`: one of the pairs a, m and m, a must be there, since no single field is.
            ways += all((a, m) in used or (m, a) in used for a, m in combinations(range(N), 2))
            return
        fits: dict[tuple[int, int, int], list[tuple[int, ...]]] = {case: [] for case in left}
        for t, cases in settles.items():
            if cases <= left:
                for case in cases:
                    fits[case].append(t)
        for t in min(fits.values(), key=len):
            cover(left - settles[t], used + (t,))

    cover(every, ())
    return len(every) // 3, ways


def main() -> None:
    all_ = orders(N)
    assert len(all_) == len(set(all_)) == 552
    kept = [(g, t) for g, t in all_ if not t or N - len(g) <= 1 or (N - len(g) - len(t)) % 2 == 1]
    needed = [(g, t) for g, t in all_ if not t or len(g) + len(t) == N - 1 or len(g) == N - 1]
    assert len(kept) == 397 and len(needed) == 357 and set(needed) <= set(kept)

    inner = {(0, 4): FOUR_AFTER, (1, 3): THREE_AFTER, (2, 2): TWO_AFTER, (3, 1): ONE_AFTER, (4, 1): LAST,
             (5, 0): ALL_BEFORE} | {(g, 0): NONE_AFTER for g in range(N)}
    assert {(len(g), len(t)) for g, t in needed} == set(inner)
    for (g, t), w in inner.items():
        order = (tuple(range(g)), tuple(range(g, g + t)))
        assert differs(hide(g, w)) == {order}, order
    print(f"{len(inner)} witnesses differ in one of the {len(all_)} orders each")

    assert differs(ONE_OR_TWO) == {((), (0,)), ((), (0, 1)), ((), (1, 0))}
    assert differs(hide(1, ONE_OR_TWO)) == {((0,), (1,)), ((0,), (1, 2)), ((0,), (2, 1))}
    assert differs(TWO_OR_THREE) == {((), (0, 1)), ((), (0, 1, 2)), ((), (0, 2, 1)), ((), (2, 0, 1))}
    print("3 witnesses differ in the three or four orders that the criterion names")

    size, ways = least_families()
    total = len(needed) + N * (N - 1) + size
    assert total == len(kept)
    print(f"least number: {len(needed)} + {N * (N - 1)} + {size} = {total}, reached by {ways} families")


if __name__ == "__main__":
    main()
