#!/usr/bin/env python3
"""Step CA37C: a separate model of new answers by depth on the chain (doc/reports/REPORT-CA37C.md). It only compares lists of values.
Run by hand:  python3 agda/ca37c/model.py  prints what agda/ca37c/recorded.txt holds."""
from collections.abc import Iterator, Sequence
from functools import cache
from itertools import combinations, product
from typing import Final

Question = tuple[int, int]                               # the draw (0, 1, 2) and the depth
Answers = tuple[tuple[Question, str], ...]               # 'y' or 'n'; the first answer to a question counts
Row = tuple[int, int, int]


def answer(said: Answers, asked: Question) -> str:
    return next((a for q, a in said if q == asked), "?")


@cache
def left(said: Answers, draw: int, top: int) -> tuple[int, ...]:
    """What the answers leave of a draw up to `top`, from the largest number down. Nobody asks "is it 0?"."""
    got: list[int] = []
    for depth in range(top):
        a = answer(said, (draw, depth))
        if a != "n":
            got.append(top - depth)
        if a == "y":
            return tuple(got)
    return (*got, 0)


@cache
def rows(said: Answers, b: int) -> tuple[Row, ...]:
    return tuple((x, y, z) for x in left(said, 0, b) for y in left(said, 1, x) for z in left(said, 2, y))


def bounds(said: Answers, draw: int, b: int) -> Sequence[int]:
    match draw:
        case 0: return (b,)
        case 1: return left(said, 0, b)
        case _: return [y for x in left(said, 0, b) for y in left(said, 1, x)]


def every_answer(b: int) -> list[tuple[Question, str]]:
    return [((draw, depth), a) for depth in range(b) for draw in range(3) for a in "ny"]


def small() -> Iterator[Answers]:
    """CA36C's 73 lists: at most two answers about x and y at the depths 0 and 1"""
    singles = [((draw, depth), a) for draw in (0, 1) for depth in (0, 1) for a in "yn"]
    yield ()
    yield from ((a,) for a in singles)
    yield from product(singles, repeat=2)


def needs(b: int) -> list[str]:
    out = []
    new = every_answer(b)
    everything = [tuple(((i // b, i % b), a) for i, a in enumerate(q) if a != "?") for q in product("?ny", repeat=3 * b)]
    for draw in range(3):
        count = {"one": 0, "elsewhere": 0, "two": 0, "more": 0, "no list": 0}
        for old in small():
            full = rows(old, b)
            for t in range(3 * b + 1):
                shown = [(x, y) for x, y, z in full if x + y + z == t]
                assert len(set(shown)) == len(shown), "a row comes twice"
            for v in range(4):
                wanted = tuple(r for r in full if r[draw] != v)
                def says(q: Answers) -> bool: return rows(q + old, b) == wanted
                singles = [(((draw, depth), a),) for depth in range(b + 1) for a in "ny"]
                if any(all(tuple(u for u in left(old, draw, m) if u != v) == left(q + old, draw, m) for m in bounds(old, draw, b)) for q in singles):
                    count["one"] += 1
                    assert any(says(q) for q in singles)
                elif any(says((p,)) for p in new):
                    count["elsewhere"] += 1
                elif any(says(q) for q in product(new, repeat=2)):
                    count["two"] += 1
                elif any(says(q) for q in everything):
                    count["more"] += 1
                else:
                    count["no list"] += 1
        out.append(f"  {'xyz'[draw]}: " + ", ".join(f"{n} {name}" for name, n in count.items()))
    return out


def one_draw(b: int) -> str:
    """All old answers to one draw, all sets of bounds up to b, all v. The new answers may be anything."""
    asked = [(0, depth) for depth in range(b)]
    everything: list[Answers] = [tuple((q, a) for q, a in zip(asked, given, strict=True) if a != "?") for given in product("?ny", repeat=b)]
    requests = by_one = 0
    for old in everything:
        single = [old] + [((q, a), *old) for q in asked for a in "ny"]
        for v in range(b + 1):
            want = [tuple(u for u in left(old, 0, m) if u != v) for m in range(b + 1)]
            one, many = ({frozenset(m for m in range(b + 1) if left(said, 0, m) == want[m]) for said in lists} for lists in (single, [g + old for g in everything]))
            for size in range(1, b + 2):
                for s in map(frozenset, combinations(range(b + 1), size)):
                    requests += 1
                    able = any(s <= good for good in one)
                    by_one += able
                    assert able or not any(s <= good for good in many), (old, v, s)
    return f"  bounds up to {b}: {requests:,} requests, {by_one:,} by one answer, none that needs more"


BOUND: Final = 2

if __name__ == "__main__":
    print("73 lists of old answers, x up to 2, v from 0 to 3: how many new answers the rows without v need")
    print("  one: CA36C's; elsewhere: one, to another draw; two; more: any number; no list: none at all")
    print(*needs(BOUND), sep="\n")
    print("no row (x, y) comes twice for a target\n")
    print("new answers to one draw only, for every set of branches")
    print(*(one_draw(b) for b in (1, 2, 3, 4)), sep="\n")
