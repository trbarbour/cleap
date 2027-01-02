#!/usr/bin/env python3
"""Step CA38C: a separate model of how many new answers by depth the chain needs (doc/reports/REPORT-CA38C.md). It only compares lists of values.
Run by hand:  python3 agda/ca38c/model.py  prints what agda/ca38c/recorded.txt holds."""
from collections import Counter
from collections.abc import Iterator
from itertools import product
from typing import Final

Said = tuple[str, str, str]                              # for x, y and z: the answers by depth, 'y', 'n' or '?'
Row = tuple[int, int, int]
KINDS: Final = ("none works", "no new answer", "one", "two", "three", "MORE")


def left(said: str, top: int) -> tuple[int, ...]:
    """What the answers leave of a draw up to `top`, from the largest number down. Nobody asks "is it 0?"."""
    got: list[int] = []
    for depth in range(top):
        if said[depth] != "n":
            got.append(top - depth)
        if said[depth] == "y":
            return tuple(got)
    return (*got, 0)


def rows(said: Said, b: int) -> tuple[Row, ...]:
    return tuple((x, y, z) for x in left(said[0], b) for y in left(said[1], x) for z in left(said[2], y))


def one_each(old: str) -> Iterator[tuple[int, str]]:
    """No new answer to this draw, or one"""
    yield 0, old
    for depth in range(len(old)):
        for a in "ny":
            yield 1, old[:depth] + a + old[depth + 1:]


def count(b: int) -> tuple[list[str], list[str]]:
    words = ["".join(w) for w in product("?ny", repeat=b)]
    every: list[Said] = [(x, y, z) for x in words for y in words for z in words]
    full = {said: rows(said, b) for said in every}
    says: dict[tuple[Row, ...], list[Said]] = {}
    for said, got in full.items():
        says.setdefault(got, []).append(said)
    lines, first = [], []
    for draw in range(3):
        found = Counter[str]()
        for old in every:
            new = [list(one_each(old[i])) for i in range(3)]
            for v in range(b + 1):
                wanted = tuple(r for r in full[old] if r[draw] != v)
                # New answers can replace old ones, but no question is open again.
                able = any(all(g != "?" or o == "?" for gs, os in zip(g_all, old, strict=True) for g, o in zip(gs, os, strict=True)) for g_all in says.get(wanted, ()))
                sizes = [n + m + k for (n, x), (m, y), (k, z) in product(*new) if full[x, y, z] == wanted] if able else []
                kind = "none works" if not able else "MORE" if not sizes else KINDS[1 + min(sizes)]
                found[kind] += 1
                if kind == "three" and not first:
                    first.append(f"  first case of three, x up to {b}: old answers {old}, {'xyz'[draw]} isn't {v}")
        lines.append(f"  x up to {b}, {'xyz'[draw]}: " + ", ".join(f"{found[kind]:,} {kind}" for kind in KINDS))
    return lines, first


if __name__ == "__main__":
    print("All old answers to all three draws, all v up to the bound. The number of new answers, at most one to each draw.")
    print("MORE would be requests that some list says, but none with one answer to a draw.")
    for bound in (1, 2, 3):
        print(*(line for part in count(bound) for line in part), sep="\n")
