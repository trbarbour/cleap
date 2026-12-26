#!/usr/bin/env python3
"""Step REP82: two lists from pairs without an order. A second reading that shares no code with Lean.

doc/TASK-LEAN-AFTER-928.md; results in doc/reports/REPORT-REP82.md. A list is a string without repetitions. The parts
of two lists are, for each letter, the sorted pair of what is left of them without it.

1. Uniqueness, all pairs of lists: with three and with four letters there are different pairs with the same parts, with
   five there are none.
2. The six-letter pairs of the note agree in all fifteen overlaps, and none of the 1,957 lists fits.
3. Seven letters, a sample with a fixed seed: from the parts alone the rule of `orient` and `glue` finds the two lists.
   The sample has many pairs that differ in one letter or in one order only.

    python3 scripts/rep82/pairs.py     a few seconds
"""
from __future__ import annotations

import random
from itertools import combinations, combinations_with_replacement, permutations
from typing import Dict, Final, List, Tuple

Pair = Tuple[str, str]
Parts = Dict[str, Pair]


def words(letters: str) -> List[str]:
    return ["".join(t) for n in range(len(letters) + 1) for t in permutations(letters, n)]


def pair(a: str, b: str) -> Pair:
    return (a, b) if a <= b else (b, a)


def parts(p: Pair, letters: str) -> Parts:
    return {m: pair(p[0].replace(m, ""), p[1].replace(m, "")) for m in letters}


def ambiguous(letters: str) -> int:
    """How many families of parts belong to more than one pair."""
    seen: Dict[Tuple[Pair, ...], int] = {}
    for p in combinations_with_replacement(words(letters), 2):
        key = tuple(parts((p[0], p[1]), letters).values())
        seen[key] = seen.get(key, 0) + 1
    return sum(n > 1 for n in seen.values())


SIX: Final[Parts] = {
    "a": ("bcdfe", "bdcef"), "b": ("acdfe", "adcef"), "c": ("abdfe", "badef"),
    "d": ("abcfe", "bacef"), "e": ("abdcf", "bacdf"), "f": ("abdce", "bacde")}


def agree(ps: Parts) -> bool:
    return all(pair(ps[i][0].replace(j, ""), ps[i][1].replace(j, "")) ==
               pair(ps[j][0].replace(i, ""), ps[j][1].replace(i, "")) for i, j in combinations(ps, 2))


def join(ps: Dict[str, str]) -> str:
    """The list with these parts: a letter is in it if some part has it, and a part with two of them orders them."""
    has = [m for m in ps if any(m in w for w in ps.values())]

    def before(x: str, y: str) -> bool:
        w = next(w for m, w in ps.items() if m not in (x, y))
        return w.index(x) < w.index(y)

    return "".join(sorted(has, key=lambda x: sum(before(y, x) for y in has if y != x)))


def solve(ps: Parts) -> Pair:
    """The two lists, from their parts. All pairs come sorted, so nothing says which list is which."""
    def on(x: str, y: str, w: str) -> str:
        return "".join(z for z in w if z in (x, y))

    clue = next(((i, x, y) for i in ps for x in ps for y in ps
                 if i not in (x, y) and on(x, y, ps[i][0]) != on(x, y, ps[i][1])), None)
    order = dict(ps)
    if clue:
        i, x, y = clue
        first = on(x, y, ps[i][0])
        others = [m for m in ps if m not in (x, y)]
        for m in others:
            order[m] = ps[m] if on(x, y, ps[m][0]) == first else ps[m][::-1]
        for m in {x, y}:
            fits = all(ps[m][k].replace(j, "") == order[j][k].replace(m, "") for j in others for k in (0, 1))
            order[m] = ps[m] if fits else ps[m][::-1]
    return join({m: p[0] for m, p in order.items()}), join({m: p[1] for m, p in order.items()})


def close(w: str, letters: str, rng: random.Random) -> str:
    """A list next to `w`: one letter more or less, or two neighbours exchanged."""
    kind = rng.randrange(2)
    if kind and len(w) > 1:
        k = rng.randrange(len(w) - 1)
        return w[:k] + w[k + 1] + w[k] + w[k + 2:]
    m = rng.choice(letters)
    if m in w:
        return w.replace(m, "")
    k = rng.randrange(len(w) + 1)
    return w[:k] + m + w[k:]


def main() -> None:
    counts = [ambiguous("abcde"[:n]) for n in (3, 4, 5)]
    assert counts[0] > 0 and counts[1] > 0 and counts[2] == 0, counts
    print(f"parts with more than one pair: {counts[0]} for three letters, {counts[1]} for four, none for five")

    assert agree(SIX) and len(words("abcdef")) == 1957
    assert not any(all(w.replace(m, "") in p for m, p in SIX.items()) for w in words("abcdef"))
    print("six letters: the pairs of the note agree, and no list fits all six")

    seven = "abcdefg"
    rng = random.Random(82)
    every = words(seven)
    total = 0
    for k in range(20000):
        a = rng.choice(every)
        b = a if k % 10 == 0 else close(a, seven, rng) if k % 2 else rng.choice(every)
        ps = parts((a, b), seven)
        assert agree(ps) and pair(*solve(ps)) == pair(a, b), (a, b, solve(ps))
        total += 1
    print(f"seven letters: {total} pairs of lists found again from their parts")


if __name__ == "__main__":
    main()
