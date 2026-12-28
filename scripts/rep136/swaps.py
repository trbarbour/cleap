"""Step REP136: parts that agree and come from no words, counted without Lean.

The parts are those of `|pairs|` words, each the increasing word with one pair of neighbours turned round, less the
increasing word. For every size the program checks all overlaps and goes through all words over the fields.
"""

from __future__ import annotations

from collections import Counter
from itertools import combinations, permutations

Word = tuple[int, ...]
Pair = tuple[int, int]
Bag = Counter[Word]


def without(m: int, word: Word) -> Word:
    return tuple(x for x in word if x != m)


def turned(pair: Pair, n: int) -> Word:
    word = list(range(n))
    word[pair[0]], word[pair[1]] = word[pair[1]], word[pair[0]]
    return tuple(word)


def parts(pairs: tuple[Pair, ...], n: int) -> dict[int, Bag] | None:
    """The parts, or nothing if a field has no copy of the increasing word."""
    result: dict[int, Bag] = {}
    first = tuple(range(n))
    for m in range(n):
        bag = Counter(without(m, turned(p, n)) for p in pairs)
        if bag[without(m, first)] == 0:
            return None
        bag -= Counter([without(m, first)])
        result[m] = bag
    return result


def bad_overlaps(family: dict[int, Bag]) -> list[tuple[int, int]]:
    def rest(i: int, j: int) -> Bag:
        return Counter(without(j, w) for w in family[i].elements())
    return [(i, j) for i, j in combinations(family, 2) if rest(i, j) != rest(j, i)]


def words(n: int) -> list[Word]:
    return [w for k in range(n + 1) for w in permutations(range(n), k)]


def main() -> None:
    for n, k in [(4, 2), (6, 3), (7, 4), (8, 4), (9, 4)]:
        neighbours = [(i, i + 1) for i in range(n - 1)]
        families = [(c, f) for c in combinations(neighbours, k) if (f := parts(c, n)) is not None]
        print(f"{n} fields, {k} pairs: {len(families)} families")
        everything = words(n) if families else []
        for chosen, family in families:
            assert all(sum(bag.values()) == k - 1 for bag in family.values())
            fits = Counter(sum(without(m, w) in family[m] for m in range(n)) for w in everything)
            overlaps = n * (n - 1) // 2
            print(f"  {chosen}: {overlaps - len(bad_overlaps(family))} of {overlaps} overlaps agree;",
                  f"of {len(everything)} words {fits[n]} fit everywhere, the best fits {max(fits)} of {n} fields")
    triples = parts(((0, 1), (1, 2), (3, 4), (5, 6)), 7)
    assert triples is not None
    for m in range(7):
        print(m, *("".join(map(str, w)) for w in triples[m].elements()))
    spoilt = dict(triples)
    spoilt[0] = Counter([(2, 1, 3, 4, 5, 6), (1, 2, 4, 3, 5, 6), (1, 2, 3, 4, 5, 6)])
    print("one word of the part 0 changed, overlaps that fail:", bad_overlaps(spoilt))


if __name__ == "__main__":
    main()
