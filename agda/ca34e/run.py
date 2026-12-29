#!/usr/bin/env python3
"""Step CA34E: a model that shares nothing with the Agda proofs. Tuples are bit masks.

  run.py            compares, and prints what recorded.txt holds
  run.py check      compares, and fails if the output differs from recorded.txt

1. Blocks with hidden names and all three kinds of conditions, by enumeration of all their rows: is the set
   of shown tuples closed, and for how many pairs of blocks is the union closed?
2. All families of four closed sets of three bits, and random ones of four to six bits: is the upper limit of
   CA33E's interval the smallest triple, and is there room for the triples of a block when nothing is in all four?
3. The same question for all families of the 15 kinds of tuples, none or one each: sets that need not be closed.
"""
from __future__ import annotations

import random
import sys
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

Tuples = frozenset[int]
PAIRS = list(combinations(range(4), 2))
TRIPLES = list(combinations(range(4), 3))


def closed(s: Tuples) -> bool:
    return all(x ^ y ^ z in s for x in s for y in s for z in s)


def random_block(rng: random.Random, names: int, shown: int) -> tuple[Tuples, bool]:
    """The tuples that a random block shows, and whether it uses a reversal."""
    picked = [rng.randrange(names) for _ in range(shown)]
    says = [(rng.choice("bed"), rng.randrange(names), rng.randrange(names), rng.randrange(2)) for _ in range(rng.randrange(names + 1))]
    out = set()
    for row in product((0, 1), repeat=names):
        if all(row[x] == b if kind == "b" else (row[x] == row[y]) == (kind == "e") for kind, x, y, b in says):
            out.add(sum(row[x] << i for i, x in enumerate(picked)))
    return frozenset(out), any(kind == "d" for kind, _, _, _ in says)


class Numbers:
    """The ten shared numbers of four sets, from the sets themselves."""

    def __init__(self, sets: tuple[Tuples, ...]) -> None:
        self.pair = {p: len(sets[p[0]] & sets[p[1]]) for p in PAIRS}
        self.triple = {t: len(sets[t[0]] & sets[t[1]] & sets[t[2]]) for t in TRIPLES}
        self.all = len(sets[0] & sets[1] & sets[2] & sets[3])
        # For each member: what its triples and pairs leave of it, still with all four
        self.left = [len(sets[m]) - sum(n for p, n in self.pair.items() if m in p) + sum(n for t, n in self.triple.items() if m in t) for m in range(4)]
        self.least = min(self.triple.values())
        self.upper = min(self.least, *self.left)
        self.lower = max(0, *(sum(n for t, n in self.triple.items() if set(p) <= set(t)) - k for p, k in self.pair.items()))
        assert self.lower <= self.all <= self.upper


def flat(rng: random.Random, bits: int, size: int) -> Tuples:
    out = {rng.randrange(1 << bits)}
    for _ in range(size):
        turn = rng.randrange(1 << bits)
        out |= {v ^ turn for v in out}
    return frozenset(out)


def account(name: str, families: list[tuple[Tuples, ...]], flats: bool = True) -> str:
    lower_than_triple = no_empty = forced = nothing_shared = 0
    for sets in families:
        n = Numbers(sets)
        lower_than_triple += n.upper < n.least
        assert not flats or n.upper == n.least
        if n.least:
            no_empty += 1
            forced += n.upper == 0
            if n.all == 0:
                nothing_shared += 1
                assert not flats or all(n.left[m] >= n.triple[t] for t in TRIPLES for m in t)
    return f"{name}: {len(families)} families; upper limit below the smallest triple {lower_than_triple}; no empty triple {no_empty}, of these with 0 forced {forced}, with nothing in all four {nothing_shared}"


def main() -> None:
    rng = random.Random(34)
    out = []
    blocks = [random_block(rng, names, rng.randrange(1, 5)) for names in range(1, 8) for _ in range(300)]
    assert all(closed(s) for s, _ in blocks)
    unions = [(blocks[i][0], blocks[j][0]) for i, j in ((rng.randrange(1500, 2100), rng.randrange(1500, 2100)) for _ in range(1000))]
    out.append(f"blocks: {len(blocks)}, with a reversal {sum(r for _, r in blocks)}, with a tuple {sum(bool(s) for s, _ in blocks)}, closed {len(blocks)}")
    out.append(f"unions of two blocks: {len(unions)}, closed {sum(closed(a | b) for a, b in unions)}")
    three = [frozenset(c) for k in range(1, 9) for c in combinations(range(8), k) if closed(frozenset(c))]
    out.append(f"closed sets of three bits: {len(three)}")
    out.append(account("three bits, all", list(combinations_with_replacement(three, 4))))
    for bits in (4, 5, 6):
        out.append(account(f"{bits} bits, random", [tuple(flat(rng, bits, bits - rng.randrange(1, 3)) for _ in range(4)) for _ in range(5000)]))
    kinds = range(1, 16)
    out.append(account("any sets, none or one of each kind", [tuple(frozenset(k for k in kinds if bits >> (k - 1) & 1 and k >> m & 1) for m in range(4)) for bits in range(1 << 15)], flats=False))
    text = "\n".join(out) + "\n"
    print(text, end="")
    if sys.argv[1:] == ["check"]:
        assert text == (Path(__file__).parent / "recorded.txt").read_text(), "differs from recorded.txt"


if __name__ == "__main__":
    main()
