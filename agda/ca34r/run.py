#!/usr/bin/env python3
"""Step CA34R: a model that shares nothing with the Agda proofs. Do the tests of CA34E and CA34F ever narrow CA33E's interval for four
closed sets, and would any fourth question be saved (doc/reports/REPORT-CA34R.md)? Run by hand, and needs no Agda:

    python3 agda/ca34r/run.py          compares, and prints what recorded.txt holds
    python3 agda/ca34r/run.py check    compares, and fails if the output differs from recorded.txt

The families are those of CA34F's comparison: CA33E's 8,000 families of blocks, all closed sets of three bits, random ones of four to six
bits, and sets that need not be closed. Each number of a family is counted from its sets, also the one that all four share.
"""
import importlib.util
import random
import sys
from collections import Counter
from collections.abc import Callable, Iterable, Iterator
from itertools import combinations_with_replacement
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca34r" / "recorded.txt"

type Tuples = frozenset[int]
type Quad = tuple[Tuples, Tuples, Tuples, Tuples]


class Numbers(Protocol):
    @property
    def ones(self) -> tuple[int, ...]: ...
    @property
    def twos(self) -> tuple[int, ...]: ...
    @property
    def threes(self) -> tuple[int, ...]: ...
    def interval(self) -> tuple[int, int]: ...
    def passes(self, q: int) -> bool: ...


# CA34F's families, its account of the interval and its six products. The module is loaded by its path, so mypy can't see it there.
_spec = importlib.util.spec_from_file_location("ca34f_run", HERE / "ca34f" / "run.py")
assert _spec and _spec.loader
_f = importlib.util.module_from_spec(_spec)
sys.modules["ca34f_run"] = _f
_spec.loader.exec_module(_f)
numbers_of: Callable[[Quad], tuple[Numbers, int]] = _f.numbers_of
of_blocks: Callable[[], Iterator[Quad]] = _f.of_blocks
flats: Callable[[int], list[Tuples]] = _f.flats
drawn: Callable[[random.Random, int], Iterator[Quad]] = _f.drawn
any_sets: Callable[[], Iterator[Quad]] = _f.any_sets
PAIRS: Final[tuple[frozenset[int], ...]] = _f.PAIRS
TRIPLES: Final[tuple[frozenset[int], ...]] = _f.TRIPLES


def fail(message: str) -> NoReturn:
    sys.exit(f"ca34r: {message}")


def zero_passes(n: Numbers) -> bool:
    """If nothing is in all four and no triple is empty, a member has no fewer tuples of its own than any triple in it."""
    if min(n.threes) == 0:
        return True
    for m, size in enumerate(n.ones):
        triples = [t for i, t in zip(TRIPLES, n.threes, strict=True) if m in i]
        own = size - sum(p for i, p in zip(PAIRS, n.twos, strict=True) if m in i) + sum(triples)
        if own < max(triples):
            return False
    return True


def power_or_none(q: int) -> bool:
    return q & (q - 1) == 0


def account(name: str, families: Iterable[Quad], are_closed: bool) -> list[str]:
    amounts = Counter[str]()
    looked = dict[Numbers, tuple[int, int, list[int]]]()
    for sets in families:
        n, four = numbers_of(sets)
        if n not in looked:
            low, high = n.interval()
            looked[n] = low, high, [q for q in range(low, high + 1) if (n.passes(q) if q else zero_passes(n))]
        low, high, left = looked[n]
        amounts["families"] += 1
        amounts["asked for all four: the interval alone"] += low < high
        amounts["asked for all four: with both studies' tests"] += len(left) != 1
        amounts["the right number is ruled out"] += four not in left
        amounts["some number is taken out"] += len(left) < high - low + 1
        amounts["0 is ruled out, and the interval had it"] += low == 0 and 0 not in left
        amounts["0 is ruled out, and the interval had not"] += low > 0 and not zero_passes(n)
        if low < high:
            amounts["interval of several numbers: from 0 to the least triple"] += (low, high) == (0, min(n.threes))
            amounts["interval of several numbers: nothing in all four"] += four == 0
            amounts["interval of several numbers: the least triple in all four"] += four == high
            if are_closed and not (left[0] == low == 0 and left[-1] == high and power_or_none(high)):
                fail(f"{name}: {n}, {low} to {high}, left: {left}")
        if are_closed and (four not in left or not power_or_none(four)):
            fail(f"{name}: {n}, {four}, left: {left}")
    return [f"{name}: {what}: {amount}" for what, amount in amounts.items()]


def report() -> str:
    return "\n".join([*account("blocks of CA33E", of_blocks(), True),
                      *account("all closed sets of three bits", combinations_with_replacement(flats(3), 4), True),
                      *account("closed sets of four to six bits", drawn(random.Random(47), 60000), True),
                      *account("any sets", any_sets(), False)]) + "\n"


def main() -> None:
    text = report()
    print(text, end="")
    if sys.argv[1:] == ["check"] and text != RECORDED.read_text():
        fail(f"this isn't what {RECORDED.name} says")


if __name__ == "__main__":
    main()
