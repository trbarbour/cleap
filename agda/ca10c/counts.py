#!/usr/bin/env python3
"""Step CA10C: what the lookups of a chain cost, counted without any of the Agda code.

    python3 agda/ca10c/counts.py        the table of doc/reports/REPORT-CA10C.md, section 2

The words are written here from their description in the report, as text. `slow` compares them bit by bit; `count` finds the
first difference of two words by arithmetic, and is checked against `slow`.
"""
from collections.abc import Callable
from functools import cache
from typing import NamedTuple


class Count(NamedTuple):
    bindings: int
    bits: int
    ends: int


def digits(d: int) -> str:
    """The binary digits of d, the last one first, in 2d + 1 places."""
    return (bin(d)[:1:-1] if d else "").ljust(2 * d + 1, "0")[: 2 * d + 1]


def stepped(two_bits: Callable[[int], str]) -> Callable[[int], str]:
    """Each word is two bits before the one above it."""
    @cache
    def word(d: int) -> str:
        return "".join(two_bits(e) for e in range(d - 1, -1, -1)) + "0"
    return word


def mixed(d: int) -> str:
    x = (d**3 + 5 * d) % 1009
    return f"{x & 1}{x >> 1 & 1}"


FAMILIES: dict[str, Callable[[int], str]] = {
    "q": lambda d: "01" * d + "0",      # the generated query's own identifiers
    "g": stepped(lambda d: "01"),       # the same words again, as a chain
    "m": stepped(lambda d: "11" if d % 400 == 399 else "01"),
    "r": stepped(mixed),
    "p": lambda d: "01" * d + "0",      # the same words, each a list of its own
    "h": lambda d: "0" * d + "1" + "0" * d,
    "s": digits,
}


def looked_up(n: int, fuel: int) -> int:
    """How many choices are looked up: on a cut also the one that there is no fuel for."""
    return min(n, fuel + 1)


def slow(family: str, n: int, fuel: int) -> Count:
    words = [FAMILIES[family](d) for d in range(looked_up(n, fuel))]
    bindings = bits = 0
    for d, new in enumerate(words):
        for old in reversed(words[:d]):
            assert new != old
            bindings += 1
            for a, b in zip(new, old):
                if a != b:
                    break
                bits += 1
    return Count(bindings, bits, bindings)


@cache
def count(family: str, n: int, fuel: int) -> Count:
    words = [FAMILIES[family](d) for d in range(looked_up(n, fuel))]
    numbers = [(int(w[::-1], 2), len(w)) for w in words]
    bindings = bits = 0
    for d, (x, m) in enumerate(numbers):
        for y, k in numbers[:d]:
            differ = x ^ y
            bindings += 1
            bits += min(m, k, (differ & -differ).bit_length() - 1 if differ else m)
    return Count(bindings, bits, bindings)


def main() -> None:
    for family in FAMILIES:
        for n in (0, 1, 2, 3, 6, 25, 40):
            for fuel in (0, 1, n // 2, max(n - 1, 0), n, n + 9):
                assert count(family, n, fuel) == slow(family, n, fuel), (family, n, fuel)
    print("family n fuel | bindings bits ends | calls")
    for family in "qmrhs":
        for n, fuel in ((0, 0), (1, 1), (100, 100), (300, 300), (600, 0), (600, 300), (600, 600), (900, 900),
                        (1200, 1200), (1500, 750), (1500, 1500)):
            c = count(family, n, fuel)
            if family == "q":       # the closed formulae, for as many choices as are looked up
                m = looked_up(n, fuel)
                assert (2 * c.bindings, 6 * c.bits, 3 * (c.bits + c.ends)) == (m * (m - 1), m * (m - 1) * (2 * m - 1), m**3 - m)
            print(f"{family} {n} {fuel} | {c.bindings:,} {c.bits:,} {c.ends:,} | {c.bits + c.ends:,}")


if __name__ == "__main__":
    main()
