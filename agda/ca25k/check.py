#!/usr/bin/env python3
"""Step CA25K, tried on all short searches by a model of its own (doc/trace/CA25K.md). Run by hand: python3 agda/ca25k/check.py

A search is a string with one character for each transition: '.' gives no answer, a letter gives that answer. A snapshot is one
such string. Nothing here is read from the Agda files.

1. How often two pages that differ are equal again with a larger budget.
2. Both callers of CA25K.Probing find the first difference, with no more probes than CA25K.Right says.
3. The searches of CA25K.Needed: no request tells two variants, and each variant has its request. So q (or n) probes a side are needed.
4. Not proved in Agda: with few answers, a caller that finds each place by halving needs few pages without a count too.
"""
import itertools
import sys
from collections.abc import Callable, Iterator
from typing import Final, NoReturn

Shown = tuple[str, bool]
Counted = tuple[str, bool, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca25k: {message}")


def counted(s: str, wanted: int, quota: int) -> Counted:
    """The first answers, at most `wanted`, within `quota` transitions; whether the search is over then; and the transitions."""
    found, made = "", 0
    while made < min(quota, len(s)) and len(found) < wanted:
        found += s[made].strip(".")
        made += 1
    return found, made == len(s), made


def shown(s: str, wanted: int, quota: int) -> Shown:
    return counted(s, wanted, quota)[:2]


def page(s: str, budget: int) -> Shown:
    return shown(s, budget, budget)


def first_difference(s: str, t: str, q: int) -> int | None:
    """The first budget up to q for which the transitions made so far, or whether the search is over, differ."""
    return next((b for b in range(q + 1) if (s[:b], len(s) <= b) != (t[:b], len(t) <= b)), None)


def by_pages(s: str, t: str, q: int) -> tuple[int | None, int]:
    for b in range(q + 1):
        if page(s, b) != page(t, b):
            return b, b + 1
    return None, q + 1


def by_answers(s: str, t: str, q: int) -> tuple[int | None, int]:
    for k in itertools.count(1):
        one, other = counted(s, k, q), counted(t, k, q)
        if one != other:
            return min(one[2], other[2]), k
        if len(one[0]) < k:
            return None, k
    raise AssertionError


def least(true_at: Callable[[int], bool], q: int) -> int:
    """The least budget up to q for which it holds, or q + 1. It must stay true once it is."""
    low, high = 0, q + 1
    while low < high:
        middle = (low + high) // 2
        low, high = (low, middle) if true_at(middle) else (middle + 1, high)
    return low


def by_places(s: str, t: str, q: int) -> tuple[int | None, int]:
    """Pages without a count. Each snapshot is read on its own: the place of each answer, and of the end."""
    probes = 0

    def notes(x: str) -> tuple[str, list[int], int]:
        seen: dict[int, Shown] = {}

        def look(b: int) -> Shown:
            nonlocal probes
            if b not in seen:
                probes += 1
                seen[b] = page(x, b)
            return seen[b]
        values = look(q)[0]
        places = [least(lambda b: len(look(b)[0]) >= k, q) for k in range(1, len(values) + 1)]
        return values, places, least(lambda b: look(b)[1], q)

    def string(n: tuple[str, list[int], int]) -> str:
        values, places, end = n
        text = ["."] * end                                          # an end after q is noted as q + 1 transitions
        for value, place in zip(values, places):
            text[place - 1] = value
        return "".join(text)
    return first_difference(string(notes(s)), string(notes(t)), q), probes


def strings(length: int) -> Iterator[str]:
    for n in range(length + 1):
        yield from map("".join, itertools.product(".xy", repeat=n))


LONGEST: Final = 5


def again() -> None:
    different = equal_again = once = 0
    for s, t in itertools.combinations(strings(LONGEST), 2):
        top = max(len(s), len(t))
        apart = [b for b in range(top + 1) if page(s, b) != page(t, b)]
        different += bool(apart)
        equal_again += bool(apart) and len(apart) != top + 1 - apart[0]
        once += len(apart) == 1 and apart[0] < top
    print(f"1. {different} pairs of searches with at most {LONGEST} transitions show a difference on some page; {equal_again} of them are equal again later, {once} differ at one budget only")
    if not equal_again:
        fail("no pages are equal again")


def callers() -> None:
    tried = 0
    everything = list(strings(4))
    for s, t in itertools.product(everything, repeat=2):
        for q in range(6):
            want = first_difference(s, t, q)
            answers = min(sum(c != "." for c in x[:q]) for x in (s, t))
            for name, (found, probes), most in (("by pages", by_pages(s, t, q), q + 1), ("by answers", by_answers(s, t, q), answers + 1)):
                if found != want or probes > most:
                    fail(f"{name}, {s!r} and {t!r} within {q}: {found} after {probes} probes each; expected {want}, with at most {most}")
            if by_places(s, t, q)[0] != want:
                fail(f"by places, {s!r} and {t!r} within {q}: {by_places(s, t, q)[0]}; expected {want}")
            tried += 1
    print(f"2. {tried} questions: both callers found the first difference, by pages with at most q + 1 probes of each snapshot, and by answers with at most one more than there are answers")


def needed() -> None:
    for q in range(1, 9):
        steady = (".x" * (q + 2))[:q + 2]
        variants = [steady[:i] + steady[i + 1] + steady[i] + steady[i + 2:] for i in range(q)]
        if any(first_difference(steady, v, q) is None for v in variants):
            fail(f"a variant for {q} isn't one")
        told = {(k, w): [i for i, v in enumerate(variants) if shown(v, k, w) != shown(steady, k, w)] for k in range(q + 4) for w in range(q + 4)}
        if max(map(len, told.values())) != 1 or {i for hit in told.values() for i in hit} != set(range(q)):
            fail(f"without a count, {q}: {told}")
        n, paced = q, ".x" * q + "."
        early = [".x" * i + "x." + ".x" * (n - i - 1) + "." for i in range(n)]
        told = {(k, w): [i for i, v in enumerate(early) if counted(v, k, w) != counted(paced, k, w)] for k in range(n + 3) for w in range(2 * n + 4)}
        if max(map(len, told.values())) != 1 or {i for hit in told.values() for i in hit} != set(range(n)):
            fail(f"with a count, {n}: {told}")
    print("3. for q and n from 1 to 8 every request tells at most one variant of the searches in CA25K.Needed, and every variant has a request")


def few_answers() -> None:
    print("4. transitions | answers | probes of both snapshots: by pages, by halving each place, by answers with a count")
    for q, spacing in ((1000, 500), (1000, 100), (1000, 10), (1000, 2)):
        s = ("." * (spacing - 1) + "x") * (q // spacing) + "."
        print(f"   {q} | {q // spacing} | {2 * by_pages(s, s, q)[1]} | {by_places(s, s, q)[1]} | {2 * by_answers(s, s, q)[1]}")


if __name__ == "__main__":
    again()
    callers()
    needed()
    few_answers()
