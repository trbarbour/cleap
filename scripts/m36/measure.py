#!/usr/bin/env python3
"""Step M36: the requests of the measurement, and the check of the runs of `m36`.

    measure.py cases DIR      writes DIR/*.in
    measure.py check DIR SIDE  computes each reply of DIR/*.out again and prints the counts

  known  the systems of the 58 requests in `scripts/m25/certificates.tsv`, each once and without the requested value
  fresh  2,000 systems with 2 to 4 unknowns and 3 to 6 guards, coefficients from -3 to 3 and constants from -6 to 6 (P)
  even   2,000 of the same shape, where the coefficients of the last unknown are 0, 2 and -2 (Q)

The seeds and shapes were fixed before the first run. Each hidden number is compared with a search through all numbers that a row could still allow."""
import sys
from collections import Counter
from collections.abc import Iterator
from itertools import product
from pathlib import Path
from statistics import median
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m25"), str(HERE.parent / "m26")]
import propose  # type: ignore[import-not-found]  # noqa: E402
from check import draws  # noqa: E402

Row = tuple[list[int], int]
FILES = ("known", "fresh", "even")


class Request(NamedTuple):
    name: str
    unknowns: int
    guards: list[Row]

    def line(self) -> str:
        return f"{self.name}\t{self.unknowns}\t{';'.join(map(show, self.guards))}\n"


def show(r: Row) -> str:
    return f"{','.join(map(str, r[0]))}:{r[1]}"


def known() -> dict[str, tuple[Request, set[str]]]:
    drawn = {name: propose.draw(*recipe) for name, recipe in propose.RECIPES.items()}
    out: dict[str, tuple[Request, set[str]]] = {}
    for text in (HERE.parent / "m25/certificates.tsv").read_text().splitlines():
        name, value, kind = text.split("\t")[:3]
        letter, index = name.split(":")
        out.setdefault(name, (Request(name, *drawn[letter][int(index)]), set()))[1].add(f"{kind} {value}")
    return out


def made(letter: str, seed: int, even: bool) -> Iterator[Request]:
    raw = draws(seed)

    def rnd(lo: int, hi: int) -> int:
        return lo + int(next(raw) - 1) % (hi - lo + 1)

    for i in range(2000):
        n, m = rnd(2, 4), rnd(3, 6)
        guards = [([rnd(-3, 3) for _ in range(n)], rnd(-6, 6)) for _ in range(m)]
        if even:
            guards = [(cs[:-1] + [2 * rnd(-1, 1)], k) for cs, k in guards]
        yield Request(f"{letter}:{i}", n, guards)


def requests() -> dict[str, list[Request]]:
    return {"known": [r for r, _ in known().values()], "fresh": list(made("P", 42, False)), "even": list(made("Q", 43, True))}


def total(r: Row, y: tuple[int, ...]) -> int:
    return sum(c * x for c, x in zip(r[0], y, strict=True)) + r[1]


def least(rows: list[Row], i: int, y: tuple[int, ...]) -> str:
    """The least hidden number by search. A larger one than the largest lower bound can't help, so the search is complete."""
    rest = [(r[0][i], total((r[0][:i] + r[0][i + 1:], r[1]), y)) for r in rows]
    top = max([0, *(v for c, v in rest if c < 0)])
    return next((str(t) for t in range(top + 1) if all(c * t + v <= 0 for c, v in rest)), "-")


class Pair(NamedTuple):
    lower: Row
    upper: Row


def needs(rows: list[Row], i: int, d: int) -> list[Row | Pair]:
    free, lower, upper = ([(cs[:i] + cs[i + 1:], k) for cs, k in rows if cs[i] == c] for c in (0, -d, d))
    out: list[Row | Pair] = [*free, *upper]
    for lo in lower:
        for up in upper:
            both = [a + b for a, b in zip(lo[0], up[0], strict=True)]
            if all(c % d == 0 for c in lo[0]):
                out.append((both, -(-lo[1] // d) * d + up[1]))
            elif all(c % d == 0 for c in up[0]):
                out.append((both, lo[1] + -(-up[1] // d) * d))
            else:
                out.append(Pair(lo, up))
    return out


class Done(NamedTuple):
    rows: int
    pairs: int
    unknowns: int
    wrong: int


def check(r: Request, i: int, d: int, reply: list[str], side: int) -> Done | None:
    bad = next(((j, cs[i]) for j, (cs, _) in enumerate(r.guards) if cs[i] not in (0, d, -d)), None)
    if bad is not None:
        assert reply == ["unsupported", *map(str, bad)], (r.name, i, d, reply)
        return None
    qs = needs(r.guards, i, d)
    pairs = [q for q in qs if isinstance(q, Pair)]
    assert reply[1] == ";".join(f"p{show(q.lower)}|{show(q.upper)}" if isinstance(q, Pair) else f"r{show(q)}" for q in qs), (r.name, i, d)
    ys = list(product(range(side), repeat=r.unknowns - 1))
    found = [least(r.guards, i, y) for y in ys]
    assert reply[2] == ",".join(found), (r.name, i, d)
    weak: list[Row] = [([a + b for a, b in zip(q.lower[0], q.upper[0], strict=True)], q.lower[1] + q.upper[1]) if isinstance(q, Pair) else q for q in qs]
    wrong = sum(t == "-" and all(total(q, y) <= 0 for q in weak) for t, y in zip(found, ys, strict=True))
    odd = {j for q in pairs for j, c in enumerate(q.lower[0]) if c % d}
    return Done(len(qs) - len(pairs), len(pairs), len(odd), wrong)


def main() -> None:
    out = Path(sys.argv[2])
    if sys.argv[1] == "cases":
        for name, rs in requests().items():
            (out / f"{name}.in").write_text("".join(r.line() for r in rs))
        return
    side = int(sys.argv[3])
    replies = points = 0
    for name, rs in requests().items():
        lines = [line.split("\t") for line in (out / f"{name}.out").read_text().splitlines()]
        want = [(r, i, d) for r in rs for i in range(1, r.unknowns) for d in (1, 2, 3)]
        done: dict[int, list[Done]] = {1: [], 2: [], 3: []}
        able: dict[str, set[int]] = {r.name: set() for r in rs}
        for (r, i, d), line in zip(want, lines, strict=True):
            assert line[:3] == [r.name, str(i), str(d)]
            reply = check(r, i, d, line[3:], side)
            replies += 1
            if reply is not None:
                points += side ** (r.unknowns - 1)
                able[r.name].add(d)
                done[d].append(reply)
        print(f"{name}: {len(rs)} systems, by the divisors that take an unknown out: {dict(Counter(tuple(sorted(s)) for s in able.values()))}")
        for d, xs in done.items():
            if xs:
                hard = [x for x in xs if x.pairs]
                print(f"  divisor {d}: {len(xs)} times; needs: {sum(x.rows for x in xs)} rows, {sum(x.pairs for x in xs)} pairs, in {len(hard)} of them; "
                      f"unknowns whose remainder counts there: {dict(sorted(Counter(x.unknowns for x in hard).items()))}; "
                      f"with a point that step M29's rows would allow wrongly: {sum(x.wrong > 0 for x in xs)}; most needs {max(x.rows + x.pairs for x in xs)}, median {median(x.rows + x.pairs for x in xs):g}")
        if name == "known":
            requested = Counter((kind.split()[0], tuple(sorted(able[r.name]))) for r, kinds in known().values() for kind in kinds)
            print(f"  by request: {dict(requested)}")
    print(f"{replies} replies agree, with {points} points compared with a search")


if __name__ == "__main__":
    main()
