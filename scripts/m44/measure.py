#!/usr/bin/env python3
"""Step M44: the requests of the measurement, and the check of the runs of `m44`.

    measure.py cases DIR       writes DIR/*.in
    measure.py check DIR SIDE  computes each reply of DIR/*.out again and prints the counts

  known  the systems of the 58 requests in `scripts/m25/certificates.tsv`, each once and without the requested value
  fresh  2,000 systems with 2 to 4 unknowns and 3 to 6 guards, coefficients from -3 to 3 and constants from -6 to 6 (R)
  wide   2,000 of the same shape with coefficients from -9 to 9 and constants from -40 to 40 (S)

The seeds, the shapes and what is counted were fixed before the first run. Each hidden number is compared with a search on the original guards through all
numbers that could be the least."""
import sys
from collections import Counter
from collections.abc import Iterator
from itertools import product
from math import lcm
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m25"), str(HERE.parent / "m26")]
import propose  # type: ignore[import-not-found]  # noqa: E402
from check import draws  # noqa: E402

Row = tuple[list[int], int]
FILES = ("known", "fresh", "wide")


class Request(NamedTuple):
    name: str
    unknowns: int
    guards: list[Row]

    def line(self) -> str:
        return f"{self.name}\t{self.unknowns}\t{';'.join(map(show, self.guards))}\n"


class Pair(NamedTuple):
    lower: Row
    upper: Row


def show(r: Row) -> str:
    return f"{','.join(map(str, r[0]))}:{r[1]}"


def known() -> dict[str, tuple[Request, list[str]]]:
    """Each system, with the kinds of the requests for it."""
    drawn = {name: propose.draw(*recipe) for name, recipe in propose.RECIPES.items()}
    out: dict[str, tuple[Request, list[str]]] = {}
    for text in (HERE.parent / "m25/certificates.tsv").read_text().splitlines():
        name, _, kind = text.split("\t")[:3]
        letter, index = name.split(":")
        out.setdefault(name, (Request(name, *drawn[letter][int(index)]), []))[1].append(kind)
    return out


def made(letter: str, seed: int, c: int, k: int) -> Iterator[Request]:
    raw = draws(seed)

    def rnd(lo: int, hi: int) -> int:
        return lo + int(next(raw) - 1) % (hi - lo + 1)

    for i in range(2000):
        n, m = rnd(2, 4), rnd(3, 6)
        yield Request(f"{letter}:{i}", n, [([rnd(-c, c) for _ in range(n)], rnd(-k, k)) for _ in range(m)])


def requests() -> dict[str, list[Request]]:
    return {"known": [r for r, _ in known().values()], "fresh": list(made("R", 44, 3, 6)), "wide": list(made("S", 45, 9, 40))}


def total(r: Row, y: tuple[int, ...]) -> int:
    return sum(c * x for c, x in zip(r[0], y, strict=True)) + r[1]


def least(rows: list[Row], i: int, y: tuple[int, ...]) -> str:
    """The least hidden number by search on the original guards. The largest lower bound, rounded up, is the last candidate for the least one."""
    rest = [(r[0][i], total((r[0][:i] + r[0][i + 1:], r[1]), y)) for r in rows]
    top = max([0, *(-(-v // -c) for c, v in rest if c < 0)])
    return next((str(t) for t in range(top + 1) if all(c * t + v <= 0 for c, v in rest)), "-")


def needs(rows: list[Row], i: int) -> tuple[int, list[Row | Pair]]:
    d = lcm(*(abs(cs[i]) for cs, _ in rows if cs[i]))
    parts: dict[int, list[Row]] = {0: [], -1: [], 1: []}
    for cs, k in rows:
        f = d // abs(cs[i]) if cs[i] else 1
        parts[(cs[i] > 0) - (cs[i] < 0)].append(([f * c for c in cs[:i] + cs[i + 1:]], f * k))
    out: list[Row | Pair] = [*parts[0], *parts[1]]
    for lo in parts[-1]:
        for up in parts[1]:
            both = [a + b for a, b in zip(lo[0], up[0], strict=True)]
            if all(c % d == 0 for c in lo[0]):
                out.append((both, -(-lo[1] // d) * d + up[1]))
            elif all(c % d == 0 for c in up[0]):
                out.append((both, lo[1] + -(-up[1] // d) * d))
            else:
                out.append(Pair(lo, up))
    return d, out


class Taken(NamedTuple):
    magnitude: int
    uniform: bool
    both: bool
    rows: int
    pairs: int
    before: int
    after: int
    cases: int


def size(rows: list[Row]) -> int:
    """The largest coefficient or constant, without its sign."""
    return max((abs(x) for cs, k in rows for x in [*cs, k]), default=0)


def check(r: Request, i: int, line: list[str], side: int) -> Taken:
    d, qs = needs(r.guards, i)
    pairs = [q for q in qs if isinstance(q, Pair)]
    text = ";".join(f"p{show(q.lower)}|{show(q.upper)}" if isinstance(q, Pair) else f"r{show(q)}" for q in qs)
    found = [least(r.guards, i, y) for y in product(range(side), repeat=r.unknowns - 1)]
    assert line == [r.name, str(i), str(d), text, ",".join(found)], (r.name, i, line)
    after = size([row for q in qs for row in ([q.lower, q.upper] if isinstance(q, Pair) else [q])])
    odd = {j for q in pairs for j, c in enumerate(q.lower[0]) if c % d}
    both = any(cs[i] < 0 for cs, _ in r.guards) and any(cs[i] > 0 for cs, _ in r.guards)
    return Taken(d, len({abs(cs[i]) for cs, _ in r.guards} - {0}) <= 1, both, len(qs) - len(pairs), len(pairs), size(r.guards), after, d ** len(odd))


def spread(xs: list[int]) -> str:
    ys = sorted(xs)
    return f"median {ys[len(ys) // 2]}, 95% {ys[len(ys) * 95 // 100]}, most {ys[-1]}"


def show_all(title: str, xs: list[Taken]) -> None:
    if not xs:
        return
    print(f"  {title}: {len(xs)} columns; only rows are left in {sum(x.pairs == 0 for x in xs)}, bounded on one side only {sum(not x.both for x in xs)}")
    print(f"    magnitude: {spread([x.magnitude for x in xs])}; {dict(sorted(Counter(x.magnitude for x in xs).items())) if len({x.magnitude for x in xs}) < 12 else ''}")
    print(f"    largest number before: {spread([x.before for x in xs])}; after: {spread([x.after for x in xs])}")
    print(f"    needs: {spread([x.rows + x.pairs for x in xs])}; cases of remainders: {spread([x.cases for x in xs])}")


def main() -> None:
    out = Path(sys.argv[2])
    if sys.argv[1] == "cases":
        for name, rs in requests().items():
            (out / f"{name}.in").write_text("".join(r.line() for r in rs))
        return
    side = int(sys.argv[3])
    replies = points = 0
    for name, rs in requests().items():
        lines = iter((out / f"{name}.out").read_text().splitlines())
        taken = {r.name: [check(r, i, next(lines).split("\t"), side) for i in range(1, r.unknowns)] for r in rs}
        assert next(lines, None) is None
        replies += sum(map(len, taken.values()))
        points += sum((r.unknowns - 1) * side ** (r.unknowns - 1) for r in rs)
        print(f"{name}: {len(rs)} systems, {sum(any(x.uniform for x in xs) for xs in taken.values())} of them with a column of one magnitude")
        show_all("one magnitude already", [x for xs in taken.values() for x in xs if x.uniform])
        show_all("mixed", [x for xs in taken.values() for x in xs if not x.uniform])
        if name == "known":
            for kind in ("unbounded", "box"):
                of = [taken[r.name] for r, kinds in known().values() for k in kinds if k == kind]
                hard = [xs for xs in of if not any(x.uniform for x in xs)]
                print(f"  requests, {kind}: {len(of)}, without a column of one magnitude {len(hard)}")
                show_all("the best column of each of these, by cases", [min(xs, key=lambda x: (x.cases, x.after)) for xs in hard])
    print(f"{replies} replies agree, with {points} points compared with a search")


if __name__ == "__main__":
    main()
