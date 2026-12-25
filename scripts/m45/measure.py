#!/usr/bin/env python3
"""Step M45: the requests of the measurement, and the check of the runs of `m45`.

    measure.py cases DIR        writes DIR/*.in
    measure.py check DIR CASES  checks each reply of DIR/*.out again and prints the counts

  known, fresh, even  the sets of step M36 (`scripts/m36/measure.py`), unchanged
  wide  300 systems with 5 to 7 unknowns and 5 to 10 guards, where the last unknown has the coefficients 0, d and -d with one d from 2 to 4 (R)

The seeds and shapes were fixed before the first run. The rows of each case are made again here, every derivation is worked out line by line by
`scripts/m26/join.py`, and every point is put into the original guards."""
import importlib.util
import re
import sys
from collections import Counter
from collections.abc import Iterator
from itertools import product
from pathlib import Path
from statistics import median
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m25"), str(HERE.parent / "m26")]
from check import draws  # noqa: E402
from join import derived  # noqa: E402

spec = importlib.util.spec_from_file_location("m36", HERE.parent / "m36/measure.py")
assert spec is not None and spec.loader is not None
m36 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m36)

Row = tuple[list[int], int]
SMALL = 6


class Request(NamedTuple):
    name: str
    unknowns: int
    guards: list[Row]


def wide() -> Iterator[Request]:
    raw = draws(45)

    def rnd(lo: int, hi: int) -> int:
        return lo + int(next(raw) - 1) % (hi - lo + 1)

    for i in range(300):
        n, m, d = rnd(5, 7), rnd(5, 10), rnd(2, 4)
        yield Request(f"R:{i}", n, [([rnd(-3, 3) for _ in range(n - 1)] + [d * rnd(-1, 1)], rnd(-6, 6)) for _ in range(m)])


def requests() -> dict[str, list[Request]]:
    old = {name: [Request(*r) for r in rs] for name, rs in m36.requests().items()}
    return {**old, "wide": list(wide())}


def total(r: Row, y: tuple[int, ...] | list[int]) -> int:
    return sum(c * x for c, x in zip(r[0], y, strict=True)) + r[1]


def case_rows(rows: list[Row], i: int, d: int, c: tuple[int, ...]) -> list[Row]:
    """The rows about the quotients in the order of step M36's needs, each divided by d and rounded up."""
    def up(cs: list[int], k: int) -> int:
        return -(-total((cs, k), c) // d)

    out: list[Row] = []
    for q in m36.needs(rows, i, d):
        if isinstance(q, m36.Pair):
            out.append(([a + b for a, b in zip(q.lower[0], q.upper[0], strict=True)], up(*q.lower) + up(*q.upper)))
        else:
            out.append((q[0], up(*q)))
    return out


class Run(NamedTuple):
    reply: str
    why: str
    every: int
    cases: int
    steps: int
    lines: int
    distinct: int
    ways: int
    letters: str
    all_steps: int
    old_letters: str
    old_steps: int
    old_lines: int


def check(r: Request, fields: list[str]) -> Run:
    i, d = int(fields[0]), int(fields[1])
    reply, evidence, cases, steps, *whole = fields[2:]
    assert all(cs[i] in (0, d, -d) for cs, _ in r.guards)
    every = d ** (r.unknowns - 1)
    lines = distinct = ways = 0
    if reply == "point":
        y = [int(t) for t in evidence.split(",")]
        assert len(y) == r.unknowns and min(y) >= 0 and all(total(g, y) <= 0 for g in r.guards), r.name
        case = tuple(x % d for j, x in enumerate(y) if j != i)
        assert int(cases) == 1 + sum(x * d ** (r.unknowns - 2 - j) for j, x in enumerate(case)), r.name
    elif reply == "excluded":
        entries = [e.split("@") for e in evidence.split(" ")]
        assert [tuple(map(int, c.split(","))) for c, _ in entries] == list(product(range(d), repeat=r.unknowns - 1)), r.name
        for c, text in entries:
            assert derived((r.unknowns - 1, case_rows(r.guards, i, d, tuple(map(int, c.split(","))))), text), (r.name, c)
        assert int(cases) == len(entries) == every
        if r.unknowns <= 4:
            assert not any(all(total(g, y) <= 0 for g in r.guards) for y in product(range(SMALL), repeat=r.unknowns)), r.name
        lines, distinct = sum(t.count(";") for _, t in entries), len({t for _, t in entries})
        ways = len({re.sub(r"=[^;]*", "", t) for _, t in entries})
    if not whole:
        return Run(reply, evidence if reply == "stopped" else "", every, int(cases), int(steps), lines, distinct, ways, "", 0, "", 0, 0)
    letters, all_steps, old_letters, old_steps, old_lines = whole
    assert len(letters) == len(old_letters) == every
    first = letters.find("p")
    assert reply == ("point" if first >= 0 else "stopped" if "s" in letters else "excluded"), (r.name, reply, letters)
    assert int(cases) == (first + 1 if first >= 0 else every), r.name
    assert not any({a, b} == {"p", "e"} for a, b in zip(letters, old_letters, strict=True)), r.name
    return Run(reply, evidence if reply == "stopped" else "", every, int(cases), int(steps), lines, distinct, ways, letters, int(all_steps), old_letters, int(old_steps), int(old_lines))


def spread(xs: list[int]) -> str:
    return f"{sum(xs)} in total, median {median(xs):g}, most {max(xs)}" if xs else "none"


def main() -> None:
    out = Path(sys.argv[2])
    if sys.argv[1] == "cases":
        for name, rs in requests().items():
            (out / f"{name}.in").write_text("".join(m36.Request(*r).line() for r in rs))
        return
    cap = int(sys.argv[3])
    for name, rs in requests().items():
        by_name = {r.name: r for r in rs}
        want = [(r.name, str(i), str(d)) for r in rs for i in range(1, r.unknowns) for d in (2, 3, 4) if all(cs[i] in (0, d, -d) for cs, _ in r.guards)]
        lines = [line.split("\t") for line in (out / f"{name}.out").read_text().splitlines()]
        assert [tuple(f[:3]) for f in lines] == want
        runs = [check(by_name[f[0]], f[1:]) for f in lines]
        full = [x for x in runs if x.letters]
        assert all((x.every <= cap) == bool(x.letters) for x in runs)
        print(f"\n== {name}: {len(runs)} searches, {dict(Counter((x.reply + ' ' + x.why).strip() for x in runs))}; with more than {cap} cases: {len(runs) - len(full)}")
        for reply in ("point", "excluded", "stopped"):
            xs = [x for x in full if x.reply == reply]
            if xs:
                print(f"  {reply}, {len(xs)} with a full list: cases looked at {spread([x.cases for x in xs])}; in the list {spread([x.every for x in xs])}")
                print(f"    steps: {spread([x.steps for x in xs])}; for the whole list {sum(x.all_steps for x in xs)}; for M36's rows {sum(x.old_steps for x in xs)}")
        ps = [x for x in full if x.reply == "point"]
        print(f"  points in the first case: {sum(x.cases == 1 for x in ps)}, in the last: {sum(x.cases == x.every for x in ps)}")
        es = [x for x in runs if x.reply == "excluded"]
        if es:
            print(f"  evidence: lines {spread([x.lines for x in es])}; different derivations {spread([x.distinct for x in es])}")
            print(f"    different apart from the constants {spread([x.ways for x in es])}; the same for all cases: {sum(x.ways == 1 for x in es)} of {len(es)}")
            print(f"    lines for M36's rows, where all are excluded too: {sum(x.old_lines for x in es if set(x.old_letters) == {'e'})} against {sum(x.lines for x in es if set(x.old_letters) == {'e'})}")
        many = [x for x in runs if not x.letters]
        if many:
            print(f"  above the limit: {dict(Counter((x.reply + ' ' + x.why).strip() for x in many))}; cases in the product {spread([x.every for x in many])}; "
                  f"points after {spread([x.cases for x in many if x.reply == 'point'])}")
        letters = Counter(zip("".join(x.letters for x in full), "".join(x.old_letters for x in full), strict=True))
        print(f"  single cases, these rows and M36's: {dict(letters)}")


if __name__ == "__main__":
    main()
