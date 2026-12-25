#!/usr/bin/env python3
"""Step M23: checks what `m23` wrote, with exact arithmetic of its own, and counts it.

    summary.py DIR            counts from DIR/value.out and DIR/any.out
    summary.py DIR --freeze   and writes derivations.tsv: for each request with a derivation one that needs the least rounding"""
import itertools
import re
import sys
from collections import Counter
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
MODES = ["never", "input", "every"]
NAMED = [("A:10830", "0"), ("A:645", "3"), ("A:1895", "3"), ("A:8533", "0"), ("A:9648", "0"), ("A:13958", "0"), ("A:17996", "0"),
         ("A:18624", "0"), ("A:15036", "3"), ("C:4679", "3")]
Row = tuple[list[int], int]


def system(text: str, value: str) -> list[Row]:
    """The guards as the generator printed them, and the two rows of the equation: the first unknown is at most and at least the value."""
    rows = [([int(c) for c in cs.split(",")], int(k)) for cs, k in re.findall(r"\(\[([^\]]*)\], (-?\d+)\)", text)]
    if value != "any":
        one = [1] + [0] * (len(rows[0][0]) - 1)
        rows += [(one, -int(value)), ([-c for c in one], int(value))]
    return rows


def follows(text: str, given: list[Row]) -> bool:
    """Whether each line of a derivation follows, and its end can't hold."""
    n = len(given[0][0])
    lines: list[Row] = []

    def source(s: str) -> Row:
        i = int(s[1:])
        if s[0] == "u":
            assert i < n
            return [-1 if j == i else 0 for j in range(n)], 0
        return (given if s[0] == "r" else lines)[i]

    *steps, end = text.split(";")
    for step in steps:
        how, says = step.split("=")
        cs, k = says.split(":")
        if how[0] == "/":
            d, s = re.fullmatch(r"/(\d+)([rlu]\d+)", how).groups()
            d, (co, c) = int(d), source(s)
            assert d > 0 and all(x % d == 0 for x in co)
            row = [x // d for x in co], -(-c // d)
        else:
            parts = [(int(m), source(s)) for m, s in re.findall(r"(-?\d+)([rlu]\d+)", how)]
            assert all(m >= 0 for m, _ in parts)
            row = [sum(m * r[0][j] for m, r in parts) for j in range(n)], sum(m * r[1] for m, r in parts)
        if row != ([int(x) for x in cs.split(",")], int(k)):
            return False
        lines.append(row)
    co, k = source(end[1:])
    return min(co) >= 0 and k > 0


def point(rows: list[Row], value: int, most: int = 255) -> list[int] | None:
    """Natural numbers that satisfy the rows, with the value first: the others but the last up to `most`, in growing boxes, and any last one."""
    n = len(rows[0][0])
    size = 1
    while size <= most + 1:
        for middle in itertools.product(range(size), repeat=n - 2):
            front = (value, *middle)
            low, high = 0, None
            for co, k in rows:
                rest, c = sum(a * x for a, x in zip(co, front)) + k, co[-1]
                if c == 0 and rest > 0:
                    break
                if c > 0:
                    high = min(-rest // c, high) if high is not None else -rest // c
                elif c < 0:
                    low = max(low, -(-rest // -c))
            else:
                if high is None or low <= high:
                    return [*front, low]
        size *= 4
    return None


def main() -> None:
    where = Path(sys.argv[1])
    found = [line.rstrip("\n").split("\t") for f in ("value.out", "any.out") for line in (where / f).open()]
    best: dict[tuple[str, str], list[str]] = {}
    for f in found:
        name, value, mode, order, end, _, _, ok, _, _, text, _, rows = f
        assert (end == "found") == (ok == "accepted"), f
        if end == "found":
            assert follows(text, system(rows, value)), f
            if order == ("given" if value != "any" else "fewest"):
                old = best.get((name, value))
                if old is None or MODES.index(mode) < MODES.index(old[2]):
                    best[name, value] = f
    print("every derivation follows, in Lean and here")
    group = {"value": lambda f: f[1] != "any", "any, A-C": lambda f: f[1] == "any" and f[0][0] != "E", "any, E": lambda f: f[0][0] == "E"}
    for title, of in group.items():
        for order in ("given", "fewest"):
            for mode in MODES:
                ends = Counter(f[4] for f in found if of(f) and f[3] == order and f[2] == mode)
                if ends:
                    print(title, order, mode, dict(ends), sep="\t")
        for order in ("given", "fewest"):
            hits = [{f[0] + " " + f[1] for f in found if of(f) and f[3] == order and f[2] == mode and f[4] == "found"} for mode in MODES]
            if hits[0]:
                print(title, order, "lost by rounding", sorted(hits[0] - hits[1] | hits[1] - hits[2]), sep="\t")
        for mode in MODES:
            chosen = [f for f in best.values() if of(f) and f[2] == mode]
            if chosen:
                sizes = [list(map(int, f[6].split("/"))) for f in chosen]
                told = "  ".join(f"{t} {median(x):g}/{max(x)}" for t, x in zip(("lines", "divisions", "depth", "shared", "number"), zip(*sizes)))
                print(title, f"least rounding: {mode}", len(chosen), "median/most:", told, f"guards only {sum(f[8] == 'true' for f in chosen)}", sep="\t")
    for key in NAMED:
        print(*best[key][:4], best[key][6], best[key][10], sep="\t")
    print("derived rows needed:", [" ".join(k) for k, f in best.items() if f[2] == "every" and k[1] != "any"])
    left = [f for f in found if f[1] != "any" and f[2] == "every" and f[4] != "found"]
    points = [(f, point(system(f[12], f[1]), int(f[1]))) for f in left]
    assert all(max(sum(c * x for c, x in zip(co, y)) + k for co, k in system(f[12], f[1])) <= 0 for f, y in points if y)
    print(f"values left open: {len(left)}, with numbers that satisfy the rows: {sum(y is not None for _, y in points)}, largest number",
          max(max(y) for _, y in points if y))
    if "--freeze" in sys.argv:
        with (HERE / "derivations.tsv").open("w") as out:
            for (name, value), f in best.items():
                print(name, value, f[2], f[10], sep="\t", file=out)


if __name__ == "__main__":
    main()
