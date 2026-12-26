#!/usr/bin/env python3
"""Step M57: checks the runs of `m57` without Lean and compares them.

    summary.py DIR

Each derivation is worked out by `scripts/m26/join.py`, and each point is put into the rows. A limit that reaches the largest bound of a request must give the
old run in every field, as `find_same` and `find_more` say, and a smaller one a halt."""
import math
import sys
from ast import literal_eval
from collections import Counter
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "m26"))
from join import derived  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

SETS = ("m33", "m45", "thousands", "scaled")
LIMITS = (16, 32, 48, 64, 128)
Row = tuple[list[int], int]


class Request(NamedTuple):
    name: str
    unknowns: int
    rows: list[Row]


class Run(NamedTuple):
    reply: str
    work: tuple[int, int, int]
    micros: int
    evidence: str

    @property
    def answered(self) -> bool:
        return self.reply != "stopped"

    @property
    def halted(self) -> bool:
        return self.evidence.startswith("long ")


class Sizes(NamedTuple):
    reply: str
    ops: int
    need: int
    made: int
    pivot_gap: int
    ratio_gap: int
    inexact: int
    guards: int
    table: int


def requests(path: Path) -> list[Request]:
    out = []
    for text in path.open():
        name, value, n, guards = text.rstrip("\n").split("\t")
        rows = [([int(c) for c in cs.split(",")], int(k)) for cs, k in (g.split(":") for g in guards.split(";"))]
        if value != "any":
            one = [int(j == 0) for j in range(int(n))]
            rows += [(one, -int(value)), ([-c for c in one], int(value))]
        out.append(Request(f"{name} {value}", int(n), rows))
    return out


checked: set[tuple[str, str]] = set()


def read(path: Path, asked: list[Request]) -> list[Run]:
    out = []
    for text, r in zip(path.open(), asked, strict=True):
        name, value, reply, rounds, pivots, facts, micros, evidence = text.rstrip("\n").split("\t")
        assert f"{name} {value}" == r.name
        assert evidence != "zero", f"{name}: a pivot on 0"
        if reply != "stopped" and (r.name, evidence) not in checked:
            if reply == "excluded":
                assert derived((r.unknowns, r.rows), evidence), f"{name}: the derivation fails"
            else:
                y = literal_eval(evidence)
                assert len(y) == r.unknowns and min(y) >= 0 and all(sum(c * x for c, x in zip(cs, y, strict=True)) + k <= 0 for cs, k in r.rows), name
            checked.add((r.name, evidence))
        out.append(Run(reply, (int(rounds), int(pivots), int(facts)), int(micros), evidence))
    return out


def read_sizes(path: Path, asked: list[Request]) -> list[tuple[Sizes, list[int]]]:
    out = []
    for text, r in zip(path.open(), asked, strict=True):
        name, value, reply, *rest = text.rstrip("\n").split("\t")
        assert f"{name} {value}" == r.name
        ops, need, made, pivot_gap, ratio_gap, inexact, guards, table, *more = map(int, rest)
        assert need >= made and pivot_gap <= 2, f"{name}: the bound is wrong"
        out.append((Sizes(reply, ops, need, made, pivot_gap, ratio_gap, inexact, guards, table), more))
    return out


def median_of(where: Path, name: str, asked: list[Request]) -> list[Run]:
    runs = [read(where / f"{name}.{k}", asked) for k in (1, 2, 3)]
    out = []
    for xs in zip(*runs, strict=True):
        assert len({x._replace(micros=0) for x in xs}) == 1, name
        out.append(xs[0]._replace(micros=sorted(x.micros for x in xs)[1]))
    return out


def spread(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {xs[len(xs) // 2]}, 95% {xs[len(xs) * 95 // 100]}, 99% {xs[len(xs) * 99 // 100]}, most {xs[-1]}, all {sum(xs)}"


def finder(where: Path, name: str) -> None:
    asked = requests(where / f"{name}.in")
    old = median_of(where, f"{name}.old", asked)
    sizes = [z for z, _ in read_sizes(where / f"{name}.sizes", asked)]
    print(f"\n== {name}: {len(asked)} requests, {sum(z.ops for z in sizes)} operations")
    busy = [z for z in sizes if z.ops]
    print("  longest in the guards:", spread([z.guards for z in sizes]))
    print("  largest bound:", spread([z.need for z in sizes]))
    print("  longest number made:", spread([z.made for z in sizes]))
    print("  longest in a table:", spread([z.table for z in sizes]))
    print("  largest bound less longest number, for a request:", dict(sorted(Counter(z.need - z.made for z in busy).items())))
    print("  the same for one pivot, at most:", max(z.pivot_gap for z in sizes), " for one comparison of ratios:", spread([z.ratio_gap for z in busy]))
    print("  divisions with a remainder:", sum(z.inexact for z in sizes))
    print(f"  old: {dict(Counter(x.reply for x in old))}; microseconds {spread([x.micros for x in old])}")
    for limit in LIMITS:
        here = median_of(where, f"{name}.{limit}", asked)
        for x, y, z, r in zip(old, here, sizes, asked, strict=True):
            assert y.halted == (z.need > limit), f"{r.name}: the wrong side of {limit}"
            assert y.halted or y._replace(micros=0) == x._replace(micros=0), f"{r.name}: another reply with {limit}"
        lost = [(x, r) for x, y, r in zip(old, here, asked, strict=True) if x.answered and not y.answered]
        print(f"  {limit}: {sum(y.halted for y in here)} halts, lost {dict(Counter(x.reply for x, _ in lost))}; microseconds {spread([y.micros for y in here])}",
              *[r.name for _, r in lost[:3]])


def long(where: Path) -> None:
    asked = requests(where / "long.in")
    free = read_sizes(where / "long.1000000", asked)
    held = read_sizes(where / "long.128", asked)
    print("\n== long: the simplex method alone, medians of 20 (most)")
    print("  n, digits: operations | longest in a table | largest bound | Hadamard for order n | table less Hadamard, most | microseconds | with 128 digits: halts, microseconds")
    for i in range(0, len(asked), 20):
        _, n, digits, _ = asked[i].name.split(" ")[0].split(":")
        part = free[i:i + 20]
        cut = held[i:i + 20]

        def mid(xs: list[int]) -> str:
            return f"{sorted(xs)[len(xs) // 2]} ({max(xs)})"

        hadamard = math.ceil(int(n) * (int(digits) + math.log2(int(n)) / 2)) + 1
        print(f"  {n}, {digits}: {mid([z.ops for z, _ in part])} | {mid([z.table for z, _ in part])} | {mid([z.need for z, _ in part])} | {hadamard} | "
              f"{max(z.table for z, _ in part) - hadamard} | {mid([t[0] for _, t in part])} | {sum(z.reply.startswith('long') for z, _ in cut)}, {mid([t[0] for _, t in cut])}")
    print("  divisions with a remainder:", sum(z.inexact for z, _ in free), " largest difference for one pivot:", max(z.pivot_gap for z, _ in free),
          " for ratios:", max(z.ratio_gap for z, _ in free))
    print("  ends:", dict(Counter(z.reply for z, _ in free)))


def main() -> None:
    where = Path(sys.argv[1])
    for name in SETS:
        finder(where, name)
    long(where)


if __name__ == "__main__":
    main()
