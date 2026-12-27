#!/usr/bin/env python3
"""Step M106: checks the runs of `m106` without Lean, and compares them.

    summary.py DIR

Each derivation is worked out by `scripts/m26/join.py` from the original rows, and each point is put into them."""
import sys
from ast import literal_eval
from collections import Counter
from math import gcd
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "m26")]
from join import derived  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

SETS = ("small", "modest", "factor", "large", "mixed")
WAYS = ("old", "scan", "row", "front", "wait", "divided", "both")
ALLOWANCES = (10, 100, 1000)
Row = tuple[list[int], int]


class Request(NamedTuple):
    name: str
    unknowns: int
    rows: list[Row]


class Run(NamedTuple):
    reply: str
    work: tuple[int, int, int]
    divisors: int
    micros: int
    evidence: str

    @property
    def answered(self) -> bool:
        return self.reply != "stopped"


def requests(path: Path) -> list[Request]:
    out = []
    for text in path.open():
        name, n, guards = text.rstrip("\n").split("\t")
        out.append(Request(name, int(n), [([int(c) for c in cs.split(",")], int(k)) for cs, k in (g.split(":") for g in guards.split(";"))]))
    return out


checked: set[tuple[str, str]] = set()


def read(path: Path, asked: list[Request], allowance: int) -> list[Run]:
    out = []
    for text, r in zip(path.open(), asked, strict=True):
        name, reply, rounds, pivots, facts, divisors, micros, evidence = text.rstrip("\n").split("\t")
        assert name == r.name and int(divisors) <= allowance
        if reply != "stopped" and (name, evidence) not in checked:
            if reply == "excluded":
                assert derived((r.unknowns, r.rows), evidence), f"{name}: the derivation fails"
            else:
                y = literal_eval(evidence)
                assert len(y) == r.unknowns and min(y) >= 0 and all(sum(c * x for c, x in zip(cs, y, strict=True)) + k <= 0 for cs, k in r.rows), name
            checked.add((name, evidence))
        out.append(Run(reply, (int(rounds), int(pivots), int(facts)), int(divisors), int(micros), evidence))
    return out


def median_of(where: Path, file: str, asked: list[Request], allowance: int) -> list[Run]:
    out = []
    for xs in zip(*(read(where / f"{file}.{k}", asked, allowance) for k in (1, 2, 3)), strict=True):
        assert len({x._replace(micros=0) for x in xs}) == 1, file
        out.append(xs[0]._replace(micros=sorted(x.micros for x in xs)[1]))
    return out


def at(xs: list[int], percent: int) -> int:
    return sorted(xs)[min(len(xs) - 1, len(xs) * percent // 100)]


def main() -> None:
    where = Path(sys.argv[1])
    totals: Counter[tuple[int, str]] = Counter()
    for name in SETS:
        asked = requests(where / f"{name}.in")
        shared = sum(any(gcd(*cs) > 1 for cs, _ in r.rows) for r in asked)
        print(f"\n== {name}: {len(asked)} requests, {shared} with a row that has a common divisor")
        for allowance in ALLOWANCES:
            runs = {way: median_of(where, f"{name}.{way}.{allowance}", asked, allowance) for way in WAYS}
            for xs in zip(*runs.values(), strict=True):
                assert not {"excluded", "point"} <= {x.reply for x in xs}, "a contradiction"
            base = runs["scan"]
            print(f"  allowance {allowance}")
            for way, here in runs.items():
                replies = Counter(x.reply for x in here)
                totals[allowance, way] += len(here) - replies["stopped"]
                lost = [(r.name, x.reply) for r, x, y in zip(asked, base, here, strict=True) if x.answered and not y.answered]
                gained = Counter(y.reply for x, y in zip(base, here, strict=True) if y.answered and not x.answered)
                micros, tried = [x.micros for x in here], [x.divisors for x in here]
                print(f"    {way:8} excluded {replies['excluded']}, point {replies['point']}, lost {dict(Counter(x for _, x in lost))}, gained {dict(gained)}; "
                      f"divisors {sum(tried)}, median {at(tried, 50)}, 95% {at(tried, 95)}; steps {sum(x.work[1] for x in here)}; "
                      f"µs {sum(micros)}, median {at(micros, 50)}, 95% {at(micros, 95)}, 99% {at(micros, 99)}, most {max(micros)}", *(n for n, _ in lost[:3]))
    print("\n== answers in all sets")
    for allowance in ALLOWANCES:
        print(f"  allowance {allowance}:", ", ".join(f"{way} {totals[allowance, way]}" for way in WAYS))
    print("\n== the family, allowance 1000")
    asked = requests(where / "family.in")
    for way in WAYS:
        here = median_of(where, f"family.{way}.1000", asked, 1000)
        stops = [f"{r.name} ({x.evidence})" for r, x in zip(asked, here, strict=True) if not x.answered]
        print(f"  {way:8} divisors at most {max(x.divisors for x in here)}, most µs {max(x.micros for x in here)}; stopped: {', '.join(stops) or 'none'}")


if __name__ == "__main__":
    main()
