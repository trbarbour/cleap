#!/usr/bin/env python3
"""Step M46: checks the runs of `m46` without Lean, compares them, and runs the family `2c·a = 2c·b + c`, one process for each request.

    summary.py DIR

Each derivation is worked out by `scripts/m26/join.py`, and each point is put into the rows. The run with an allowance of 10⁹ must be the old one in every field,
as `find_enough` proves, and an allowance as large as the need of a request too."""
import os
import resource
import subprocess
import sys
import time
from ast import literal_eval
from collections import Counter
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "m26"))
from join import derived  # type: ignore[import-not-found,unused-ignore]  # noqa: E402

SETS = ("m33", "m45", "parts", "thousands", "scaled")
ALLOWANCES = (0, 100, 1000, 10000)
WAYS = ("old", *map(str, ALLOWANCES))
PROGRAM = HERE / ".lake/build/bin/m46"
GIGABYTE = 1 << 30
Row = tuple[list[int], int]


class Request(NamedTuple):
    name: str
    unknowns: int
    rows: list[Row]


class Run(NamedTuple):
    reply: str
    work: tuple[int, int, int]
    divisors: int | None
    micros: int
    evidence: str

    @property
    def answered(self) -> bool:
        return self.reply != "stopped"

    @property
    def result(self) -> tuple[str, tuple[int, int, int], str]:
        return self.reply, self.work, self.evidence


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
        name, value, reply, rounds, pivots, facts, divisors, micros, evidence = text.rstrip("\n").split("\t")
        assert f"{name} {value}" == r.name
        if reply != "stopped" and (r.name, evidence) not in checked:
            if reply == "excluded":
                assert derived((r.unknowns, r.rows), evidence), f"{name}: the derivation fails"
            else:
                y = literal_eval(evidence)
                assert len(y) == r.unknowns and min(y) >= 0 and all(sum(c * x for c, x in zip(cs, y, strict=True)) + k <= 0 for cs, k in r.rows), name
            checked.add((r.name, evidence))
        out.append(Run(reply, (int(rounds), int(pivots), int(facts)), None if divisors == "-" else int(divisors), int(micros), evidence))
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


def limits() -> None:
    resource.setrlimit(resource.RLIMIT_AS, (4 * GIGABYTE, 4 * GIGABYTE))
    resource.setrlimit(resource.RLIMIT_CPU, (60, 60))


def family(where: Path) -> None:
    print("\n== one process each, at most 4 GB and 60 seconds")
    jobs = [(f"family-{10 ** e}", way) for e in range(7) for way in ("old", "10000") if way != "old" or e <= 4] + [("giant", "10000")]
    for name, way in jobs:
        asked = requests(where / f"{name}.in")
        path = where / f"{name}.{way}"
        with path.open("w") as f:
            start = time.monotonic()
            p = subprocess.Popen([PROGRAM, where / f"{name}.in", way], stdout=f,
                                 preexec_fn=limits)
            _, status, usage = os.wait4(p.pid, 0)
            wall = time.monotonic() - start
        p.returncode = os.waitstatus_to_exitcode(status)
        if p.returncode != 0:
            print(f"  {name}, {way}: ended with {p.returncode} after {wall:.2f} s, {usage.ru_maxrss // 1024} MB")
            continue
        x, = read(path, asked)
        print(f"  {name}, {way}: {x.reply} {x.evidence if not x.answered else ''} work {x.work}, divisors {x.divisors}, {x.micros} µs, whole process {wall:.2f} s, "
              f"{usage.ru_maxrss // 1024} MB")


def main() -> None:
    where = Path(sys.argv[1])
    for name in SETS:
        asked = requests(where / f"{name}.in")
        runs = {way: median_of(where, f"{name}.{way}", asked) for way in WAYS}
        need = read(where / f"{name}.need", asked)
        old = runs["old"]
        assert all(a.result == b.result for a, b in zip(old, need, strict=True)), f"{name}: an allowance that suffices changes something"
        print(f"\n== {name}: {len(asked)} requests")
        print("  divisors that the old finder tries:", spread([x.divisors or 0 for x in need]))
        for way in WAYS:
            here = runs[way]
            print(f"  {way}: {dict(Counter(x.reply for x in here))}, stops {dict(Counter(' '.join(w for w in x.evidence.split() if '/' not in w) for x in here if not x.answered))}")
            print("    microseconds:", spread([x.micros for x in here]))
            if way == "old":
                continue
            print("    divisors:", spread([x.divisors or 0 for x in here]))
            assert not any({x.reply, y.reply} == {"excluded", "point"} for x, y in zip(old, here, strict=True)), "a contradiction"
            for x, y, z, r in zip(old, here, need, asked, strict=True):
                enough = (z.divisors or 0) <= int(way)
                assert not enough or (x.result == y.result and y.divisors == z.divisors), f"{r.name}: another result"
                assert enough == (y.divisors == z.divisors and "short" not in y.evidence) or y.answered, f"{r.name}: the wrong reason"
            pairs = list(zip(old, here, asked, strict=True))
            lost = [r.name for x, y, r in pairs if x.answered and not y.answered]
            print(f"    lost {len(lost)} ({dict(Counter(x.reply for x, y, _ in pairs if x.answered and not y.answered))}), "
                  f"gained {sum(y.answered and not x.answered for x, y, _ in pairs)}, "
                  f"other evidence {sum(x.answered and y.answered and x.evidence != y.evidence for x, y, _ in pairs)}, "
                  f"missed a divisor {sum((z.divisors or 0) > int(way) for z in need)}", *lost[:5])
        sizes = [[int(t) for t in s.rstrip("\n").split("\t")[3:]] for s in (where / f"{name}.sizes").open()]
        assert len(sizes) == len(asked)
        for i, title in enumerate(("bits in the tables", "bits in the facts", "largest coefficient of the guards", "largest coefficient of the facts")):
            print(f"  {title}, allowance 10000:", spread([z[i] for z in sizes]))
        print("  requests where a derived fact has a larger coefficient than each guard:", sum(z[3] > z[2] for z in sizes))
    family(where)


if __name__ == "__main__":
    main()
