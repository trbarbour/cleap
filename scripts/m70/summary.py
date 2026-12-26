#!/usr/bin/env python3
"""Step M70: checks the runs of `m70` without Lean and compares the ways.

    summary.py DIR

Derivations about the original rows are worked out by `scripts/m26/join.py` and points are put into the rows. A derivation after a chain isn't checked here: Lean's type has its
check, and `finder` or a point must not contradict it."""
import sys
from ast import literal_eval
from collections import Counter
from pathlib import Path
from typing import Any, NamedTuple

from cases import load

m46: Any = load("m46", "summary")

SETS = ("known", "fresh", "wide", "m45", "thousands")
STEPS = ("2", "5", "10", "100")


class Run(NamedTuple):
    reply: str
    steps: int
    nanos: int
    who: str
    evidence: str

    @property
    def answered(self) -> bool:
        return self.reply != "stopped"


def read(path: Path) -> dict[str, dict[str, Run]]:
    out: dict[str, dict[str, Run]] = {}
    for text in path.open():
        name, way, reply, steps, nanos, who, evidence = text.rstrip("\n").split("\t")
        out.setdefault(way, {})[name] = Run(reply, int(steps), int(nanos), who, evidence)
    return out


def check(r: Any, x: Run) -> None:
    name = r.name.split(" ")[0]
    if x.reply == "point":
        y = literal_eval(x.evidence)
        assert len(y) == r.unknowns and min(y) >= 0 and all(sum(c * v for c, v in zip(cs, y, strict=True)) + k <= 0 for cs, k in r.rows), name
    elif x.reply == "excluded" and x.evidence != "chain":
        assert m46.derived((r.unknowns, r.rows), x.evidence), name


def total(xs: list[Run]) -> float:
    return sum(x.nanos for x in xs) / 1e6


def main() -> None:
    where = Path(sys.argv[1])
    for name in SETS:
        asked = m46.requests(where / f"{name}.in")
        names = [r.name.split(" ")[0] for r in asked]
        assert len(set(names)) == len(names)
        runs = [read(where / f"{name}.{k}") for k in (1, 2, 3)]
        ways: dict[str, list[Run]] = {}
        for way in runs[0]:
            here = []
            for n in names:
                xs = [r[way][n] for r in runs]
                assert len({x._replace(nanos=0) for x in xs}) == 1
                here.append(xs[0]._replace(nanos=sorted(x.nanos for x in xs)[1]))
            ways[way] = here
        for i, r in enumerate(asked):
            assert not {"excluded", "point"} <= {xs[i].reply for xs in ways.values()}, "a contradiction"
            for reply in {xs[i]._replace(nanos=0) for xs in ways.values()}:
                check(r, reply)
        for q, f in zip(ways["plain"], ways["finder"], strict=True):
            assert not q.answered or (q.reply, q.evidence, q.steps) == (f.reply, f.evidence, f.steps), "probe_first"
        print(f"\n== {name}: {len(asked)} requests")
        print("  ends of the chains:", dict(Counter(x.who for x in ways["chain"])))
        for way, xs in ways.items():
            print(f"  {way:>10}: {dict(sorted(Counter(x.reply for x in xs).items()))}, steps {sum(x.steps for x in xs)}, {total(xs):.2f} ms, "
                  f"longest {max(x.nanos for x in xs) / 1e6:.2f} ms")
        for base in ("chain", "finder"):
            old = ways[base]
            for p in STEPS:
                xs, probe = ways[f"{p}+{base}"], ways[p]
                lost = sum(o.answered and not x.answered for o, x in zip(old, xs, strict=True))
                gained = sum(x.answered and not o.answered for o, x in zip(old, xs, strict=True))
                failed = [x for x in probe if not x.answered]
                print(f"  {p}+{base}: lost {lost}, gained {gained}, saved {total(old) - total(xs):+.2f} ms of {total(old):.2f}; "
                      f"{len(failed)} searches failed, {total(failed):.2f} ms; slower by more than 0.1 ms: {sum(x.nanos > o.nanos + 100_000 for o, x in zip(old, xs, strict=True))}")
        for a, b in (("chain", "finder"), ("finder", "chain"), ("100", "finder"), ("100", "chain"), ("100", "plain")):
            only = Counter(x.reply for x, y in zip(ways[a], ways[b], strict=True) if x.answered and not y.answered)
            print(f"  answered by {a} and not by {b}: {dict(only)}", *[n for n, x, y in zip(names, ways[a], ways[b], strict=True) if x.reply == "excluded" and not y.answered][:3])


if __name__ == "__main__":
    main()
