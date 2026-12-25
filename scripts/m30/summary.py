#!/usr/bin/env python3
"""Step M30: checks the runs of `m30` without Lean, and prints the counts.

    summary.py DIR [--z3] [--write]

The requests are those of `cases.py`, made again here. Each derivation is worked out line by line by `scripts/m26/join.py`, each point is put into the
rows, and what step M23 excludes must be excluded here too, or is listed. `found.tsv` beside this file has the evidence for the 1,773 known
requests; `--write` writes it. `--z3` (the package z3-solver) asks Z3 about the requests where the finder stops. That is an observation
from outside: nothing else rests on it."""
import ast
import sys
from collections import Counter
from pathlib import Path
from typing import NamedTuple

from cases import FILES, HERE, Request, files
from join import derived  # type: ignore[import-not-found,unused-ignore]

FOUND = HERE / "found.tsv"


class Run(NamedTuple):
    request: Request
    reply: str
    rounds: int
    pivots: int
    facts: int
    micros: int
    evidence: str

    def key(self) -> tuple[str, str]:
        return self.request.name, "any" if self.request.value is None else str(self.request.value)

    def line(self) -> str:
        return "\t".join([*self.key(), self.reply, str(self.rounds), str(self.pivots), str(self.facts), self.evidence]) + "\n"


def holds(request: Request, y: list[int]) -> bool:
    return len(y) == request.unknowns and min(y) >= 0 and all(sum(c * x for c, x in zip(cs, y, strict=True)) + k <= 0 for cs, k in request.rows())


def read(path: Path, requests: list[Request]) -> list[Run]:
    runs = []
    for text, request in zip(path.open(), requests, strict=True):
        name, value, reply, rounds, pivots, facts, micros, evidence = text.rstrip("\n").split("\t")
        run = Run(request, reply, int(rounds), int(pivots), int(facts), int(micros), evidence)
        assert run.key() == (name, value), text
        if reply == "excluded":
            assert derived((request.unknowns, request.rows()), evidence), f"{name}: the derivation fails"
        elif reply == "point":
            assert holds(request, ast.literal_eval(evidence)), f"{name}: the point fails"
        else:
            assert reply == "stopped", text
        runs.append(run)
    return runs


def solvable(request: Request) -> str:
    import z3  # type: ignore[import-untyped,import-not-found,unused-ignore]
    xs = [z3.Int(f"x{j}") for j in range(request.unknowns)]
    s = z3.Solver()
    s.set("timeout", 20000)
    s.add(*[y >= 0 for y in xs], *[z3.Sum([c * y for c, y in zip(cs, xs)]) + k <= 0 for cs, k in request.rows()])
    return str(s.check())


def spread(xs: list[int]) -> str:
    xs = sorted(xs)
    return f"median {xs[len(xs) // 2]}, 99% {xs[len(xs) * 99 // 100]}, most {xs[-1]}"


def report(name: str, runs: list[Run], z3: bool) -> None:
    print(f"\n== {name}: {len(runs)} requests, every derivation and every point holds")
    print("  replies:", dict(sorted(Counter(r.reply for r in runs).items())))
    out = [r for r in runs if r.reply == "excluded"]
    print("  excluded, by finished rounds:", dict(sorted(Counter(r.rounds for r in out).items())))
    print("  lines of a derivation:", spread([r.evidence.count(";") for r in out]))
    print("  simplex steps:", spread([r.pivots for r in runs]))
    print("  facts:", spread([r.facts for r in runs]))
    print("  microseconds:", spread([r.micros for r in runs]))
    left = [r for r in runs if r.reply == "stopped"]
    print("  stops:", dict(Counter(r.evidence for r in left)))
    if z3:
        said = [(solvable(r.request), r.request.name) for r in left]
        print("  of these, by Z3:", dict(Counter(s for s, _ in said)))
        print("  no solution:", " ".join(n for s, n in said if s == "unsat") or "none")


def compare(runs: list[Run]) -> None:
    m23 = {tuple(t.split("\t")[:2]) for t in (HERE / "../m23/derivations.tsv").open()}
    here = {r.key() for r in runs if r.reply == "excluded"}
    assert m23 <= {r.key() for r in runs}
    for title, keys in (("step M23 alone", m23 - here), ("this step alone", here - m23)):
        print(f"  excluded by {title}: {len(keys)} {dict(Counter(n[0] for n, _ in keys))}", " ".join(sorted(f"{n}@{v}" for n, v in keys)))
    joined = {tuple(t.split("\t")[:2]): t.split("\t")[2] for t in (HERE / "../m26/joined.tsv").open()}
    print("  set E, by step M26's list:", dict(sorted(Counter((joined[r.key()], r.reply) for r in runs if r.request.name[0] == "E").items())))


def main() -> None:
    where = Path(sys.argv[1])
    requests = files()
    for name in FILES:
        runs = read(where / f"{name}.out", requests[name])
        report(name, runs, "--z3" in sys.argv)
        if name == "known":
            compare(runs)
            if "--write" in sys.argv:
                FOUND.write_text("".join(r.line() for r in runs))
            assert FOUND.read_text() == "".join(r.line() for r in runs), "the runs differ from found.tsv"
            print("  the same as found.tsv")


if __name__ == "__main__":
    main()
