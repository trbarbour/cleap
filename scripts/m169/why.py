#!/usr/bin/env python3
"""Step M169: why a new run misses that there is no solution, on the streams of the kind `edit`. Reads DIR/streams and DIR/truth.tsv.xz, runs `m169 ends` with both orders, and asks Z3 whether the rows have a solution in fractions.

    why.py DIR    Needs `pip install z3-solver`, and `lake build m169` before."""
import multiprocessing
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import z3  # type: ignore[import-untyped]

from evidence import SETS, truths
from truth import Row, after, row

KIND = "edit"
LIMIT = "200"
WHY = {"!": "shown", "c": "all taken out, nothing shows", "r": "stops at a condition on remainders", "w": "stops at the limit of rows"}


def fractions(n: int, rows: list[Row]) -> bool:
    solver: Any = z3.SolverFor("QF_LRA")
    xs = [z3.Real(f"x{i}") for i in range(n)]
    solver.add(*(x >= 0 for x in xs), *(z3.Sum([c * x for c, x in zip(cs, xs, strict=True)]) + k <= 0 for cs, k in rows))
    said = solver.check()
    assert said != z3.unknown
    return bool(said == z3.sat)


def stream(job: tuple[str, str]) -> str:
    """`f` where there is a solution in fractions, `n` where there isn't, `.` where there is one in whole numbers."""
    text, truth = job
    _, n, start, *edits = text.split("\t")
    states = [list(map(row, start.split(";")))]
    for edit in edits:
        states.append(after(states[-1], edit))
    return "".join("." if said == "s" else "f" if fractions(int(n), rows) else "n" for rows, said in zip(states, truth, strict=True))


def ends(where: Path, name: str, order: list[str]) -> dict[str, str]:
    program = Path(__file__).parent / ".lake/build/bin/m169"
    said = subprocess.run([program, *order, "ends", where / "streams" / f"{name}.{KIND}", LIMIT], check=True, capture_output=True, text=True).stdout
    return dict(line.split("\t") for line in said.splitlines())


def main() -> None:
    where = Path(sys.argv[1])
    truth = truths(where)
    print(f"moments without a solution, kind {KIND}, limit {LIMIT}: how a new run ends, first without the first unknown, then with all")
    everything: Counter[tuple[str, str, str]] = Counter()
    with multiprocessing.Pool() as pool:
        for name in SETS:
            texts = (where / "streams" / f"{name}.{KIND}").read_text().splitlines()
            names = [t.split("\t", 1)[0] for t in texts]
            real = pool.map(stream, [(t, truth[name, KIND, s]) for t, s in zip(texts, names, strict=True)], 20)
            first, whole = ends(where, name, []), ends(where, name, ["all"])
            c: Counter[tuple[str, str, str]] = Counter()
            for s, r in zip(names, real, strict=True):
                for a, b, f in zip(first[s], whole[s], r, strict=True):
                    assert f != "." or (a, b).count("!") == 0, "no contradiction where there is a solution"
                    if f != ".":
                        c[f, a, b] += 1
            everything += c
            print(f"  {name}: " + table(c))
    print("  everything: " + table(everything))
    for f, title in (("n", "no solution in fractions either"), ("f", "a solution in fractions, none in whole numbers")):
        part = Counter({k: v for k, v in everything.items() if k[0] == f})
        print(f"\n{title}: {sum(part.values())}")
        for place, order in ((1, "without the first unknown"), (2, "all")):
            by: Counter[str] = Counter()
            for k, v in part.items():
                by[k[place]] += v
            print(f"  {order}: " + ", ".join(f"{WHY[w]} {by[w]}" for w in WHY))


def table(c: Counter[tuple[str, str, str]]) -> str:
    return f"{sum(c.values())}, shown {sum(v for k, v in c.items() if k[1] == '!')} and {sum(v for k, v in c.items() if k[2] == '!')}, in fractions there is one in {sum(v for k, v in c.items() if k[0] == 'f')}"


if __name__ == "__main__":
    main()
