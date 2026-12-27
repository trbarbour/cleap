#!/usr/bin/env python3
"""Step M135, second part: requests of `scripts/m135/asked.py` as queries that a user could write, with the commands of `Probe.lean`.

    queries.py DIR

reads DIR/*.in and writes DIR/ask-NN.lean, eight requests in each.

Each guard `c · x + k ≤ 0` is written as `left ≤ right` without a minus sign. The result is the first unknown."""
import sys
from collections.abc import Iterator
from itertools import batched
from pathlib import Path

HEAD = """import Probe
open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable
set_option maxRecDepth 100000
"""
TABLE = "guardAtom, letFree, guardsClash, freeN"
LIMITS = (200_000, 20_000, 10_000)


def side(cs: list[int], k: int) -> str:
    terms = [f"{c} * x{i}" for i, c in enumerate(cs) if c > 0]
    return " + ".join(terms + [str(max(k, 0))] * (k > 0 or not terms))


def guard(text: str) -> str:
    coefficients, k = text.split(":")
    cs, c = [int(x) for x in coefficients.split(",")], int(k)
    return f"atom!({side(cs, c)} ≤ {side([-x for x in cs], -c)})"


def query(name: str, n: int, guards: list[str], turn: int) -> Iterator[str]:
    q = "q_" + "".join(c if c.isalnum() else "_" for c in name)
    free = "; ".join(f"let x{i} : N := free" for i in range(n))
    yield f"@[logic] def {q} : N :=\n  {free}\n  " + " &> ".join([*map(guard, guards), "x0"])
    yield f"#logic_graph {q}\n#logic_neg_table {q} rules [{TABLE}]"
    asked = f"({q}.replyAny (Request.any {q}.input) (⟨0, Cleap.Bridge.defaultSchedule, 2⟩ : RunReport {q}.ctx {q}.L))"
    yield f'm135_stages "{name}" {asked}'
    for limit in LIMITS:
        commands = ("show", "find") if turn % 2 else ("find", "show")
        yield from (f'm135_time "{name}|{c}" {limit} #logic_neg_{c} {asked}' for c in commands)


TWOS = ("10^0", "10^5", *(f"10^{k}" for k in (20, 38, 60, 76, 77, 100, 153, 154, 200, 307, 308)))
STRIPS = (5, 97, 809, 907, 1009, 10007)
COUNTS = {"purse": 12, "thick": 12, "digits": 24, "crowd": 4, "circle": 4}


def chosen(out: Path) -> Iterator[str]:
    """The sample of PROTOCOL.md."""
    named = {line.split("\t")[0]: line for kind in ("twos", "strip") for line in (out / f"{kind}.in").read_text().splitlines()}
    yield from (named[f"twos:{c}"] for c in TWOS)
    yield from (f"twos:{c}\t2\t{2 * c},{-2 * c}:{c};{-2 * c},{2 * c}:{-c}" for c in (99_999, 100_001))
    yield from (named[f"strip:{d}"] for d in STRIPS)
    for kind, count in COUNTS.items():
        yield from (out / f"{kind}.in").read_text().splitlines()[:count]


def main() -> None:
    out = Path(sys.argv[1])
    for i, some in enumerate(batched(enumerate(chosen(out)), 8)):
        texts = [line for turn, text in some for name, n, guards in [text.split("\t")] for line in query(name, int(n), guards.split(";"), turn)]
        (out / f"ask-{i:02}.lean").write_text(HEAD + "\n".join(texts) + "\n")


if __name__ == "__main__":
    main()
