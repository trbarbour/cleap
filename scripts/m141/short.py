#!/usr/bin/env python3
"""Step M141: the short derivations that are recorded in the repository, as lines for Runs.lean.

    short.py OUT

All of step M23's search (1 to 15 lines), and every third of step M30's finder, most of which have one line. Each is worked out again by step M121's `lengths.py` first."""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE / "../m121"), str(HERE / "../m30")]

import cases  # noqa: E402
from lengths import Item, accepted, derivation, row, show, table, valued  # noqa: E402


def items() -> list[Item]:
    asked = {(r.name, r.value): r for r in cases.known()}
    known = {}
    for one in asked.values():
        name, value, n, rows = one.line().rstrip("\n").split("\t")
        known[name, value] = int(n), tuple(map(row, rows.split(";")))
    found = []
    for name, value, _, proof in table(HERE / "../m23/derivations.tsv"):
        n, rows_ = known[name, value]
        found.append(Item("m23", f"m23 {name} {value}", n, valued(n, rows_, value), derivation(proof)))
    m30 = [(name, value, proof) for name, value, reply, _, _, _, proof in table(HERE / "../m30/found.tsv") if reply == "excluded"]
    for name, value, proof in m30[::3]:
        n, rows_ = known[name, value]
        found.append(Item("m30", f"m30 {name} {value}", n, valued(n, rows_, value), derivation(proof)))
    return found


def main() -> int:
    xs = items()
    assert all(accepted(x) and 1 <= len(x.proof.lines) <= 15 for x in xs)
    with Path(sys.argv[1]).open("w", encoding="utf-8") as out:
        for x in xs:
            rows = ";".join(f"{','.join(map(str, cs))}:{k}" for cs, k in x.rows)
            out.write(f"{x.name}\t{x.unknowns}\t{rows}\t{show(x.proof)}\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
