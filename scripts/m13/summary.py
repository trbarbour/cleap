#!/usr/bin/env python3
"""Step M13: the counts of doc/reports/REPORT-M13.md from the output of `run.sh`. Usage: summary.py DIR SET..."""
import sys
from collections import Counter
from pathlib import Path


def rows(where: Path, name: str, what: str) -> list[list[str]]:
    return [line.rstrip("\n").split("\t") for line in (where / f"{name}.{what}").open()]


def tree(text: str) -> str:
    """The kind of an outcome of a search with sums."""
    assert "WRONG" not in text, text
    if not text.startswith("no"):
        return text.split()[0]
    return "no, one sum" if text.startswith("no 1 nodes") else "no, by cases"


def show(title: str, counts: Counter) -> None:
    print(f"  {title}")
    for key, k in sorted(counts.items(), key=str):
        print(f"    {k:6}  {' | '.join(map(str, key))}")


def main() -> None:
    where, names = Path(sys.argv[1]), sys.argv[2:]
    for name in names:
        base = rows(where, name, "base")
        tables: Counter = Counter()
        root: dict[str, bool] = {}
        for system, _, same, clash, why, pairs, elim, p, f, *_ in base:
            assert same == "true", f"{system}: another reading of the guards, or an earlier outcome changed"
            assert p.split("/")[2] == f.split("/")[2] == "0", f"{system}: the two checks of a sum differ"
            if clash == "open":
                tables[why, pairs, elim] += 1
                root[system] = pairs != "open" or elim != "open"
                assert (pairs == "open") == (p.split("/")[1] == "0"), f"{system}: accepted proposal and table differ"
                assert (elim == "open") == (f.split("/")[1] == "0"), f"{system}: accepted proposal and table differ"
        print(f"{name}: {len(base)} systems, {len(root)} left open by guardsClash; no earlier outcome changed")
        show("why open | with freeN | with freeN by elimination", tables)
        sums: Counter = Counter()
        for system, _, why, _, _, _, pair, _, _, _, elim, *_ in rows(where, name, "sums"):
            sums["a sum at the root" if root[system] else "left by both", tree(pair), tree(elim)] += 1
        show("the root | cases with sums by pairs | by elimination", sums)
        values: Counter = Counter()
        for _, _, read, pair, elim, _ in rows(where, name, "values"):
            values[read, tree(pair), tree(elim)] += 1
        show("requested values that all tables leave open: equation | by pairs | by elimination", values)
        cycle: Counter = Counter()
        ms = [0, 0]
        for _, _, old, new, same, t, u, *_ in rows(where, name, "cycle"):
            cycle[old, new, "the same" if same == "true" else "another"] += 1
            ms[0] += int(t)
            ms[1] += int(u)
        show("trials | with a cycle looked for first | outcome", cycle)
        print(f"    in all {ms[0] // 1000} ms, and {ms[1] // 1000} ms")


main()
