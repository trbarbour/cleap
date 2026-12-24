#!/usr/bin/env python3
"""Step M14: the counts of doc/reports/REPORT-M14.md from the output of `run.sh`. Usage: summary.py DIR"""
import sys
from collections import Counter
from pathlib import Path

SETS = "ABCE"
SIZES = {"A": 20000, "B": 20000, "C": 10000, "E": 10000}
LIMITS = [100, 200, 500, 1000, 2000, 5000, 10000, 20000]


def rows(where: Path, name: str, what: str) -> list[list[str]]:
    lines = [line.rstrip("\n").split("\t") for line in (where / f"{name}.{what}").open()]
    assert len(lines) == SIZES[name], f"{name}.{what} has {len(lines)} lines"
    return lines


def quantiles(xs: list[int]) -> str:
    xs = sorted(xs)
    return " ".join(str(xs[min(len(xs) - 1, int(q * len(xs)))]) for q in (0.5, 0.9, 0.99, 1)) if xs else "-"


def finder(where: Path) -> dict[str, tuple[str, str]]:
    """The reply of the finder for each system, with the elimination of the library and with one combination for the last unknown."""
    kinds: dict[str, tuple[str, str]] = {}
    for name in SETS:
        found = rows(where, name, "find")
        assert all(f[3] == "true" for f in found), "the finder and the two lists differ"
        assert all(f[4] == f[5] or f[4] == "stopped" for f in found), "the two eliminations differ where the first ends"
        for f in found:
            kinds[f[0]] = (f[4], f[5])
        times = [[int(x) for x in f[7].split("/")] for f in found]
        print(f"{name}: pairs, in microseconds, median, 90%, 99%, most: to propose {quantiles([t[0] for t in times])}; "
              f"to check {quantiles([t[1] for t in times])}")
        for title, kind, at in (("elimination as in the library", 4, 8), ("one combination for the last unknown", 5, 13)):
            print(f"  {title}, with the ample budget: {dict(Counter(f[kind] for f in found))}")
            used = [[int(x) for x in f[at + 1].split("/")] for f in found if f[kind] == "sum"]
            for i, what in enumerate(("combinations", "rows", "largest number")):
                print(f"    for a sum, {what}: {quantiles([u[i] for u in used])}")
            print("    sums within a limit on combinations:", {k: sum(u[0] <= k for u in used) for k in LIMITS})
            print("    to propose, in microseconds:", quantiles([int(f[at + 4].split("/")[0]) for f in found]))
            tops = [max(abs(int(x)) for x in f[at + 3].strip("[]").split(",")) for f in found if f[kind] == "sum"]
            print("    largest multiplier of a sum:", quantiles(tops))
    return kinds


def tables(where: Path, kinds: dict[str, tuple[str, str]]) -> None:
    columns = ((2, "any, freeN last"), (4, "any, freeN first"), (6, "0, last"), (7, "0, first"), (8, "3, last"), (9, "3, first"))
    for name in SETS:
        lines = rows(where, name, "table")
        for column, title in columns:
            counts: Counter[str] = Counter()
            for f in lines:
                old, inside, behind, sharp = f[column].split(">")
                assert old == "open" or behind == sharp == "=", f"{f[0]}: an old answer changed after the table"
                assert inside == "=" or old == "open" or "freeN" in inside, f"{f[0]}: an old answer was lost"
                assert old != "open" or inside == behind, f"{f[0]}: the two ways differ"
                if old != "open":
                    counts["another certificate inside"] += inside != "="
                    counts["answered"] += 1
                else:
                    counts["open"] += 1
                    counts["new"] += behind != "="
                    counts["new, one last"] += sharp != "="
            print(f"{name}, {title}: {dict(counts)}")
        entered = Counter(kinds[f[0]] for f in lines if f[2].startswith("open"))
        print(f"  open in the old table with freeN last, by the finder's two replies: {dict(entered)}")
        for column, title in ((3, "last"), (5, "first")):
            times = [[int(x) for x in f[column].split("/")] for f in lines]
            for i, who in enumerate(("command", "inside", "after", "after, one last")):
                print(f"  reply, freeN {title}, {who}, in microseconds: {quantiles([t[i] for t in times])}; in all {sum(t[i] for t in times) // 1000} ms")


def main() -> None:
    where = Path(sys.argv[1])
    tables(where, finder(where))


main()
