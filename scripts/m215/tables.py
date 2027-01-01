#!/usr/bin/env python3
"""Step M215: the tables of the report and PROTOCOL.md's verdicts, from what run.sh wrote: tables.py DIR

A record is: request, lines, what, way, round, number. Round 0 isn't counted."""
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median

Case = tuple[str, str]
Rounds = dict[int, dict[str, int]]
WAYS = ("before", "now", "before, again", "now, again")


def read(path: Path) -> dict[Case, Rounds]:
    cases: dict[Case, Rounds] = defaultdict(lambda: defaultdict(dict))
    for line in path.read_text(encoding="utf-8").splitlines():
        name, _, what, way, run, number = line.split("\t")
        assert way in WAYS and way not in cases[name, what][int(run)], line
        cases[name, what][int(run)][way] = int(number)
    return cases


def verdict(differences: list[float]) -> str:
    """PROTOCOL.md: over 100 ms, and seven of eight rounds slower."""
    if median(differences) <= 100:
        return "no loss"
    return "loss" if 8 * sum(d > 0 for d in differences) >= 7 * len(differences) else "open"


def difference(r: dict[str, int]) -> float:
    return (r["now"] + r["now, again"] - r["before"] - r["before, again"]) / 2000


def control(r: dict[str, int]) -> float:
    return (r["before, again"] - r["before"]) / 1000


def times(cases: dict[Case, Rounds]) -> None:
    print("| Request | What | Before, ms | Now, ms | Difference | Slower rounds | Control | First round | Verdict |\n| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |")
    for (name, what), rounds in cases.items():
        if what.endswith("objects"):
            continue
        counted = [r for i, r in sorted(rounds.items()) if i > 0]
        assert all(len(r) == 4 for r in rounds.values()), (name, what)
        ds, cs = [difference(r) for r in counted], [control(r) for r in counted]
        before, now = (median((r[w] + r[f"{w}, again"]) / 2000 for r in counted) for w in ("before", "now"))
        print(f"| {name} | {what} | {before:,.0f} | {now:,.0f} | {median(ds):+,.0f} | {sum(d > 0 for d in ds)} of {len(ds)} | {median(cs):+,.0f} ({min(cs):+,.0f} to {max(cs):+,.0f}) | {difference(rounds[0]):+,.0f} | {verdict(ds)} |")


def losses(cases: dict[Case, Rounds]) -> None:
    """Every round over 100 ms slower, with the same round's control."""
    print("\nRounds over 100 ms slower, 0 is the one that isn't counted:")
    for (name, what), rounds in cases.items():
        if not what.endswith("objects"):
            for i, r in sorted(rounds.items()):
                if difference(r) > 100:
                    print(f"- {name}, {what}, round {i}: {difference(r):+,.0f} ms, control {control(r):+,.0f}")


def counts(cases: dict[Case, Rounds], end: str) -> None:
    print(f"| Request | Before, {end} | Now | Now / before |\n| --- | ---: | ---: | ---: |")
    for (name, what), rounds in cases.items():
        if what.endswith(end):
            r = rounds[0]
            print(f"| {name}, {what.removesuffix(', objects')} | {r['before']:,} | {r['now']:,} | {r['now'] / max(1, r['before']):.3f} |")


if __name__ == "__main__":
    here = Path(sys.argv[1])
    for mode in ("command", "check", "wrong", "switch", "beats", "days"):
        path = here / f"{mode}.txt"
        if path.exists():
            print(f"\n## {mode}\n")
            cases = read(path)
            if mode in ("command", "check", "wrong", "switch"):
                times(cases)
                losses(cases)
            if mode in ("check", "wrong", "switch"):
                print()
                counts(cases, "objects")
            if mode in ("beats", "days"):
                counts(cases, "least limit" if mode == "beats" else "at 200 thousand")
