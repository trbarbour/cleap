#!/usr/bin/env python3
"""Step M166A: the tables of the report's part on time.

    summary.py --pack DIR     packs the runs in DIR into the .tsv files beside this program, and prints the tables
    summary.py                prints the tables from those

A line of long.tsv or short.tsv has a request, its number of lines, what was timed, and for each way its microseconds in the order of the runs, or its heartbeats."""
import statistics
import sys
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
Record = dict[str, list[int]]
Key = tuple[str, str, str]
TITLES: Final = ["Bakeries and exams from 45 lines", "Shorter bakeries and exams", "Dense evidence"]


def title_of(name: str, lines: int) -> str:
    if name.startswith(("dense", "fill")):
        return TITLES[2]
    return TITLES[0] if lines >= 45 else TITLES[1]


def pack(out: Path) -> None:
    for name in ["long", "short"]:
        found: dict[Key, dict[str, list[str]]] = {}
        for line in (out / f"{name}.txt").read_text(encoding="utf-8").splitlines():
            request, lines, what, way, run, us = line.split("\t")
            before = found.setdefault((request, lines, what), {}).setdefault(way, [])
            if int(run) != len(before):
                raise ValueError(f"{name}: run {run} is out of order: {line}")
            before.append(us)
        (HERE / f"{name}.tsv").write_text("".join("\t".join([*k, *(f"{w}={','.join(us)}" for w, us in ways.items())]) + "\n" for k, ways in found.items()), encoding="utf-8")


def read(name: str) -> dict[Key, Record]:
    records: dict[Key, Record] = {}
    for line in (HERE / f"{name}.tsv").read_text(encoding="utf-8").splitlines():
        request, lines, what, *ways = line.split("\t")
        records[request, lines, what] = {w: [int(x) for x in us.split(",")] for w, us in (p.split("=") for p in ways)}
    return records


def mid(r: Record, way: str) -> float:
    return statistics.median(r[way]) / 1000


def table(title: str, records: dict[Key, Record]) -> None:
    print(f"## {title}\n\nSums of the medians in ms\n")
    print("| Timed | Requests | Before | Now | Now / before | Ratios of the medians | Largest loss |\n| --- | ---: | ---: | ---: | ---: | ---: | --- |")
    for what in ["whole", "check", "line 0 wrong", "last line wrong"]:
        found = {k[0]: r for k, r in records.items() if k[2] == what}
        before, now = (sum(mid(r, w) for r in found.values()) for w in ["before", "now"])
        ratios = [mid(r, "now") / mid(r, "before") for r in found.values()]
        loss, name = max((mid(r, "now") - mid(r, "before"), name) for name, r in found.items())
        print(f"| {what} | {len(found)} | {before:,.0f} | {now:,.0f} | {now / before:.3f} | {min(ratios):.2f} to {max(ratios):.2f} | {loss:,.0f} ms ({name}) |")
    print()


def main() -> None:
    match sys.argv[1:]:
        case ["--pack", out]:
            pack(Path(out))
        case []:
            pass
        case _:
            sys.exit(__doc__)
    long_, short = read("long"), read("short")
    for title in TITLES:
        table(title, {k: r for k, r in long_.items() if title_of(k[0], int(k[1])) == title})
    table("Short evidence", short)
    print("## Requests that need more heartbeats until the check ends\n\nThe first run of a request makes more objects and isn't counted. 1,000 objects are one unit of `maxHeartbeats`.\n")
    for (name, _, what), r in (long_ | short).items():
        if what == "heartbeats" and (more := max(r["now"][1:]) - min(r["before"][1:])) > 0:
            print(f"- {name}: {more / 1000:,.1f} units more, {max(r['now'][1:]) / min(r['before'][1:]) - 1:.2%}")
    print("\n## Medians more than 100 ms slower\n")
    for (name, _, what), r in (long_ | short).items():
        if what != "heartbeats" and (loss := mid(r, "now") - mid(r, "before")) > 100:
            print(f"- {name}, {what} ({len(r['now'])} runs): {loss:,.0f} ms on {mid(r, 'before'):,.0f} ms")


if __name__ == "__main__":
    main()
