#!/usr/bin/env python3
"""Step M166: the tables of the report.

    summary.py --pack DIR     packs the runs in DIR into the .tsv files beside this program
    summary.py                prints the tables from those

A line of long.tsv, short.tsv, refs.tsv, dense.tsv and always.tsv has a request, its number of lines, what was timed, and for each way its microseconds in the order of the runs, or heartbeats or the depth where those were asked. A line of memory.tsv has a request, a way, a run and KiB."""
import statistics
import sys
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
RUNS: Final = ["long", "short", "refs", "dense", "always", "depth"]
PARTS: Final = ["today", "picked", "rows", "packed", "made"]
Key = tuple[str, str, str]
Record = dict[str, list[int]]


def pack(out: Path) -> None:
    for name in RUNS:
        found: dict[Key, dict[str, list[str]]] = {}
        for line in (out / f"{name}.txt").read_text(encoding="utf-8").splitlines():
            request, lines, what, way, run, us = line.split("\t")
            before = found.setdefault((request, lines, what), {}).setdefault(way, [])
            if int(run) != len(before):
                raise ValueError(f"{name}: run {run} is out of order: {line}")
            before.append(us)
        (HERE / f"{name}.tsv").write_text("".join("\t".join([*k, *(f"{w}={','.join(us)}" for w, us in ways.items())]) + "\n" for k, ways in found.items()), encoding="utf-8")
    (HERE / "memory.tsv").write_text((out / "memory.txt").read_text(encoding="utf-8"), encoding="utf-8")


def read(name: str) -> dict[Key, Record]:
    records: dict[Key, Record] = {}
    for line in (HERE / f"{name}.tsv").read_text(encoding="utf-8").splitlines():
        request, lines, what, *ways = line.split("\t")
        records[request, lines, what] = {w: [int(x) for x in us.split(",")] for w, us in (p.split("=") for p in ways)}
    return records


def table(heads: list[str], rows: list[list[str]]) -> None:
    print("| " + " | ".join(heads) + " |")
    print("| --- |" + " ---: |" * (len(heads) - 1))
    for r in rows:
        print("| " + " | ".join(r) + " |")
    print()


def mid(r: Record, way: str) -> float:
    return statistics.median(r[way]) / 1000


def spread(r: Record, way: str, base: str) -> str:
    """The smallest and the largest ratio in one round."""
    ratios = [a / b for a, b in zip(r[way], r[base], strict=True)]
    return f"{min(ratios):.2f} to {max(ratios):.2f}"


def timed(title: str, records: dict[Key, Record], what: str, ways: list[str], pairs: list[tuple[str, str]]) -> None:
    print(f"## {title}\n\nMedians in ms, ratios of medians, and the smallest and largest ratio in one round\n")
    rows = [[name, lines, *(f"{mid(r, w):,.0f}" for w in ways), *(f"{mid(r, a) / mid(r, b):.2f}" for a, b in pairs), *(spread(r, a, b) for a, b in pairs)]
            for (name, lines, asked), r in records.items() if asked == what]
    table(["Request", "Lines", *ways, *(f"{a} / {b}" for a, b in pairs), *(f"{a} / {b}, rounds" for a, b in pairs)], rows)


def losses(records: dict[Key, Record]) -> None:
    for (name, _, what), r in records.items():
        if what == "heartbeats":
            continue
        for new, olds in {"rows": ["today", "picked"], "made": ["packed"], "always": ["today"]}.items():
            for old in olds:
                if new in r and old in r and (more := mid(r, new) - mid(r, old)) > 100:
                    print(f"- {name}, {what} ({len(r[new])} runs): {new} is {more:,.0f} ms slower than {old}, {mid(r, old):,.0f} ms")
    print()


def short(records: dict[Key, Record]) -> None:
    print("## Short evidence, whole command\n\nSums of the medians\n")
    for what in ["whole", "line 0 wrong", "last line wrong"]:
        found = [r for (_, _, asked), r in records.items() if asked == what]
        sums = {w: sum(mid(r, w) for r in found) for w in PARTS[:3]}
        print(f"{what}, {len(found)}: today {sums['today']:,.0f} ms; " + "; ".join(
            f"rows / {w} {sums['rows'] / sums[w]:.3f}, largest loss {max(mid(r, 'rows') - mid(r, w) for r in found):.0f} ms" for w in ["today", "picked"]))
    print()


def refs(records: dict[Key, Record]) -> None:
    print("## A guard that is named again\n\nThe kernel's check, medians in ms, and µs for each more line from 0 to 128\n")
    ways = ["today", "packed", "made"]
    rows = []
    for name, lines in dict.fromkeys((k[0], k[1]) for k in records):
        for which in ["one row", "many rows"]:
            at = {n: records[name, lines, f"{which}, {n} more"] for n in [0, 32, 128]}
            rows.append([name, which, *(f"{mid(at[n], w):,.0f}" for w in ways for n in at), *(f"{(mid(at[128], w) - mid(at[0], w)) * 1000 / 128:,.0f}" for w in ways)])
    table(["Request", "Named", *(f"{w}, {n}" for w in ways for n in [0, 32, 128]), *(f"{w}, each" for w in ways)], rows)


def memory() -> None:
    peaks: dict[str, dict[str, list[int]]] = {}
    for line in (HERE / "memory.tsv").read_text(encoding="utf-8").splitlines():
        name, way, _, kib = line.split("\t")
        peaks.setdefault(name, {}).setdefault(way, []).append(int(kib))
    print("## Peak memory of a process\n\nMedian of three, MiB; in brackets what is above `load`\n")
    rows = []
    for name, ways in peaks.items():
        base = statistics.median(ways["load"])
        rows.append([name, f"{base / 1024:,.0f}", *(f"{statistics.median(ways[w]) / 1024:,.0f} ({(statistics.median(ways[w]) - base) / 1024:,.0f})" for w in PARTS[:3])])
    table(["Request", "load", *PARTS[:3]], rows)


def without(title: str, records: dict[Key, Record]) -> None:
    print(f"## Without the rule: {title}\n")
    for what in ["whole", "check", "line 0 wrong", "last line wrong"]:
        found = {k[0]: r for k, r in records.items() if k[2] == what}
        ratios = sorted((mid(r, "always") / mid(r, "today"), name) for name, r in found.items())
        sums = {w: sum(mid(r, w) for r in found.values()) for w in ["today", "always"]}
        more = max((mid(r, "always") - mid(r, "today"), name) for name, r in found.items())
        print(f"{what}, {len(found)}: today {sums['today']:,.0f} ms, always {sums['always']:,.0f} ms, ratio {sums['always'] / sums['today']:.3f}; medians from {ratios[0][0]:.2f} ({ratios[0][1]}) to {ratios[-1][0]:.2f} ({ratios[-1][1]}); largest loss {more[0]:.0f} ms ({more[1]})")
    beats = {k[0]: (max(r["always"][1:]) - min(r["today"][1:]), max(r["always"][1:]) / min(r["today"][1:])) for k, r in records.items() if k[2] == "heartbeats"}
    print(f"heartbeats until the check ends, {len(beats)}: the largest difference is {max(b[0] for b in beats.values()):,}, objects, ratios from {min(b[1] for b in beats.values()):.3f} to {max(b[1] for b in beats.values()):.3f}\n")


def main() -> None:
    match sys.argv[1:]:
        case ["--pack", out]:
            pack(Path(out))
        case []:
            pass
        case _:
            sys.exit(__doc__)
    long_, short_, refs_, dense, always, depth = (read(n) for n in RUNS)
    timed("Whole command", long_, "whole", PARTS[:3], [("rows", "today"), ("picked", "today"), ("rows", "picked")])
    timed("The kernel's check of the evidence", long_, "check", PARTS, [("rows", "picked"), ("made", "packed")])
    timed("Making all rows of the request", long_, "construct", ["today", "rows"], [("rows", "today")])
    timed("The last line wrong, one run", long_, "last line wrong", PARTS[:3], [("rows", "today"), ("rows", "picked")])
    short(short_)
    refs(refs_)
    memory()
    without("dense requests and ones that fill up", dense)
    without("short ones", always)
    print("## The smallest recursion depth\n")
    ways = [*PARTS[:3], "always"]
    table(["Request", *ways], [[k[0], *(str(r[w][0]) for w in ways)] for k, r in depth.items()])
    print("## Medians more than 100 ms slower\n")
    for records in [long_, short_, refs_, dense, always]:
        losses(records)


if __name__ == "__main__":
    main()
