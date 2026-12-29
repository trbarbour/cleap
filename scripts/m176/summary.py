#!/usr/bin/env python3
"""Step M176: the tables of the report.

    summary.py --pack DIR     packs the runs in DIR into the .tsv files beside this program, and prints the tables
    summary.py                prints the tables from those

A line of held.tsv, known.tsv or short.tsv has a request, its number of lines, what was timed, and for each way its microseconds in the order of the runs, or its heartbeats. A line of memory.tsv has a request, a way, a run and KiB. A line of again.tsv has the process first, and then what a line of a run has. A line of look.tsv has a request, a run, microseconds and heartbeats. A line of other.tsv has a request, what was timed, a way, how often its message differed from the first one, and both. A line of limits.tsv has a request, its number of lines, a way, microseconds and the answer."""
import statistics
import sys
from collections import Counter
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
RUNS: Final = ["held", "known", "short"]
WAYS: Final = ["today", "written", "sparse"]
PARTS: Final = ["parse", "request", "evidence", "check", "rest"]
COMMANDS: Final = ["whole", "bound by let", "line 0 wrong", "last line wrong"]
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
    for name, source in [("memory", "memory.txt"), ("limits", "limits.txt"), ("again", "again-all.txt"), ("look", "look.txt")]:
        (HERE / f"{name}.tsv").write_text((out / source).read_text(encoding="utf-8"), encoding="utf-8")
    others: Counter[str] = Counter()
    for name in RUNS:
        others.update((out / f"{name}.txt.other").read_text(encoding="utf-8").splitlines())
    (HERE / "other.tsv").write_text("".join("\t".join([*line.split("\t")[:3], str(k), line.split("\t")[3]]) + "\n" for line, k in others.items()), encoding="utf-8")


def read(name: str) -> dict[Key, Record]:
    records: dict[Key, Record] = {}
    for line in (HERE / f"{name}.tsv").read_text(encoding="utf-8").splitlines():
        request, lines, what, *ways = line.split("\t")
        records[request, lines, what] = {w: [int(x) for x in us.split(",")] for w, us in (p.split("=") for p in ways)}
    return records


def mid(r: Record, way: str) -> float:
    return statistics.median(r[way]) / 1000


def table(heads: list[str], rows: list[list[str]]) -> None:
    print("| " + " | ".join(heads) + " |")
    print("| --- |" + " ---: |" * (len(heads) - 1))
    for r in rows:
        print("| " + " | ".join(r) + " |")
    print()


def commands(records: dict[Key, Record]) -> None:
    print("## The whole command\n\nMedians in ms, ratios of medians, and the smallest and largest ratio in one round\n")
    rows = []
    for (name, lines, what), r in records.items():
        if what == "whole":
            rounds = [[a / b for a, b in zip(r[w], r["today"], strict=True)] for w in WAYS[1:]]
            rows.append([name, lines, *(f"{mid(r, w):,.0f}" for w in WAYS), *(f"{mid(r, w) / mid(r, 'today'):.2f} ({min(x):.2f} to {max(x):.2f})" for w, x in zip(WAYS[1:], rounds, strict=True)),
                         f"{mid(r, 'sparse') / mid(r, 'written'):.2f}"])
    table(["Request", "Lines", *WAYS, "written / today", "sparse / today", "sparse / written"], rows)


def parts(records: dict[Key, Record]) -> None:
    print("## The parts\n\nMedians in ms: today, written, sparse\n")
    names = dict.fromkeys(k[:2] for k in records)
    table(["Request", *PARTS], [[name, *(" / ".join(f"{mid(records[name, lines, p], w):,.0f}" for w in WAYS) for p in PARTS)] for name, lines in names])
    print("Heartbeats in thousands until the evidence is read, and until the check ends (the limit is 200,000)\n")
    table(["Request", "evidence", "check"], [[name, *(" / ".join(f"{mid(records[name, lines, f'heartbeats, {p}'], w):,.0f}" for w in WAYS) for p in ["evidence", "check"])] for name, lines in names])


def sums(title: str, records: dict[Key, Record]) -> None:
    print(f"## {title}\n\nSums of the medians in ms, and the range of the ratios\n")
    rows = []
    for what in COMMANDS:
        found = [r for k, r in records.items() if k[2] == what]
        if not found:
            continue
        cells = []
        for w in WAYS[1:]:
            if w not in found[0]:
                cells.append("")
                continue
            ratios = [mid(r, w) / mid(r, "today") for r in found]
            cells.append(f"{sum(mid(r, w) for r in found):,.0f}, {sum(mid(r, w) for r in found) / sum(mid(r, 'today') for r in found):.3f} ({min(ratios):.2f} to {max(ratios):.2f})")
        rows.append([what, str(len(found)), f"{sum(mid(r, 'today') for r in found):,.0f}", *cells])
    table(["Command", "Requests", *WAYS], rows)


def losses(records: dict[Key, Record]) -> None:
    print("## More than today\n")
    for (name, _, what), r in records.items():
        for w in WAYS[1:]:
            if w not in r:
                continue
            if what.startswith("heartbeats") and max(r[w]) > min(r["today"]):
                print(f"- {name}, {what}, {w}: {max(r[w]) - min(r['today']):,} objects more")
            if what in COMMANDS and (more := mid(r, w) - mid(r, "today")) > 100:
                print(f"- {name}, {what}, {w} ({len(r[w])} runs): {more:,.0f} ms on {mid(r, 'today'):,.0f} ms")
    print()


def memory() -> None:
    peaks: dict[str, dict[str, list[int]]] = {}
    for line in (HERE / "memory.tsv").read_text(encoding="utf-8").splitlines():
        name, way, _, kib = line.split("\t")
        peaks.setdefault(name, {}).setdefault(way, []).append(int(kib))
    print("## Peak memory of a process\n\nMedian of three, MiB; in brackets what is above `load`\n")
    rows = []
    for name, ways in peaks.items():
        base = statistics.median(ways["load"])
        rows.append([name, f"{base / 1024:,.0f}", *(f"{statistics.median(ways[w]) / 1024:,.0f} ({(statistics.median(ways[w]) - base) / 1024:,.0f})" for w in WAYS)])
    table(["Request", "load", *WAYS], rows)


def limits() -> None:
    print("## Under Lean's ordinary limits\n\nOne run each, in ms\n")
    answers: dict[tuple[str, str], dict[str, str]] = {}
    for line in (HERE / "limits.tsv").read_text(encoding="utf-8").splitlines():
        name, lines, way, us, answer = line.split("\t")
        answers.setdefault((name, lines), {})[way] = f"{int(us) / 1000:,.0f}: {answer}"
    table(["Request", "Lines", *WAYS], [[*k, *(a[w] for w in WAYS)] for k, a in answers.items()])


def again() -> None:
    print("## Bound by `let`, again in three processes of three rounds\n\nMedians in ms: today, written\n")
    found: dict[str, dict[str, dict[str, list[int]]]] = {}
    for line in (HERE / "again.tsv").read_text(encoding="utf-8").splitlines():
        process, name, _, _, way, _, us = line.split("\t")
        found.setdefault(name, {}).setdefault(process, {}).setdefault(way, []).append(int(us))
    table(["Request", "1", "2", "3"], [[name, *(f"{mid(r, 'today'):,.0f} / {mid(r, 'written'):,.0f}" for r in runs.values())] for name, runs in found.items()])


def look() -> None:
    print("## A reading that fails at the last word\n\nMedian in ms, and the most small objects made\n")
    found: dict[str, list[tuple[int, int]]] = {}
    for line in (HERE / "look.tsv").read_text(encoding="utf-8").splitlines():
        name, _, us, beats = line.split("\t")
        found.setdefault(name, []).append((int(us), int(beats)))
    table(["Request", "ms", "objects"], [[name, f"{statistics.median(us for us, _ in runs) / 1000:.1f}", f"{max(b for _, b in runs):,}"] for name, runs in found.items()])


def other() -> None:
    print("## Other words\n")
    for line in (HERE / "other.tsv").read_text(encoding="utf-8").splitlines():
        name, what, way, count, said = line.split("\t")
        print(f"- {name}, {what}, {way}, {count} times: {said}")
    print()


def main() -> None:
    match sys.argv[1:]:
        case ["--pack", out]:
            pack(Path(out))
        case []:
            pass
        case _:
            sys.exit(__doc__)
    long_, short = read("held") | read("known"), read("short")
    commands(long_)
    parts(long_)
    sums("Long and dense evidence", long_)
    sums("Short evidence", short)
    limits()
    memory()
    losses(long_ | short)
    again()
    look()
    other()


if __name__ == "__main__":
    main()
