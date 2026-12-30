#!/usr/bin/env python3
"""Step M195: the tables of the report.

    summary.py --pack DIR     packs the runs in DIR into the files beside this program, and prints the tables
    summary.py                prints the tables from those

A line of a .tsv file has a request, its number of lines, what was timed, a way, and the values in the order of the runs: microseconds, but heartbeats where it says so and nanoseconds in look.tsv. editor.json is as editor.py writes it."""
import json
import shutil
import statistics
import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any, Final

HERE: Final = Path(__file__).resolve().parent
RUNS: Final = {"cohort": ("cohort-0.txt", "cohort-1.txt"), "new": ("new-cohort.txt",), "parts": ("parts.txt",), "new-parts": ("new-parts.txt",), "look": ("look.txt", "new-look.txt"), "beats": ("beats.txt",)}
Values = dict[tuple[str, str], dict[str, list[int]]]
median: Final = statistics.median


def pack(out: Path) -> None:
    for name, files in RUNS.items():
        found: dict[tuple[str, str, str, str], list[str]] = {}
        for file in files:
            for line in (out / file).read_text(encoding="utf-8").splitlines():
                request, lines, what, way, _, value = line.split("\t")
                found.setdefault((request, lines, what, way), []).append(value)
        (HERE / f"{name}.tsv").write_text("".join("\t".join([*k, ",".join(v)]) + "\n" for k, v in found.items()), encoding="utf-8")
    shutil.copyfile(out / "editor.json", HERE / "editor.json")


def read(name: str) -> Values:
    values: Values = {}
    for line in (HERE / f"{name}.tsv").read_text(encoding="utf-8").splitlines():
        request, _, what, way, runs = line.split("\t")
        values.setdefault((request, what), {})[way] = [int(x) for x in runs.split(",")]
    return values


def original(rows: Values, way: str, rounds: slice) -> tuple[float, int]:
    """Step M176A's figures: the sum of the medians to that of `before`, and how many medians are over 100 ms slower."""
    now, before = ([median(r[w][rounds]) for r in rows.values()] for w in (way, "before"))
    return sum(now) / sum(before), sum(n - b > 100_000 for n, b in zip(now, before, strict=True))


def cohort(title: str, rows: Values) -> None:
    rounds = len(next(iter(rows.values()))["before"])
    print(f"\n## {title}: {len(rows)} requests that are left to Lean, {rounds} rounds\n")
    print("As step M176A counted it, for each three rounds and for all: the sum of the medians to that of `before`, and the medians over 100 ms slower\n")
    print("| Rounds | now | slower | control | slower |\n| --- | ---: | ---: | ---: | ---: |")
    for title_, part in [*((f"{i + 1} to {i + 3}", slice(i, i + 3)) for i in range(0, rounds, 3)), ("all", slice(None))]:
        (a, m), (b, n) = original(rows, "now", part), original(rows, "again", part)
        print(f"| {title_} | {a:.3f} | {m} | {b:.3f} | {n} |")
    print("\nIn ms: medians, and the median of the differences in a round\n\n| Request | before | now | control | now less before | slower in | control less before | slower in |\n| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for (name, _), r in rows.items():
        gaps = {w: [(x - b) / 1000 for x, b in zip(r[w], r["before"], strict=True)] for w in ("now", "again")}
        middle = " | ".join(f"{median(r[w]) / 1000:,.0f}" for w in ("before", "now", "again"))
        print(f"| {name} | {middle} | " + " | ".join(f"{median(g):+,.0f} | {sum(x > 0 for x in g)} of {rounds}" for g in gaps.values()) + " |")


def parts(title: str, rows: Values) -> None:
    names = list(dict.fromkeys(name for name, _ in rows))
    mid: Callable[[str, str, str], float] = lambda name, part, way: median(rows[name, part][way])
    for what, ways in (("written out", ("lean", "reader", "silent")), ("left to Lean", ("lean", "reader"))):
        print(f"\n## {title}, {what}: medians in ms\n\n| Request | " + " | ".join(f"evidence, {w}" for w in ways) + " | " + " | ".join(f"check, {w}" for w in ways) + " | rest, lean | rest, reader |")
        print("| --- |" + " ---: |" * (2 * len(ways) + 2))
        for name in names:
            cells = [f"{mid(name, f'{what}, {part}', w) / 1000:,.1f}" for part in ("evidence", "check") for w in ways] + [f"{mid(name, f'{what}, rest', w) / 1000:,.1f}" for w in ("lean", "reader")]
            print(f"| {name} | " + " | ".join(cells) + " |")
        for part in ("request", "evidence", "check", "rest", "evidence, heartbeats"):
            total = {w: sum(mid(n, f"{what}, {part}", w) for n in names) for w in ways}
            print(f"\nTogether, {part}: " + ", ".join(f"{w} {v / 1000:,.1f}" + (f" ({v / total['lean']:.4f})" if w != "lean" else "") for w, v in total.items()), end="")
        print()


def main() -> None:
    match sys.argv[1:]:
        case ["--pack", out]:
            pack(Path(out))
        case []:
            pass
        case _:
            sys.exit(__doc__)
    old, new = read("cohort"), read("new")
    cohort("The original cohort", old)
    cohort("New requests", new)
    print("\n## What the reader does before it hands over\n\n| Request | ms | of the whole command by Lean |\n| --- | ---: | ---: |")
    for (name, _), r in read("look").items():
        ms = median(r["reader"]) / 1e6
        print(f"| {name} | {ms:.2f} | {100 * ms / (median((old | new)[name, 'left to Lean']['before']) / 1000):.2f}% |")
    parts("The original cohort", read("parts"))
    parts("New requests", read("new-parts"))
    print("\n## The kernel's check, in heartbeats (allocations)\n")
    for (name, what), ways in read("beats").items():
        print(f"- {name}, {what.split(',')[0]}: " + ", ".join(f"{w} {' and '.join(f'{x:,}' for x in dict.fromkeys(v))}" for w, v in ways.items()))
    print("\n## An editor\n")
    found: dict[str, dict[str, Any]] = json.loads((HERE / "editor.json").read_text(encoding="utf-8"))
    for name, report in found.items():
        print(f"### {name}\n")
        for key, value in report.items():
            print(f"- {key}: {json.dumps(value, ensure_ascii=False)}")
        print()


if __name__ == "__main__":
    main()
