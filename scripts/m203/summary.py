#!/usr/bin/env python3
"""Step M203: the tables of the report.

    summary.py --pack DIR              packs run.sh's records in DIR into the files beside this program, and prints the tables
    summary.py --pack-repaired DIR     the same for again.sh, whose files begin with `repaired-`
    summary.py                         prints the tables from the files beside this program

A line of a .tsv file has a request, its number of lines, what was measured, a way, and the values in the order of the runs, in microseconds where it is a time. limits.tsv has a request, its lines, a way, the time and the answer; memory.tsv a request, a way, and peaks in KiB; imports.tsv a way and times. editor.json is as step M195's editor.py writes it."""
import json
import shutil
import statistics
import sys
from pathlib import Path
from typing import Any, Final

HERE: Final = Path(__file__).resolve().parent
RUNS: Final = tuple(f"{mode}-{cohort}" for mode in ("whole", "parts", "wrong") for cohort in ("long", "new", "short") if cohort != "short" or mode == "whole")
REPAIRED: Final = tuple(f"repaired-{name}" for name in RUNS if not name.startswith("parts"))
Values = dict[tuple[str, str], dict[str, list[int]]]
median: Final = statistics.median


def packed(lines: list[str]) -> str:
    """The last field of each line is a value. Lines that agree up to the number of the run, the field before it, go into one."""
    found: dict[tuple[str, ...], list[str]] = {}
    for line in lines:
        *key, _, value = line.split("\t")
        found.setdefault(tuple(key), []).append(value)
    return "".join("\t".join([*k, ",".join(v)]) + "\n" for k, v in found.items())


def pack(out: Path) -> None:
    for name in (*RUNS, *(f"parse-{c}" for c in ("long", "new", "short")), "memory", "imports"):
        (HERE / f"{name}.tsv").write_text(packed((out / f"{name}.txt").read_text(encoding="utf-8").splitlines()), encoding="utf-8")
    shutil.copyfile(out / "limits-large.txt", HERE / "limits.tsv")
    shutil.copyfile(out / "editor.json", HERE / "editor.json")


def pack_repaired(out: Path) -> None:
    for name in REPAIRED:
        (HERE / f"{name}.tsv").write_text(packed((out / f"{name}.txt").read_text(encoding="utf-8").splitlines()), encoding="utf-8")
    shutil.copyfile(out / "repaired-limits-large.txt", HERE / "repaired-limits.tsv")


def lines(name: str) -> list[list[str]]:
    return [x.split("\t") for x in (HERE / f"{name}.tsv").read_text(encoding="utf-8").splitlines()]


def read(name: str) -> Values:
    values: Values = {}
    for request, _, what, way, runs in lines(name):
        values.setdefault((request, what), {})[way] = [int(x) for x in runs.split(",")]
    return values


def table(rows: Values, what: str, ways: tuple[str, ...], scale: float = 1000) -> None:
    """Medians, their sums, and the sums to the first way's."""
    here = {name: r for (name, w), r in rows.items() if w == what}
    print("| Request | " + " | ".join(ways) + " |\n| --- |" + " ---: |" * len(ways))
    for name, r in here.items():
        print(f"| {name} | " + " | ".join(f"{median(r[w]) / scale:,.0f}" for w in ways) + " |")
    sums = [sum(median(r[w]) for r in here.values()) for w in ways]
    print("| together | " + " | ".join(f"{x / scale:,.0f}" for x in sums) + " |")
    print("| to the first | " + " | ".join(f"{x / sums[0]:.3f}" for x in sums) + " |\n")


def slower(rows: Values, base: str = "today") -> None:
    for (name, what), r in rows.items():
        for way, runs in r.items():
            gap = (median(runs) - median(r[base])) / 1000
            if gap > 100:
                pairs = [a - b for a, b in zip(runs, r[base], strict=True)]
                print(f"- {name}, {what}, {way}: {gap:+,.0f} ms at the median, slower in {sum(p > 0 for p in pairs)} of {len(pairs)} rounds")


def with_syntax() -> None:
    """The sums with the time from text to syntax, which is the same for each way and was measured after the runs."""
    print("\n## With the time from text to syntax: sums of medians in ms, and to today\n\n| Run | text to syntax | today | again | one | pieces |\n| --- |" + " ---: |" * 5)
    for run in ("", "repaired-"):
        for cohort in ("long", "new", "short"):
            syntax = sum(median(r["all"]) for r in read(f"parse-{cohort}").values()) / 1000
            rows = read(f"{run}whole-{cohort}").values()
            sums = [syntax + sum(median(r[w]) for r in rows) / 1000 for w in ("today", "again", "one", "pieces")]
            print(f"| {run}{cohort} | {syntax:,.0f} | {sums[0]:,.0f} | " + " | ".join(f"{x:,.0f} ({x / sums[0]:.3f})" for x in sums[1:]) + " |")


def shorts(short: Values, ways: tuple[str, ...]) -> None:
    sums = {w: sum(median(r[w]) for r in short.values()) for w in ways}
    print(f"\n## {len(short)} short requests, the whole command, ms together\n")
    print(", ".join(f"{w} {x / 1000:,.0f} ({x / sums['today']:.3f})" for w, x in sums.items()))
    for way in ways[1:]:
        gaps = sorted((median(r[way]) - median(r["today"])) / 1000 for r in short.values())
        print(f"- {way}: from {gaps[0]:+.1f} to {gaps[-1]:+.1f} ms at the median, slower in {sum(g > 0 for g in gaps)}")


def large(name: str, ways: tuple[str, ...]) -> None:
    print("\n## Large requests under the ordinary limits\n\n| Request | Lines | " + " | ".join(ways) + " |\n| --- | ---: |" + " --- |" * len(ways))
    answers: dict[tuple[str, str], dict[str, str]] = {}
    for request, n, way, us, said in lines(name):
        answers.setdefault((request, n), {})[way] = f"{said} ({int(us) / 1e6:.1f} s)"
    for (request, n), a in answers.items():
        print(f"| {request} | {n} | " + " | ".join(a[w] for w in ways) + " |")


def repaired() -> None:
    """The second run, with the repaired tree."""
    ways, three = ("today", "again", "one", "pieces"), ("today", "one", "pieces")
    for cohort in ("long", "new"):
        whole, wrong = read(f"repaired-whole-{cohort}"), read(f"repaired-wrong-{cohort}")
        print(f"\n## Repaired, {cohort}: the whole command, medians in ms\n")
        table(whole, "whole", ways)
        for what in ("line 0 wrong", "last line wrong"):
            print(f"## Repaired, {cohort}: {what}, the whole command, ms\n")
            table(wrong, what, three)
        print(f"## Repaired, {cohort}: medians over 100 ms slower than today\n")
        slower(whole)
        slower(wrong)
    shorts(read("repaired-whole-short"), ways)
    large("repaired-limits", three)


def main() -> None:
    match sys.argv[1:]:
        case ["--pack", out]:
            pack(Path(out))
        case ["--pack-repaired", out]:
            pack_repaired(Path(out))
        case []:
            pass
        case _:
            sys.exit(__doc__)
    all_ways, checks, three = ("today", "again", "split", "one", "pieces"), ("today", "split", "one", "pieces"), ("today", "one", "pieces")
    for cohort in ("long", "new"):
        whole, parts, wrong = read(f"whole-{cohort}"), read(f"parts-{cohort}"), read(f"wrong-{cohort}")
        print(f"\n## {cohort}: the whole command, medians in ms\n")
        table(whole, "whole", all_ways)
        print(f"## {cohort}: the check, ms\n")
        table(parts, "check", checks)
        print(f"## {cohort}: all constants checked again by the kernel, ms\n")
        table(parts, "again, all", checks)
        print(f"## {cohort}: heartbeats of the check, thousands\n")
        table(parts, "check, heartbeats", checks)
        print(f"## {cohort}: the rest, ms\n")
        table(parts, "rest", checks)
        print(f"## {cohort}: new constants\n")
        table(parts, "constants", checks, 1)
        print(f"## {cohort}: what the pieces are for, checked again, sums of medians in ms\n\n| | split | pieces |\n| --- | ---: | ---: |")
        for what in dict.fromkeys(w for _, w in parts if w.startswith("again") and w != "again, all"):
            print(f"| {what[7:]} | " + " | ".join(f"{sum(median(r[way]) for (_, w), r in parts.items() if w == what and way in r) / 1000:,.0f}" for way in ("split", "pieces")) + " |")
        for what in ("line 0 wrong", "last line wrong"):
            print(f"\n## {cohort}: {what}, the whole command, ms\n")
            table(wrong, what, three)
        print(f"## {cohort}: medians over 100 ms slower than today\n")
        slower(whole)
        slower({k: r for k, r in parts.items() if k[1] in ("check", "rest", "again, all")})
        slower(wrong)
    shorts(read("whole-short"), all_ways)
    large("limits", checks)
    print("\n## Peak memory of a process, MB, medians\n")
    for name, way, runs in lines("memory"):
        print(f"- {name}, {way}: {median(int(x) for x in runs.split(',')) / 1024:,.0f}")
    print("\n## A file with imports alone, ms, medians\n")
    for way, runs in lines("imports"):
        print(f"- {way}: {median(int(x) for x in runs.split(',')) / 1000:,.0f}")
    print("\n## An editor\n")
    found: dict[str, dict[str, Any]] = json.loads((HERE / "editor.json").read_text(encoding="utf-8"))
    for name, report in found.items():
        print(f"### {name}\n")
        for key, value in report.items():
            if key != "kinds":
                print(f"- {key}: {json.dumps(value, ensure_ascii=False)}")
        print()
    if (HERE / "repaired-limits.tsv").exists():
        repaired()
    with_syntax()


if __name__ == "__main__":
    main()
