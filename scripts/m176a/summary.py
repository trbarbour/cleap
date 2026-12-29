#!/usr/bin/env python3
"""Step M176A: the tables of the report.

    summary.py --pack DIR     packs the runs in DIR into the .tsv files beside this program, and prints the tables
    summary.py                prints the tables from those

A line of long.tsv, short.tsv, paired.tsv or more.tsv has a request, its number of lines, what was timed, and the microseconds before and now in the order of the runs. The lines of the other files are as `scripts/m176/Runs.lean` and `scripts/m139a/Runs.lean` write them."""
import statistics
import sys
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parent
WAYS: Final = ("before", "now")
WHAT: Final = ("whole", "left to Lean", "line 0 wrong", "last line wrong")
Key = tuple[str, str, str]
Record = dict[str, list[int]]


def write(name: str, found: dict[Key, dict[str, list[str]]]) -> None:
    (HERE / f"{name}.tsv").write_text("".join("\t".join([*k, *(",".join(r[w]) for w in WAYS)]) + "\n" for k, r in found.items()), encoding="utf-8")


def pack(out: Path) -> None:
    for name in ("long", "short", "more"):
        found: dict[Key, dict[str, list[str]]] = {}
        for line in (out / f"{name}.txt").read_text(encoding="utf-8").splitlines():
            request, lines, what, way, run, us = line.split("\t")
            before = found.setdefault((request, lines, what), {way: [] for way in WAYS})[way]
            if int(run) != len(before):
                raise ValueError(f"{name}: run {run} is out of order: {line}")
            before.append(us)
        write(name, found)
    paired: dict[Key, dict[str, list[str]]] = {}
    for line in (out / "paired.txt").read_text(encoding="utf-8").splitlines():
        _, request, lines, what, way, _, us = line.split("\t")
        paired.setdefault((request, lines, what), {way: [] for way in WAYS})[way].append(us)
    write("paired", {k: r for k, r in paired.items() if k[2] in WHAT})
    copies = {"limits": "limits.txt", "stops": "now.stops", "instructions": "instructions.txt"}
    for name, source in copies.items():
        (HERE / f"{name}.tsv").write_text((out / source).read_text(encoding="utf-8"), encoding="utf-8")
    others = [line for name in ("long", "short") for line in (out / f"{name}.txt.other").read_text(encoding="utf-8").splitlines()]
    (HERE / "other.tsv").write_text("".join(line + "\n" for line in others), encoding="utf-8")


def read(name: str) -> dict[Key, Record]:
    records: dict[Key, Record] = {}
    for line in (HERE / f"{name}.tsv").read_text(encoding="utf-8").splitlines():
        request, lines, what, *ways = line.split("\t")
        records[request, lines, what] = {w: [int(x) for x in us.split(",")] for w, us in zip(WAYS, ways, strict=True)}
    return records


def mid(r: Record, way: str) -> float:
    return statistics.median(r[way]) / 1000


def main() -> None:
    match sys.argv[1:]:
        case ["--pack", out]:
            pack(Path(out))
        case []:
            pass
        case _:
            sys.exit(__doc__)
    long_, short = read("long"), read("short")
    print("## Long evidence\n\nMedians in ms, before and now\n\n| Request | Lines | whole | ratio | left to Lean | ratio |\n| --- | ---: | ---: | ---: | ---: | ---: |")
    for name, lines in dict.fromkeys(k[:2] for k in long_):
        cells = []
        for what in WHAT[:2]:
            if r := long_.get((name, lines, what)):
                cells += [f"{mid(r, 'before'):,.0f} / {mid(r, 'now'):,.0f}", f"{mid(r, 'now') / mid(r, 'before'):.2f}"]
            else:
                cells += ["", ""]
        print(f"| {name} | {lines} | " + " | ".join(cells) + " |")
    print("\n## Sums of the medians in ms, and the range of the ratios\n\n| | Requests | before | now | ratio |\n| --- | ---: | ---: | ---: | ---: |")
    for title, records in (("long", long_), ("short", short)):
        for what in WHAT:
            if found := [r for k, r in records.items() if k[2] == what]:
                before, now = (sum(mid(r, w) for r in found) for w in WAYS)
                ratios = [mid(r, "now") / mid(r, "before") for r in found]
                print(f"| {title}, {what} | {len(found)} | {before:,.0f} | {now:,.0f} | {now / before:.3f} ({min(ratios):.2f} to {max(ratios):.2f}) |")
    print("\n## Over 100 ms slower\n")
    for (name, _, what), r in (long_ | short).items():
        if (more := mid(r, "now") - mid(r, "before")) > 100:
            print(f"- {name}, {what} ({len(r['now'])} runs): {more:,.0f} ms on {mid(r, 'before'):,.0f} ms")
    print("\n## The long ones in pairs, the way that comes first alternating\n\nMedians in ms, before and now; the median of the differences in a pair, and in how many pairs now is slower\n\n| Request | what | before | now | difference | slower |\n| --- | --- | ---: | ---: | ---: | ---: |")
    pairs = read("paired")
    for (name, _, what), r in [*pairs.items(), *read("more").items()]:
        gaps = [(n - b) / 1000 for b, n in zip(r["before"], r["now"], strict=True)]
        print(f"| {name} | {what} | {mid(r, 'before'):,.0f} | {mid(r, 'now'):,.0f} | {statistics.median(gaps):+,.0f} | {sum(gap > 0 for gap in gaps)} of {len(gaps)} |")
    for what in WHAT[:2]:
        found = [r for k, r in pairs.items() if k[2] == what]
        rounds = [sum(r["now"][i] for r in found) / sum(r["before"][i] for r in found) for i in range(len(found[0]["now"]))]
        print(f"\nAll together, {what}, now to before in each round: " + ", ".join(f"{x:.3f}" for x in rounds) + f"; median {statistics.median(rounds):.3f}")
    print("\n## Left to Lean, in instructions of the whole process\n")
    counts: dict[str, dict[str, int]] = {}
    for line in (HERE / "instructions.tsv").read_text(encoding="utf-8").splitlines():
        name, way, count = line.split("\t")
        counts.setdefault(name, {})[way] = int(count)
    for name, c in counts.items():
        print(f"- {name}: {c['before']:,} before, {c['now']:,} now, {100 * (c['now'] / c['before'] - 1):+.3f}%")
    print("\n## Under Lean's ordinary limits\n")
    for line in (HERE / "limits.tsv").read_text(encoding="utf-8").splitlines():
        name, lines, way, us, answer = line.split("\t")
        print(f"- {name}, {lines} lines, {way}: {int(us) / 1000:,.0f} ms, {answer}")
    print("\n## Other words\n")
    for line in (HERE / "other.tsv").read_text(encoding="utf-8").splitlines():
        print(f"- {line}")
    print(f"\n## Where checks stop\n\nThe same answer in {len((HERE / 'stops.tsv').read_text(encoding='utf-8').splitlines())} requests")


if __name__ == "__main__":
    main()
