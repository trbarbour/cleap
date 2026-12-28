#!/usr/bin/env python3
"""Step M159: the tables of the report.

    summary.py --pack DIR     packs the runs in DIR into the .tsv files beside this program
    summary.py                prints the tables from those

Each line of first.tsv, held.tsv, again.tsv, early.tsv and short.tsv has a request, its number of lines, and `what=microseconds,…` for each thing measured."""
import statistics
import sys
from pathlib import Path
from typing import Final

HERE = Path(__file__).resolve().parent
WAYS: Final = ["today", "packed", "picked"]
Times = dict[str, float]
Key = tuple[str, int]


def pack(out: Path) -> None:
    for name in ["first", "held", "again", "early", "short"]:
        found: dict[tuple[str, str], dict[str, list[str]]] = {}
        for line in (out / f"{name}.txt").read_text(encoding="utf-8").splitlines():
            request, lines, what, _, us = line.split("\t")
            found.setdefault((request, lines), {}).setdefault(what, []).append(us)
        text = "".join("\t".join([*key, *(f"{w}={','.join(us)}" for w, us in whats.items())]) + "\n" for key, whats in found.items())
        (HERE / f"{name}.tsv").write_text(text, encoding="utf-8")
    for name in ["usual.tsv", "memory.tsv"]:
        (HERE / name).write_text((out / name).read_text(encoding="utf-8"), encoding="utf-8")


def read(name: str) -> dict[Key, Times]:
    """The medians in milliseconds."""
    out: dict[Key, Times] = {}
    for line in (HERE / name).read_text(encoding="utf-8").splitlines():
        request, lines, *whats = line.split("\t")
        pairs = [w.split("=") for w in whats]
        out[request, int(lines)] = {w: statistics.median(map(int, us.split(","))) / 1000 for w, us in pairs}
    return out


def table(heads: list[str], rows: list[list[str]]) -> None:
    print("| " + " | ".join(heads) + " |")
    print("| --- |" + " ---: |" * (len(heads) - 1))
    for r in rows:
        print("| " + " | ".join(r) + " |")
    print()


def total(t: Times, way: str) -> float:
    return t.get("parse", 0) + t[f"whole {way}"]


def long(title: str, times: dict[Key, Times]) -> None:
    print(f"## {title}\n\nThe whole command with parsing, ms, and ratio to it\n")
    table(["Request", "Lines", *WAYS, "packed", "picked"], [
        [k[0], str(k[1]), *(f"{total(t, w):,.0f}" for w in WAYS), *(f"{total(t, w) / total(t, 'today'):.2f}" for w in WAYS[1:])] for k, t in times.items()])
    print("Its parts, ms: parsing, the request, the evidence and the rest for `today`, and the check for each\n")
    table(["Request", "parse", "request", "evidence", "rest", *(f"check {w}" for w in WAYS), "packed", "picked"], [
        [k[0], f"{t['parse']:,.0f}", *(f"{t[f'{p} today']:,.0f}" for p in ["request", "evidence", "rest"]), *(f"{t[f'check {w}']:,.0f}" for w in WAYS),
         *(f"{t[f'check {w}'] / t['check today']:.2f}" for w in WAYS[1:])] for k, t in times.items() if "check today" in t])
    print("A wrong line, the whole command, ms, once each\n")
    table(["Request", *(f"early {w}" for w in WAYS), *(f"late {w}" for w in WAYS)], [
        [k[0], *(f"{t[f'{place} {w}']:,.0f}" for place in ["early", "late"] for w in WAYS)] for k, t in times.items()])
    for k, t in times.items():
        for w in WAYS[1:]:
            for what in ["whole", "early", "late"]:
                if (more := t[f"{what} {w}"] - t[f"{what} today"]) > 100:
                    print(f"100 ms slower: {k[0]}, {what}, {w}: +{more:,.0f} on {t[f'{what} today']:,.0f}")
    print()


def short(times: dict[Key, Times]) -> None:
    print("## Short evidence\n\nThe sum of the medians, ms, and ratios to it\n")
    groups = {"1 line": range(1, 2), "2 to 5": range(2, 6), "6 to 15": range(6, 16), "all": range(1, 16)}
    for what in ["whole", "check"]:
        rows = []
        for name, sizes in groups.items():
            ts = [t for (_, n), t in times.items() if n in sizes]
            sums = {w: sum(t[f"{what} {w}"] for t in ts) for w in WAYS}
            rows.append([name, str(len(ts)), f"{sums['today']:,.0f}", *(f"{sums[w] / sums['today']:.3f}" for w in WAYS[1:])])
        table([f"Lines, {what}", "Derivations", *WAYS], rows)
    for w in WAYS[1:]:
        print(f"{w}: largest loss {max(t[f'whole {w}'] - t['whole today'] for t in times.values()):.0f} ms")
    print()


def memory() -> None:
    peaks: dict[str, dict[str, list[int]]] = {}
    for line in (HERE / "memory.tsv").read_text(encoding="utf-8").splitlines():
        name, way, kib = line.split("\t")
        peaks.setdefault(name, {}).setdefault(way, []).append(int(kib))
    print("## Memory\n\nPeak over a process that only declares the query, MiB\n")
    rows = []
    for name, found in peaks.items():
        mid = {w: statistics.median(ks) / 1024 for w, ks in found.items()}
        rows.append([name, f"{mid['load']:,.0f}", *(f"{mid[w] - mid['load']:+,.0f}" for w in WAYS)])
    table(["Request", "load, whole", *WAYS], rows)


def usual() -> None:
    print("## Lean's usual limits\n")
    said: dict[str, list[str]] = {}
    for line in (HERE / "usual.tsv").read_text(encoding="utf-8").splitlines():
        name, way, word = line.split("\t")
        said.setdefault(word, []).append(f"{name} ({way})")
    for word, names in said.items():
        print(f"- {len(names)} commands: {word}" + ("" if word == "accepted" else ": " + ", ".join(names)))
    print()


def early() -> None:
    print("## Line 0 wrong, again\n\nMedians of five, ms\n")
    table(["Request", *WAYS], [[k[0], *(f"{t[f'early {w}']:,.0f}" for w in WAYS)] for k, t in read("early.tsv").items()])


def before() -> None:
    """The run before the rule was repaired. It was stopped in the held-out set."""
    print("## The first run, whose rule overlooked long lists\n\nThe whole command with parsing, ratio to `today`\n")
    rows = []
    for name in ["first-run-1.tsv", "held-run-1.tsv"]:
        for k, t in read(name).items():
            rows.append([k[0], f"{total(t, 'today'):,.0f}", *(f"{total(t, w) / total(t, 'today'):.2f}" for w in WAYS[1:])])
    table(["Request", "today, ms", *WAYS[1:]], rows)


def main() -> int:
    if len(sys.argv) > 1:
        pack(Path(sys.argv[2]))
    long("The first set", read("first.tsv"))
    long("Held out", read("held.tsv"))
    long("Held out again, for the repaired rule", read("again.tsv"))
    early()
    before()
    short(read("short.tsv"))
    memory()
    usual()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
