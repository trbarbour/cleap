"""Step M141: reads the raw times of Runs.lean and prints the tables of the report.

    python3 -B scripts/m141/summary.py LONG SHORT
    python3 -B scripts/m141/summary.py --pack RAW > PACKED

A line of a raw file: name, lines, what, run, microseconds. A packed file has the same with one line for a request: name, lines, then `what=microseconds,…` in the order of the runs. Either form can be given. The repository has the packed ones, long.tsv and short.tsv."""

import statistics
import sys
from pathlib import Path
from typing import Final

WAYS: Final = ["list", "tree", "given", "near", "length", "shape"]
Times = dict[tuple[str, int], dict[str, float]]


Raw = dict[tuple[str, int], dict[str, list[int]]]


def raw(path: str) -> Raw:
    found: Raw = {}
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        name, lines, *rest = line.split("\t")
        times = found.setdefault((name, int(lines)), {})
        if "=" in rest[0]:
            for one in rest:
                what, us = one.split("=")
                times[what] = [int(u) for u in us.split(",")]
        else:
            what, run, u = rest
            mine = times.setdefault(what, [])
            assert int(run) == len(mine), line
            mine.append(int(u))
    return found


def pack(path: str) -> None:
    for (name, lines), times in raw(path).items():
        print("\t".join([name, str(lines), *(f"{what}={','.join(map(str, us))}" for what, us in times.items())]))


def read(path: str) -> Times:
    """Medians in ms, by request and what was timed."""
    return {key: {what: statistics.median(us) / 1000 for what, us in rest.items()} for key, rest in raw(path).items()}


def table(heads: list[str], rows: list[list[str]]) -> None:
    print("| " + " | ".join(heads) + " |\n| --- |" + " ---: |" * (len(heads) - 1))
    for row in rows:
        print("| " + " | ".join(row) + " |")
    print()


def long(times: Times) -> None:
    def ms(what: str) -> dict[tuple[str, int], float]:
        return {key: t[what] for key, t in times.items()}

    print("Reading, ms, and what every check has in it\n")
    whats = ["parse list", "elaborate list", "parse given", "elaborate given", "check load", "check store"]
    table(["Request", "Lines", *whats], [[name, str(n), *(f"{t[w]:,.1f}" for w in whats)] for (name, n), t in times.items()])
    for kind in ["check", "early", "late"]:
        print(f"Kernel, {kind}, ms\n")
        table(["Request", "Lines", *WAYS], [[name, str(n), *(f"{t[f'{kind} {w}']:,.1f}" for w in WAYS)] for (name, n), t in times.items()])
    print("Reading and checking together, ratio to `list`\n")
    total = {w: {k: ms(f"parse {e}")[k] + ms(f"elaborate {e}")[k] + ms(f"check {w}")[k] for k in times} for w in WAYS for e in ["given" if w == "given" else "list"]}
    table(["Request", "Lines", *WAYS[1:]], [[k[0], str(k[1]), *(f"{total[w][k] / total['list'][k]:.3f}" for w in WAYS[1:])] for k in times])
    for k, t in times.items():
        for w in WAYS[1:]:
            for kind in ["check", "early", "late"]:
                if (more := t[f"{kind} {w}"] - t[f"{kind} list"]) > 100:
                    print(f"100 ms slower: {k[0]}, {kind}, {w}: +{more:.0f}")


def short(times: Times) -> None:
    ways = [w for w in WAYS if w != "given"]
    groups = {"1 line": range(1, 2), "2 to 5": range(2, 6), "6 to 10": range(6, 11), "11 to 15": range(11, 16), "all": range(1, 16)}
    rows = []
    for name, sizes in groups.items():
        ts = [t for (_, n), t in times.items() if n in sizes]
        sums = {w: sum(t[f"check {w}"] for t in ts) for w in ways}
        rows.append([name, str(len(ts)), f"{sums['list']:,.0f}", *(f"{sums[w] / sums['list']:.3f}" for w in ways[1:])])
    print("\nShort derivations: the sum of the medians, ms, and ratios to it\n")
    table(["Lines", "Derivations", *ways], rows)
    for w in ways[1:]:
        ratios = sorted(t[f"check {w}"] / t["check list"] for t in times.values())
        worst = max(times.values(), key=lambda t: t[f"check {w}"] - t["check list"])
        print(f"{w}: ratio by derivation, median {statistics.median(ratios):.3f}, 99% below {ratios[int(0.99 * len(ratios))]:.3f}, most {ratios[-1]:.3f}; largest loss {worst[f'check {w}'] - worst['check list']:.1f} ms")


def main() -> int:
    if sys.argv[1] == "--pack":
        pack(sys.argv[2])
        return 0
    long(read(sys.argv[1]))
    short(read(sys.argv[2]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
