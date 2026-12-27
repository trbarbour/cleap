#!/usr/bin/env python3
"""Step M150: reads the times of Runs.lean and the memory, and prints the tables of the report.

    python3 -B scripts/m150/summary.py [LONG SHORT MEMORY]

Without arguments it reads long.tsv, short.tsv and memory.tsv beside it, which step M141's `summary.py --pack` has packed."""

import importlib.util
import statistics
import sys
from pathlib import Path
from typing import Final

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("m141", HERE / "../m141/summary.py")
assert spec and spec.loader
m141 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m141)

WAYS: Final = ["list", "packed", "thin", "packed-raw", "thin-raw"]
Key = tuple[str, int]
Times = dict[Key, dict[str, float]]


def source(way: str) -> str:
    return "thin" if way.startswith("thin") else "list"


def whole(t: dict[str, float], way: str) -> float:
    """Reading and checking."""
    return t[f"parse {source(way)}"] + t[f"elaborate {source(way)}"] + t[f"check {way}"]


def table(heads: list[str], rows: list[list[str]]) -> None:
    m141.table(heads, rows)


def long(times: Times) -> None:
    print("Reading, and what is in the checks, ms\n")
    whats = ["parse list", "parse thin", "elaborate list", "elaborate thin", "check load", "check scan", "check scan-raw"]
    table(["Request", "Lines", *whats], [[k[0], str(k[1]), *(f"{t[w]:,.0f}" for w in whats)] for k, t in times.items()])
    for kind in ["check", "early", "late"]:
        print(f"Kernel, {kind}, ms\n")
        table(["Request", "Lines", *WAYS], [[k[0], str(k[1]), *(f"{t[f'{kind} {w}']:,.0f}" for w in WAYS)] for k, t in times.items()])
    print("Kernel, ratio to `list`\n")
    table(["Request", "Lines", *WAYS[1:]], [[k[0], str(k[1]), *(f"{t[f'check {w}'] / t['check list']:.2f}" for w in WAYS[1:])] for k, t in times.items()])
    print("Reading and checking together, ms, and ratio to `list`\n")
    table(["Request", "Lines", "list, ms", *WAYS[1:]], [[k[0], str(k[1]), f"{whole(t, 'list'):,.0f}", *(f"{whole(t, w) / whole(t, 'list'):.2f}" for w in WAYS[1:])] for k, t in times.items()])
    for k, t in times.items():
        for w in WAYS[1:]:
            for kind in ["check", "early", "late"]:
                if (more := t[f"{kind} {w}"] - t[f"{kind} list"]) > 100:
                    print(f"100 ms slower: {k[0]}, {kind}, {w}: +{more:.0f}")
            if (more := whole(t, w) - whole(t, "list")) > 100:
                print(f"100 ms slower: {k[0]}, reading and checking, {w}: +{more:.0f}")


def short(times: Times) -> None:
    groups = {"1 line": range(1, 2), "2 to 5": range(2, 6), "6 to 10": range(6, 11), "11 to 15": range(11, 16), "all": range(1, 16)}
    rows = []
    for name, sizes in groups.items():
        ts = [t for (_, n), t in times.items() if n in sizes]
        sums = {w: sum(t[f"check {w}"] for t in ts) for w in WAYS}
        rows.append([name, str(len(ts)), f"{sums['list']:,.0f}", *(f"{sums[w] / sums['list']:.3f}" for w in WAYS[1:])])
    print("\nShort derivations: the sum of the medians, ms, and ratios to it\n")
    table(["Lines", "Derivations", *WAYS], rows)
    for w in WAYS[1:]:
        ratios = sorted(t[f"check {w}"] / t["check list"] for t in times.values())
        worst = max(times.values(), key=lambda t: t[f"check {w}"] - t["check list"])
        print(f"{w}: ratio by derivation, median {statistics.median(ratios):.3f}, 99% below {ratios[int(0.99 * len(ratios))]:.3f}, most {ratios[-1]:.3f}; largest loss {worst[f'check {w}'] - worst['check list']:.1f} ms")


def memory(path: Path) -> None:
    """Lines of request, way, peak in KiB."""
    peaks: dict[str, dict[str, list[int]]] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        name, way, kib = line.split("\t")
        peaks.setdefault(name, {}).setdefault(way, []).append(int(kib))
    print("\nPeak of the process over one that only loads the evidence, MiB\n")
    rows = []
    for name, found in peaks.items():
        mid = {w: statistics.median(ks) / 1024 for w, ks in found.items()}
        rows.append([name, f"{mid['load']:,.0f}", *(f"{mid[w] - mid['load']:+,.0f}" for w in WAYS)])
    table(["Request", "load, whole", *WAYS], rows)


def main() -> int:
    files = [Path(p) for p in sys.argv[1:]] or [HERE / "long.tsv", HERE / "short.tsv", HERE / "memory.tsv"]
    long(m141.read(str(files[0])))
    short(m141.read(str(files[1])))
    memory(files[2])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
