#!/usr/bin/env python3
"""Step M32: the numbers of doc/reports/REPORT-M32.md, from the files in DIR that run.sh and Kernel.lean write.

    python3 summary.py DIR"""
import sys
from pathlib import Path
from statistics import median


def rows(path):
    return [line.split("\t") for line in path.read_text().splitlines()] if path.exists() else []


def main():
    out = Path(sys.argv[1])
    data = rows(out / "parts.out")
    print(len(data), "requests, compiled code, microseconds: median and most")
    for i, name in enumerate(["rows of a request", "search", "check", "least period (M28)", "period by growing", "hit with a set", "hit without a set"], 4):
        xs = [float(r[i]) for r in data]
        print(f"   {name:22} {median(xs):8.2f} {max(xs):8.2f}")
    for i, name in enumerate(["entry with a set", "entry without", "derivation"], 11):
        xs = [int(r[i]) for r in data]
        print(f"   words: {name:15} {median(xs):6} {max(xs):6}")
    kernel = [[int(x) for x in r[3:]] + [r[0]] for r in rows(out / "kernel.out")]
    if kernel:
        print(len(kernel), "requests in the kernel, ms: median and most")
        for i, name in enumerate(["alone", "set", "use", "other", "filed"], 1):
            print(f"   {name:6} {median(r[i] for r in kernel) / 1000:8.1f} {max(r[i] for r in kernel) / 1000:8.1f}")
        print("   values from which a set is cheaper (period, count):")
        need = sorted((r[0], next(k for k in range(1, 10000) if r[2] + k * r[3] < k * r[1])) for r in kernel)
        print("  ", {pair: need.count(pair) for pair in need})
        for r in rows(out / "kernel-periods.out"):
            alone, whole, use = (int(x) for x in r[2:5])
            print("   period", r[1], "set", whole / 1000, "ms; cheaper from", next(k for k in range(1, 100000) if whole + k * use < k * alone))


main()
