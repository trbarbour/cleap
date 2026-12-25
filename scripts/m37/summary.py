#!/usr/bin/env python3
"""Step M37: the tables of doc/reports/REPORT-M37.md, from the file kernel.out in DIR.

    python3 summary.py DIR"""
import sys
from pathlib import Path
from statistics import median

KINDS = ["alone", "one", "one.use", "set", "set.use"]


def least(holds):
    """The least number from 1 on with `holds`, or None if there is none up to 10,000."""
    return next((k for k in range(1, 10001) if holds(k)), None)


def main():
    data = {}
    for line in (Path(sys.argv[1]) / "kernel.out").read_text().splitlines():
        name, period, rest, value, kind, time, nodes, different = line.split("\t")
        times, sizes = data.setdefault(name, {}).setdefault(kind, ([], set()))
        times.append(int(time) / 1000)
        sizes.add((int(nodes), int(different)))
    print("kernel, ms: median (least to most) of five; proof: nodes / different nodes")
    for name, kinds in data.items():
        print(name)
        for kind in KINDS:
            if kind in kinds:
                times, sizes = kinds[kind]
                assert len(times) == 5 and len(sizes) == 1, (name, kind)
                print(f"   {kind:8} {median(times):8.1f} ({min(times):.1f} to {max(times):.1f})   {' / '.join(map(str, *sizes))}")
        t = {kind: median(times) for kind, (times, _) in kinds.items()}
        print("   one remainder is cheaper than single derivations from", least(lambda k: t["one"] + k * t["one.use"] < k * t["alone"]), "values in it")
        if "set" in t:
            print("   the set is cheaper than single derivations from", least(lambda k: t["set"] + k * t["set.use"] < k * t["alone"]), "values")
            print("   the set is cheaper than one claim for each remainder from", least(lambda c: t["set"] < c * t["one"]), "remainders, without the uses")


main()
