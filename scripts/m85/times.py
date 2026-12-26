#!/usr/bin/env python3
"""Step M85: what the reported numbers and the model say about time. `times.py DIR` reads DIR/held.WAY.K for K = 1 to 5 and DIR/held.model."""
import statistics as st
import sys
from pathlib import Path


def main() -> None:
    out = Path(sys.argv[1])
    model = [line.rstrip("\n").split("\t") for line in (out / "held.model").open()]
    times: dict[str, list[float]] = {}
    for way in ("m63", "m75", "m51"):
        runs = [[int(line.split("\t")[1]) for line in (out / f"held.{way}.{k}").open()] for k in range(1, 6)]
        times[way] = [st.median(r) / 1000 for r in zip(*runs, strict=True)]
        totals = [sum(r) / 1e6 for r in runs]
        print(f"{way}: {sum(times[way]) / 1000:.0f} ms by medians, runs {min(totals):.0f} to {max(totals):.0f} ms")
    ratio = [b / a for a, b in zip(times["m75"], times["m51"], strict=True)]
    for part in ("first", "second"):
        r = [x for x, m in zip(ratio, model, strict=True) if m[4] == part]
        print(f"m51 / m75, answered in the {part} part: {len(r)} requests, median {st.median(r):.2f}, tenths {st.quantiles(r, n=10)[0]:.2f} to {st.quantiles(r, n=10)[8]:.2f}")
    both = [[sum(p) for p in zip(*([int(x) for x in t.split(",")] for t in m[6:8] if t != "-"), strict=True)] for m in model]
    names = ("tables", "pivots", "cells", "points", "offers", "divisors", "replays", "lines")
    print("totals:", ", ".join(f"{n} {sum(b[i] for b in both)}" for i, n in enumerate(names)))
    t = times["m63"]
    for i, n in enumerate(names):
        print(f"time of m63 against {n}: rank correlation {st.correlation(t, [b[i] for b in both], method='ranked'):.3f}, correlation "
              f"{st.correlation(t, [b[i] for b in both]):.3f}")
    for n, i in (("reported step", 1), ("entry", 2)):
        for part in ("first", "second"):
            each = [1000 * x / b[i] for x, b, m in zip(t, both, model, strict=True) if b[1] >= 5 and m[4] == part]
            q = st.quantiles(each, n=10)
            print(f"ns for each {n}, {part} part: {len(each)} requests with 5 steps or more, median {st.median(each):.0f}, tenths {q[0]:.0f} to {q[8]:.0f}")
    # Two requests with the same report and different times: the widest pair among those with 20 steps or more.
    groups: dict[str, list[tuple[float, str, str]]] = {}
    for x, m, b in zip(t, model, both, strict=True):
        if b[1] >= 20:
            groups.setdefault(m[3], []).append((x, m[0], ",".join(map(str, b))))
    low, high = max(((min(g), max(g)) for g in groups.values() if len(g) > 1), key=lambda p: p[1][0] / p[0][0])
    print(f"same report, least and most time: {low} and {high}")


if __name__ == "__main__":
    main()
