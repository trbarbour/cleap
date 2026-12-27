#!/usr/bin/env python3
"""Step M129: `summary.py DIR` prints the medians of what `run.sh DIR` measured. Times in ms, heartbeats in thousands."""
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median


def main(out: Path) -> None:
    requests: dict[tuple[str, str], list[list[str]]] = defaultdict(list)
    print("Requests: the way, ms, thousand heartbeats, whether the test was replaced, the message")
    lines = [x.split("\t") for x in (out / "requests.tsv").read_text().splitlines()]
    for x in lines:
        if x[0] == "REQUEST":
            requests[x[2], x[3]].append(x)
    for (key, way), v in requests.items():
        print(f"  {key:26} {way:6} {median(int(x[4]) for x in v) / 1000:7.0f} {int(v[0][5]) / 1000:9.0f}  {v[0][6]:5}  {v[0][7][:60]}")
    print("The equation with the settled answer: finding it (ms), its size as a tree and with equal parts once, the kernel (ms, thousand heartbeats)")
    for x in lines:
        if x[0] == "PROOF":
            print(f"  {x[1]:26} {x[2]:6} " + ("none" if x[3] == "none" else f"{int(x[4]) / 1000:5.1f} {x[6]:>6} {x[7]:>5} {int(x[8]) / 1000:5.1f} {int(x[9]) / 1000:7.1f}"))
    shapes: dict[tuple[str, int, str], list[list[str]]] = defaultdict(list)
    for x in (y.split("\t") for y in (out / "shapes.tsv").read_text().splitlines()):
        shapes[x[2], int(x[3]), x[4]].append(x)
    print("Shapes: finding the proof (ms), its size as a tree and with equal parts once, the kernel (ms, thousand heartbeats)")
    for (shape, n, way), v in shapes.items():
        if v[0][5] == "none":
            print(f"  {shape:8} {n:3} {way:6} none")
            continue
        assert all(x[5] == "checked" for x in v)
        print(f"  {shape:8} {n:3} {way:6} {median(int(x[6]) for x in v) / 1000:6.2f} {float(v[0][8]):9.3g} {v[0][9]:>5} {median(int(x[10]) for x in v) / 1000:6.2f} {int(v[0][11]) / 1000:7.1f}")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
