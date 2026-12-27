#!/usr/bin/env python3
"""Step M124: the time of the compiled search, for each request the median of three runs.

    times.py DIR SET..."""
import sys
from pathlib import Path


def main() -> None:
    where = Path(sys.argv[1])
    everything: dict[str, list[int]] = {}
    for name in sys.argv[2:]:
        runs = [[text.rstrip("\n").split("\t") for text in (where / f"{name}.time.{k}").open()] for k in (1, 2, 3)]
        here: dict[str, list[int]] = {}
        for lines in zip(*runs, strict=True):
            assert len({(x[0], x[1]) for x in lines}) == 1, lines
            here.setdefault(lines[0][1], []).append(sorted(int(x[2]) for x in lines)[1])
        print(f"  {name}: ms", ", ".join(f"{way} {sum(xs) / 1000:.0f}" for way, xs in here.items()))
        for way, xs in here.items():
            everything.setdefault(way, []).extend(xs)
    for way, xs in everything.items():
        xs.sort()
        print(f"  {way:8} all {sum(xs) / 1000:.0f} ms; median {xs[len(xs) // 2]} µs, 95% {xs[len(xs) * 95 // 100]}, 99% {xs[len(xs) * 99 // 100]}, most {xs[-1]}")


if __name__ == "__main__":
    main()
