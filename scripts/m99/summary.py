#!/usr/bin/env python3
"""Step M99: counts and times of the runs of `m99`.

    summary.py DIR

The columns are explained in PROTOCOL.md. All but the times must be the same in the three runs."""
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median
from typing import NamedTuple

SETS = ("known", "fresh", "wide", "m45", "thousands")
KINDS = ("strong", "mixed")
WAYS = ("whole", "small", "map", "look")
COMPILED = ("search", "check", "whole", "small", "map", "look")


class Step(NamedTuple):
    kind: str
    verdict: str
    rows: int
    kept_whole: int
    kept_small: int
    lines: int
    hits: dict[str, bool]


Key = tuple[str, int]


def read(path: Path) -> dict[Key, tuple[Step, dict[str, int], tuple[int, int, int] | None]]:
    out: dict[Key, tuple[Step, dict[str, int], tuple[int, int, int] | None]] = {}
    for text in path.read_text().splitlines()[1:]:
        c = text.split("\t")
        step = Step(c[2], c[3], int(c[4]), int(c[5]), int(c[6]), int(c[7]), {w: x == "1" for w, x in zip(WAYS, c[8:12], strict=True)})
        kernel = None if c[18] == "-" else (int(c[18]), int(c[19]), int(c[20]))
        out[c[0], int(c[1])] = (step, dict(zip(COMPILED, map(int, c[12:18]), strict=True)), kernel)
    return out


def main() -> None:
    where = Path(sys.argv[1])
    for kind in KINDS:
        steps: list[tuple[Step, dict[str, float]]] = []
        kernels: list[tuple[float, float, float]] = []
        print(f"\n== {kind}")
        for name in SETS:
            runs = [read(where / f"{name}.{kind}.{k}") for k in (1, 2, 3)]
            assert all({k: v[0] for k, v in run.items()} == {k: v[0] for k, v in runs[0].items()} for run in runs), name
            here: list[tuple[Step, dict[str, float]]] = []
            for key, (step, times, kernel) in runs[0].items():
                here.append((step, {c: median(run[key][1][c] for run in runs) for c in COMPILED}))
                if kernel:
                    ks = [k for run in runs if (k := run[key][2])]
                    a, b, m = (median(k[i] for k in ks) for i in range(3))
                    kernels.append((a, b, m))
            steps += here
            report(name, len({k for k, _ in runs[0]}), here)
        report("all", 0, steps)
        by: dict[str, list[Step]] = defaultdict(list)
        for step, _ in steps:
            by[step.kind].append(step)
        for c, ss in by.items():
            print(f"  {c}: {len(ss)} steps, {sum(s.verdict == 'excluded' for s in ss)} excluded, {sum(s.verdict == 'point' for s in ss)} with a point; " +
                  ", ".join(f"{w} {sum(s.hits[w] for s in ss)}" for w in WAYS))
        mean = [sum(k[i] for k in kernels) / 1e6 / len(kernels) for i in range(3)]
        print(f"  kernel, {len(kernels)} steps, ms each: finder's {mean[0]:.2f}, carried {mean[1]:.2f}, map {mean[2]:.2f}; carried is slower than the finder's in {sum(b > a for a, b, _ in kernels)}")


def report(name: str, streams: int, steps: list[tuple[Step, dict[str, float]]]) -> None:
    def ms(c: str) -> float:
        return sum(t[c] for _, t in steps) / 1e6

    def way(w: str) -> float:
        return ms(w) + sum(t["search"] + t["check"] for s, t in steps if not s.hits[w]) / 1e6

    def mean(xs: list[int]) -> float:
        return sum(xs) / max(1, len(xs))

    ss = [s for s, _ in steps]
    print(f"  {name}: {streams} streams, {len(ss)} steps, {sum(s.verdict == 'excluded' for s in ss)} excluded; rows {mean([s.rows for s in ss]):.1f}, kept {mean([s.kept_whole for s in ss]):.1f} and "
          f"{mean([s.kept_small for s in ss]):.1f}, lines {mean([s.lines for s in ss]):.2f}")
    print("    ms: " + ", ".join(f"{c} {ms(c):.2f}" for c in COMPILED))
    print(f"    ms with the searches after failures: from new {ms('search') + ms('check'):.2f}, " + ", ".join(f"{w} {way(w):.2f}" for w in WAYS))
    good = {w: [(s, t) for s, t in steps if s.hits[w]] for w in WAYS}
    print("    us where it succeeds: " + ", ".join(f"{w} {sum(t[w] for _, t in g) / 1e3 / max(1, len(g)):.2f} of {sum(t['search'] + t['check'] for _, t in g) / 1e3 / max(1, len(g)):.2f}" for w, g in good.items()))


if __name__ == "__main__":
    main()
