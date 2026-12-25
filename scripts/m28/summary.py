#!/usr/bin/env python3
"""Step M28: the counts of doc/reports/REPORT-M28.md, from the files that Reuse.lean and Replay.lean write.

    python3 summary.py DIR [--freeze]

With --freeze it writes sets.tsv, otherwise it compares with it."""
import sys
from collections import Counter
from pathlib import Path
from statistics import median


def rows(path):
    return [line.split("\t") for line in path.read_text().splitlines()]


def main():
    out, here = Path(sys.argv[1]), Path(__file__).parent
    sets = rows(out / "sets.out")
    frozen = "".join(f"{r[0]}\t{r[1]}\t{r[5]}\t{r[9]}\n" for r in sets)
    if "--freeze" in sys.argv:
        (here / "sets.tsv").write_text(frozen)
    elif (here / "sets.tsv").read_text() != frozen:
        sys.exit("sets.tsv has other sets")
    print(len(sets), "sets; rounding, rows of the equation that are named, direction:")
    for key, count in sorted(Counter((r[2], r[3], r[6]) for r in sets).items()):
        print("  ", *key, count)
    print("with a hole up to 100:", sum(r[8] != "0" for r in sets))
    print("rounded:")
    for r in sets:
        if r[2] != "never":
            print("  ", r[0], "at", r[1], r[3], "product", r[4], "period", r[5], r[6], r[7], "up to 100")
    print("values up to 100 in a set, median:", median(int(r[7]) for r in sets), " only one:", sum(r[7] == "1" for r in sets))

    near = Counter()
    for name, value, cells in rows(out / "near.out"):
        for cell in cells.split():
            near[cell[-2:], cell[:-2] == value] += 1
    print("values 0 to 20 (in the set y/n, search found f, missed m, stopped s; the recorded value itself?):")
    for key, count in sorted(near.items()):
        print("  ", *key, count)

    replay = out / "replay.out"
    if replay.exists():
        data = [(r[2], int(r[3]), int(r[4]), int(r[5]), int(r[6]), int(r[7]), int(r[8])) for r in rows(replay)]
        assert len(data) == len(sets) and all(count > 0 for _, _, _, count, _, _, _ in data)
        print("kernel, whole set, ms: median", median(d[2] for d in data) / 1000, "most", max(d[2] for d in data) / 1000,
              "sum", sum(d[2] for d in data) / 1e6, "s")
        print("kernel, single values up to 20:", sum(d[3] for d in data), "theorems, sum", sum(d[4] for d in data) / 1e6, "s, median of one",
              median(d[4] / d[3] for d in data) / 1000, "ms")
        print("whole set against one value, median ratio:", round(median(d[2] / (d[4] / d[3]) for d in data), 2))
        print("cheaper than single values with 2 or more:", sum(d[2] < d[4] for d in data if d[3] > 1), "of", sum(d[3] > 1 for d in data))
        print("characters: one certificate, median", median(d[5] for d in data), "most", max(d[5] for d in data), "sum", sum(d[5] for d in data),
              "; single derivations, sum", sum(d[6] for d in data))
        for d in data:
            if d[1] > 1:
                print("   period", d[1], "ms", d[2] / 1000, "single", d[3], d[4] / 1000, "characters", d[5], d[6])


main()
