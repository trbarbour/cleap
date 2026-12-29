#!/usr/bin/env python3
"""Step REP153: the plan of a search from starts with three tight parts, fixed and committed before it ran.

Questions: does it help to keep the start? Which of the 59 starts with three tight parts give short lists? Is there a list
with fewer than the 1,988 tails of step REP142?

Known before: step REP142 ran each start for 40 seconds with one seed, and only the best got more. Two trial runs of 60 million
steps on its best start (parts without 3, 4 and 5, table 1 each) found their best lists of 2,065 and 2,025 in the first 4 million
steps. Some runs of 3 to 6 million gave 2,041 to 2,124. So here each run is short and there are many seeds. Budgets are steps, not seconds: all runs can be repeated exactly.

  0. Control: the list of step REP142 passes check.py.
  1. All 59 starts, each fixed, released from the first step, and released after half of the steps. Seeds 1 to 3, 10 million
     steps each. 531 runs.
  2. The 8 starts whose shortest list in stage 1 is shortest (then the second shortest list, then the name), in the way that
     has the lower median over all of stage 1. Seeds 4 to 51. 384 runs.
  3. Exchanges on the 100 shortest different lists: `parts` of step REP79, seed 1, 5,000 parts of 8 to 20 tails, limit 200,000.
  4. The same on the 5 shortest of these, seeds 2 to 4, 40,000 parts of 10 to 25 tails, limit 100,000.

No exchanges of up to four tails are tried one by one: step REP142 did all of these, and `parts` has them inside.

Measure: the number of tails, with the empty one. Reported: all lengths for each way and each start, the step of the last
improvement, how many different lists there are, and how many tails the best lists have in common.
Stop: after stage 4, whatever came out. About 8 hours of processor time.

    python3 scripts/rep153/plan.py STARTS LOCAL TABLES OUT [JOBS]

STARTS and LOCAL are the programs starts.rs and scripts/rep79/local.rs, TABLES the folder of scripts/rep142/tables.lean.txt, OUT a
new folder.
"""
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import median

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rep142"))
from faces import families, mirror  # noqa: E402

WAYS = ("fixed", "released", "half")
STEPS = 10_000_000


def text(tails):
    return " ".join("".join(str(x + 1) for x in w) for w in sorted(tails) if w)


def main(program, local, tables, folder, jobs="4"):
    out = Path(folder)
    out.mkdir()
    log = (out / "log").open("w")

    def stage(number, work, items):
        with ThreadPoolExecutor(int(jobs)) as pool:
            rows = []
            for row in pool.map(work, items):
                print(json.dumps({"stage": number} | row), file=log, flush=True)
                rows.append(row)
            return rows

    def search(item):
        start, way, seed = item
        name = f"{start}.{way}.{seed}"
        done = subprocess.run([program, way, str(seed), str(STEPS), str(out / f"{start}.start")], capture_output=True, text=True,
                              check=True)
        (out / f"{name}.list").write_text(done.stdout)
        return {"name": name, "start": start, "way": way, "seed": seed, "tails": len(done.stdout.split()),
                "step": int(done.stderr.split()[-1])}

    def exchange(item):
        base, seed, parts, low, high, limit = item
        name = f"{base}.x{seed}"
        done = subprocess.run([local, "parts", str(out / f"{base}.list"), *map(str, (seed, parts, low, high, limit))],
                              capture_output=True, text=True, check=True)
        (out / f"{name}.list").write_text(done.stdout)
        return {"name": name, "base": base, "seed": seed, "tails": len(done.stdout.split()), "end": done.stderr.splitlines()[-1]}

    def shortest(rows, count):
        seen, best = set(), []
        for row in sorted(rows, key=lambda r: (r["tails"], r["name"])):
            tails = frozenset((out / f"{row['name']}.list").read_text().split())
            if tails not in seen and len(best) < count:
                seen.add(tails)
                best.append(row)
        return best

    found = families(tables)
    image = {tails: fs for fs, tails in found}
    starts, seen = [], set()
    for fs, tails in found:
        if len(fs) != 3 or image[mirror(tails)] in seen:
            continue
        seen.add(fs)
        name = "f" + "_".join(f"{m + 1}{b}" for m, b in fs)
        (out / f"{name}.start").write_text(" ".join(str(m + 1) for m, _ in fs) + "\n" + text(tails) + "\n")
        starts.append(name)
    assert len(starts) == 59

    first = stage(1, search, [(s, way, seed) for seed in range(1, 4) for s in starts for way in WAYS])
    way = min(WAYS, key=lambda w: median(r["tails"] for r in first if r["way"] == w))
    order = sorted(starts, key=lambda s: (sorted(r["tails"] for r in first if r["start"] == s)[:2], s))
    second = stage(2, search, [(s, way, seed) for seed in range(4, 52) for s in order[:8]])
    third = stage(3, exchange, [(r["name"], 1, 5000, 8, 20, 200_000) for r in shortest(first + second, 100)])
    stage(4, exchange, [(r["name"], seed, 40_000, 10, 25, 100_000) for seed in (2, 3, 4) for r in shortest(third, 5)])


if __name__ == "__main__":
    main(*sys.argv[1:])
