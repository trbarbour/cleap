#!/usr/bin/env python3
"""Step REP153: a second plan, fixed after the results of plan.py and before its own runs.

Why: plan.py chose 8 starts by their three seeds in stage 1. The start of step REP142 (f31_41_51) wasn't among them: its best
list had 2,025 tails. 48 further seeds, outside of the plan, then gave 1,989, 1,992 and 1,994 on it, shorter than all lists of
the 8 starts. So three seeds are too few to judge a start, and the other 50 are still under-sampled.

  5. The 50 other starts, each kept, seeds 4 to 19, 10 million steps. 800 runs.
  6. Those with a list of 2,000 tails or fewer: seeds 20 to 51.
  7. Exchanges as in stage 3 on the 40 shortest different lists of stages 5 and 6.

Stop after stage 7, whatever came out. About 8 hours of processor time.

    python3 scripts/rep153/again.py STARTS LOCAL OUT [JOBS]

OUT is the folder that plan.py filled. The 48 further seeds of f31_41_51 are those of extra.py.
"""
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def main(program, local, folder, jobs="4"):
    out = Path(folder)
    done = [json.loads(line) for line in (out / "log").read_text().splitlines()]
    taken = {r["start"] for r in done if r["stage"] == 2} | {"f31_41_51"}
    starts = [p.stem for p in sorted(out.glob("*.start")) if p.stem not in taken]
    assert len(starts) == 50
    log = (out / "again").open("x")

    def stage(number, work, items):
        with ThreadPoolExecutor(int(jobs)) as pool:
            rows = []
            for row in pool.map(work, items):
                print(json.dumps({"stage": number} | row), file=log, flush=True)
                rows.append(row)
            return rows

    def search(item):
        start, seed = item
        name = f"{start}.fixed.{seed}"
        run = subprocess.run([program, "fixed", str(seed), "10000000", str(out / f"{start}.start")], capture_output=True,
                             text=True, check=True)
        (out / f"{name}.list").write_text(run.stdout)
        return {"name": name, "start": start, "way": "fixed", "seed": seed, "tails": len(run.stdout.split()),
                "step": int(run.stderr.split()[-1])}

    def exchange(row):
        run = subprocess.run([local, "parts", str(out / f"{row['name']}.list"), "1", "5000", "8", "20", "200000"],
                             capture_output=True, text=True, check=True)
        name = row["name"] + ".x1"
        (out / f"{name}.list").write_text(run.stdout)
        return {"name": name, "base": row["name"], "seed": 1, "tails": len(run.stdout.split()),
                "end": run.stderr.splitlines()[-1]}

    rows = stage(5, search, [(s, seed) for seed in range(4, 20) for s in starts])
    good = [s for s in starts if any(r["start"] == s and r["tails"] <= 2000 for r in rows)]
    rows += stage(6, search, [(s, seed) for seed in range(20, 52) for s in good])
    seen, best = set(), []
    for row in sorted(rows, key=lambda r: (r["tails"], r["name"])):
        tails = frozenset((out / f"{row['name']}.list").read_text().split())
        if tails not in seen and len(best) < 40:
            seen.add(tails)
            best.append(row)
    stage(7, exchange, best)


if __name__ == "__main__":
    main(*sys.argv[1:])
