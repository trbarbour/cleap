#!/usr/bin/env python3
"""Step REP153: more seeds for one start, outside of the plans. The start is kept, and each run has 10 million steps.

    python3 scripts/rep153/extra.py STARTS OUT START FIRST LAST [JOBS]

The report's runs: f31_41_51 with the seeds 4 to 51, and f11_21_31, f13_23_33, f14_24_34, f30_40_50 and f34_44_54 with 20 to 51.
STARTS and OUT are those of plan.py. The lists go to OUT/START.fixed.SEED.list, and a line for each run to OUT/extra.
"""
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def main(program, folder, start, first, last, jobs="4"):
    out = Path(folder)

    def search(seed):
        name = f"{start}.fixed.{seed}"
        run = subprocess.run([program, "fixed", str(seed), "10000000", str(out / f"{start}.start")], capture_output=True,
                             text=True, check=True)
        (out / f"{name}.list").write_text(run.stdout)
        return {"stage": "extra", "name": name, "start": start, "way": "fixed", "seed": seed,
                "tails": len(run.stdout.split()), "step": int(run.stderr.split()[-1])}

    with ThreadPoolExecutor(int(jobs)) as pool, (out / "extra").open("a") as log:
        for row in pool.map(search, range(int(first), int(last) + 1)):
            print(json.dumps(row), file=log, flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
