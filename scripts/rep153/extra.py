#!/usr/bin/env python3
"""Step REP153: runs outside of the plans. OUT is the folder that plan.py filled, and each run adds a line to OUT/extra.

    python3 scripts/rep153/extra.py seeds STARTS OUT START FIRST LAST      more seeds for one start
    python3 scripts/rep153/extra.py exchange LOCAL OUT SEED NAME...        exchanges on these lists, as in stage 3 of plan.py

The start is kept, and each run has 10 million steps. The programs STARTS and LOCAL are those of plan.py. The report has these:

    seeds: f31_41_51 with 4 to 51; f11_21_31, f13_23_33, f14_24_34, f30_40_50 and f34_44_54 with 20 to 51
    exchange 1: f31_41_51.fixed.14, .38 and .7; f34_44_54.fixed.38 and .29; f14_24_34.fixed.32 and .36
    exchange 2: f31_41_51.fixed.14
"""
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def seeds(program, folder, start, first, last):
    def search(seed):
        name = f"{start}.fixed.{seed}"
        run = subprocess.run([program, "fixed", str(seed), "10000000", str(Path(folder, f"{start}.start"))], capture_output=True,
                             text=True, check=True)
        Path(folder, f"{name}.list").write_text(run.stdout)
        return {"stage": "extra", "name": name, "start": start, "way": "fixed", "seed": seed,
                "tails": len(run.stdout.split()), "step": int(run.stderr.split()[-1])}

    record(folder, search, range(int(first), int(last) + 1))


def exchange(program, folder, seed, *names):
    def change(base):
        run = subprocess.run([program, "parts", str(Path(folder, f"{base}.list")), seed, "5000", "8", "20", "200000"],
                             capture_output=True, text=True, check=True)
        name = f"{base}.x{seed}"
        Path(folder, f"{name}.list").write_text(run.stdout)
        return {"stage": "exchange", "name": name, "base": base, "seed": int(seed), "tails": len(run.stdout.split()),
                "end": run.stderr.splitlines()[-1]}

    record(folder, change, names)


def record(folder, work, items):
    with ThreadPoolExecutor(4) as pool, Path(folder, "extra").open("a") as log:
        for row in pool.map(work, items):
            print(json.dumps(row), file=log, flush=True)


if __name__ == "__main__":
    {"seeds": seeds, "exchange": exchange}[sys.argv[1]](*sys.argv[2:])
