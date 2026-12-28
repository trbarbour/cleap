#!/usr/bin/env python3
"""Step REP142: the plan of the search for fewer than 1,994 tails, fixed and committed before it ran.

Question: is there a shorter list for seven fields if it starts from tight faces? Step REP90 (1,994 tails) started from
groups of renamings, and no exchange of up to four tails shortens its list. Here the start is a set of tails that serve each
demand inside some faces once: one to four faces, with all choices of the six tables of step REP62 that fit together (up to
the mirror image). These tails stay. The others are searched as in step REP90.

Measure: the number of tails, with the empty one. A list counts only if check.py finds each demand served.

Budget: 4 processors, at most 6 hours of processor time.
  1. Each start once: seed 1, 40 seconds. For a start that is its own mirror image also with this symmetry. Also the two
     sets of step REP119, where all parts with five fields are tight too.
  2. The 12 best runs, at most three for a set of missing fields: seeds 2 to 5, 120 seconds each.
  3. The 4 best lists so far, at most two for a start: 15 minutes with the start kept, and 15 minutes free, seed 1, both from
     that list.
Stop: at the end of stage 3, whatever came out. If the best list is under 1,994 the exchanges of step REP79 follow.

Known before this plan was written: three trial runs of 20 seconds for the program, with seed 1. The start with four faces gave
2,044 tails, the same with the parts of step REP119 2,104, and no start at all 2,222.

    python3 scripts/rep142/plan.py FROZEN TABLES OUT     the program, the folder of the tables (faces.py), a new folder
"""
import json
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from faces import FIELDS, families, mirror

PLAIN = "0123456"
MIRROR = "0123456,6543210r"


def text(tails):
    return " ".join("".join(str(x + 1) for x in w) for w in sorted(tails) if w)


class Run:
    def __init__(self, program, out):
        self.program, self.out = program, out

    def __call__(self, job):
        name, start, group, seed, seconds, base = job
        args = [self.program, group, str(seed), str(seconds), str(self.out / f"{start}.start")]
        done = subprocess.run(args + ([str(self.out / f"{base}.list")] if base else []), capture_output=True, text=True, check=True)
        (self.out / f"{name}.list").write_text(done.stdout)
        return {"name": name, "start": start, "group": group, "seed": seed, "seconds": seconds, "base": base,
                "tails": len(done.stdout.split())}


def best(rows, count, most, key):
    taken, out = Counter(), []
    for row in sorted(rows, key=lambda r: (r["tails"], r["name"])):
        if taken[key(row)] < most and len(out) < count:
            taken[key(row)] += 1
            out.append(row)
    return out


def main(program, tables, folder):
    out = Path(folder)
    out.mkdir()
    run = Run(program, out)
    found = families(tables)
    image = {tails: fs for fs, tails in found}
    jobs, seen, missing = [], set(), {}
    for fs, tails in found:
        other = image[mirror(tails)]
        if other in seen:
            continue
        seen.add(fs)
        name = "f" + "_".join(f"{m + 1}{b}" for m, b in fs)
        missing[name] = "".join(str(m + 1) for m, _ in fs)
        (out / f"{name}.start").write_text(" ".join(missing[name]) + "\n" + text(tails) + "\n")
        jobs.append((name + ".p", name, PLAIN, 1, 40, None))
        if other == fs:
            jobs.append((name + ".m", name, MIRROR, 1, 40, None))
    for name, parts, file in (("five2345", "2 3 4 5 16 17 67", "s_run41"), ("five123", "1 2 3 45 46 47 56 57 67", "s_run30")):
        missing[name] = name
        (out / f"{name}.start").write_text(parts + "\n" + (Path(tables) / file).read_text().strip() + "\n")
        jobs.append((name + ".p", name, PLAIN, 1, 40, None))
    (out / "none.start").write_text("\n\n")
    log = (out / "log").open("w")

    def stage(jobs):
        with ThreadPoolExecutor(4) as pool:
            rows = []
            for row in pool.map(run, jobs):
                print(json.dumps(row), file=log, flush=True)
                rows.append(row)
            return rows

    first = stage(jobs)
    second = stage([(f"{r['name']}{seed}", r["start"], r["group"], seed, 120, None)
                    for r in best(first, 12, 3, lambda r: missing[r["start"]]) for seed in range(2, 6)])
    last = best(first + second, 4, 2, lambda r: r["start"])
    stage([(r["name"] + end, start or r["start"], PLAIN, 1, 900, r["name"]) for r in last for end, start in ((".kept", None), (".free", "none"))])


if __name__ == "__main__":
    assert FIELDS == 7
    main(*sys.argv[1:])
