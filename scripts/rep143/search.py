#!/usr/bin/env python3
"""Step REP143: is there a pair of pieces that agrees on nine tests and differs in the tenth one, `y`, with six runs?

    python3 scripts/rep143/search.py 4                 the environments with six runs that the theorem leaves open
    python3 scripts/rep143/search.py 4 --five          a control: the two that step REP132 leaves open
    python3 scripts/rep143/search.py 3 --without-yy    a control: without the ninth test there has to be a pair in each

The search is that of `scripts/rep132/search.py`, up to so many tosses on a way, and needs python-sat. `none` holds for
all pieces with so many tosses, whatever they give. It is no proof for longer pieces, and Lean doesn't check it.
"""

import argparse
import multiprocessing
import time
from typing import Optional

from runs import Label, cover, load, open_environments

solver = load("rep132", "search")

Job = tuple[Label, object, tuple[object, ...], int, bool]


def run(job: Job) -> tuple[Label, Optional[tuple[str, str]], float]:
    label, second, rests, depth, twice = job
    began = time.process_time()
    return label, solver.Search(second, rests, depth, twice).pair(), time.process_time() - began


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("depth", type=int)
    parser.add_argument("--five", action="store_true")
    parser.add_argument("--without-yy", action="store_true")
    options = parser.parse_args()
    jobs: list[Job] = [(label, solver.form_of(x2), tuple(solver.form_of(rest) for _, _, rest in cover.runs_of(x1, x2)),
                        options.depth, not options.without_yy)
                       for label, x1, x2 in open_environments(5 if options.five else 6)]
    found, spent = 0, []
    with multiprocessing.Pool() as pool:
        for label, pair, seconds in pool.imap_unordered(run, jobs):
            spent.append(seconds)
            if pair is not None:
                found += 1
                if not options.without_yy:
                    print(f"PAIR {pair[0]} {pair[1]}: {label}", flush=True)
    print(f"{len(jobs)} environments, up to {options.depth} tosses on a way: {found} with a pair, {len(jobs) - found} "
          f"none; longest {max(spent):.1f} s, together {sum(spent):.0f} s")


if __name__ == "__main__":
    main()
