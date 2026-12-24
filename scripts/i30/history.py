#!/usr/bin/env python3
"""Step I30: the census over the whole history of `main`, to count what an advisory check would have said. Reads commits only.

    scripts/i30/history.py [REV]      Markdown; REV: the baseline. A full clone is needed. Exit 1 if a commit can't be read

For each landing on `main` (first parents), and for the head of each branch as it landed (second parents), the findings against
the commit before it. A finding on a head is what an author would have been told; one on `main` is what got through.
"""
from __future__ import annotations

import argparse
import re
import statistics
import sys
import time
from pathlib import Path
from typing import Final

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import census as cs     # noqa: E402

BASELINE: Final = "fc3044219e04c35b14e88c5f5226a5a1c39301d9"
ROOT: Final = str(Path(__file__).resolve().parents[2])


def main() -> int:
    a = argparse.ArgumentParser()
    a.add_argument("rev", nargs="?", default=BASELINE)
    o = a.parse_args()
    log = cs.git(ROOT, "log", "--first-parent", "--reverse", "--format=%H %P%x09%s", o.rev).decode().splitlines()
    known: dict[str, str] = {}
    unread: list[str] = []
    seconds: list[float] = []

    def look(sha: str) -> cs.Census | None:
        t = time.perf_counter()
        try:
            c = cs.census(cs.read_tree(ROOT, sha, known))
        except cs.Unknown as e:
            unread.append(f"{sha[:10]}: {e}")
            return None
        seconds.append(time.perf_counter() - t)
        return c

    print("| Landing | On | Introduced | Kind |\n|---|---|---|---|")
    before: cs.Census | None = None
    landings = heads = 0
    for l in log:
        shas, subject = l.split("\t", 1)
        sha, *parents = shas.split()
        name = m.group(0) if (m := re.search(r"#\d+", subject)) else sha[:10]
        now = look(sha)
        landings += now is not None
        for where, c in (("the branch", look(parents[1]) if len(parents) > 1 else None), ("main", now)):
            heads += where == "the branch" and c is not None
            if c is None:
                continue
            if before is None:
                new = tuple(c.findings())
            else:
                change = cs.compare(before, c, cs.renames(ROOT, before.rev, c.rev))
                new = change.new
                if where == "main" and change.gone:
                    print(f"| {name} | {where} | no more: {', '.join(change.gone)} | |")
            for kind in ("OMISSION", "STRAY"):
                if paths := [p for p in new if c.findings()[p] == kind]:
                    print(f"| {name} | {where} | {', '.join(paths)} | {kind} |")
        before = now or before
    print(f"\n{landings} landings and {heads} branch heads read; {statistics.median(seconds):.2f} s for one at the median, {max(seconds):.2f} s at most.")
    print(f"Not read: {len(unread)}." + "".join(f"\n- {u}" for u in unread))
    return int(bool(unread))


if __name__ == "__main__":
    sys.exit(main())
