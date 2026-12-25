#!/usr/bin/env python3
"""Step I38: the whole library compiled from an empty store, once each way, compared by content.

    scripts/i38/cold.py build WORK a|b       (about 20 minutes, 4 cores; runs one way)
    scripts/i38/cold.py compare WORK         (prunes copies of both stores, compares them, and leaves WORK/a|b/pruned)

WORK holds a/tree and b/tree, two worktrees of one commit without .lake. Exit 1 if either build was red or the stores differ.
"""
from __future__ import annotations

import subprocess
import sys
import time
from pathlib import Path

import arms
import lake_live


def build(work: Path, arm: arms.ArmName) -> int:
    tree, store = work / arm / "tree", work / arm / "cold"
    store.mkdir()
    lake_live.begin(work / arm / "cold.token", tree / ".lake/build")
    listed = ["-o", str(work / arm / "live.jsonl")] if arm == "a" else []
    began = time.monotonic()
    with (work / arm / "cold.txt").open("w", encoding="utf-8") as log:
        status = subprocess.run(["lake", "build", "--wfail", *listed], cwd=tree, env=arms.environment(store), stdout=log,
                                stderr=subprocess.STDOUT).returncode
    print(f"{arm}: exit {status} after {time.monotonic() - began:.0f} s")
    (work / arm / "cold.status").write_text(str(status), encoding="utf-8")
    return status


def compare(work: Path) -> int:
    status = {arm: int((work / arm / "cold.status").read_text(encoding="utf-8")) for arm in arms.ARMS}
    if any(status.values()):
        print(f"nothing compared: the builds ended with {status}, and a red build shows nothing, whichever way it ran")
        return 1
    pruned = {arm: arms.fresh_copy(work / arm / "cold", work / arm / "pruned") for arm in arms.ARMS}
    subprocess.run([sys.executable, str(arms.SCRIPTS / "prune-lake-cache.py"), str(pruned["a"]), str(work / "a" / "live.jsonl")], check=True)
    began = time.monotonic()
    live = lake_live.collect(work / "b" / "cold.token", work / "b" / "tree/.lake/build", status["b"])
    print(f"collected {len(live)} inputs in {time.monotonic() - began:.2f} s")
    print("kept {} mappings and {} files; dropped {} and {}".format(*lake_live.prune(pruned["b"], live)))
    built = {arm: sorted(arms.built((work / arm / "cold.txt").read_text(encoding="utf-8"))) for arm in arms.ARMS}
    found = arms.compare(pruned["a"], pruned["b"])
    print(f"compiled: {len(built['a'])} and {len(built['b'])}, {'the same targets' if built['a'] == built['b'] else 'DIFFERENT targets'}")
    print("the stores are the same, by path and content" if found.none else f"the stores DIFFER: {found}")
    return 0 if found.none and built["a"] == built["b"] else 1


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["build", work, ("a" | "b") as arm]:
            sys.exit(build(Path(work).resolve(), arm))
        case ["compare", work]:
            sys.exit(compare(Path(work).resolve()))
        case _:
            sys.exit(__doc__)
