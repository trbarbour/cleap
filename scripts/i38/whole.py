#!/usr/bin/env python3
"""Step I38: both ways on the whole library, from the pruned store of one green build.

    scripts/i38/whole.py WORK [--rounds N]

WORK holds a/tree and b/tree, two worktrees of one commit without .lake, and a/pruned and b/pruned, two stores that a build
and pruning of each way left (no file shared); times go to WORK/rounds.jsonl, one line for each run. Needs the toolchain on
PATH, zstd, 6 GB beside the stores and a quiet machine.

Two scenarios: `hits` (every output in the store) and `partial` (the records of the modules that read the whole library are
missing, as after every landing). A round runs both ways, in turn first; then the two stores must be the same by path and
content, and each must serve a clean consumer. The first difference ends the run with exit 1.
"""
from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
import time
from collections.abc import Callable
from pathlib import Path
from typing import Final, TypeVar

import arms

sys.path.insert(0, str(arms.SCRIPTS / "i37"))
import landing_path  # noqa: E402  (step I37's list of the modules that read the whole library)

SCENARIOS: Final = ("hits", "partial")
T = TypeVar("T")


def timed(act: Callable[[], T]) -> tuple[T, float]:
    began = time.monotonic()
    return act(), round(time.monotonic() - began, 2)


def clean(tree: Path) -> None:
    shutil.rmtree(tree / ".lake", ignore_errors=True)


def whole_library(tree: Path) -> list[str]:
    """The input hashes of the modules that read the whole library, from the traces of a build of `tree`."""
    lib = tree / ".lake/build/lib/lean"
    return [json.loads(p.read_text(encoding="utf-8"))["depHash"] for p in sorted(lib.rglob("*.trace"))
            if landing_path.WHOLE_TREE.match(".".join(p.relative_to(lib).with_suffix("").parts))]


def pack(store: Path, to: Path) -> int:
    """As the build job publishes it."""
    subprocess.run(["tar", "--zstd", "-cf", str(to), "-C", str(store), "."], check=True)
    return to.stat().st_size


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("work", type=Path)
    parser.add_argument("--rounds", type=int, default=3)
    args = parser.parse_args()
    work: Path = args.work.resolve()
    tree = {arm: work / arm / "tree" for arm in arms.ARMS}
    for t in tree.values():
        clean(t)
    assert arms.compare(work / "a" / "pruned", work / "b" / "pruned").none, "the two ways begin with different stores"
    code, text = arms.consume(tree["a"], work / "a" / "pruned")
    assert code == 0, text[-2000:]
    left_out = whole_library(tree["a"])
    clean(tree["a"])
    assert left_out
    with (work / "rounds.jsonl").open("a", encoding="utf-8") as out:
        for scenario in SCENARIOS:
            for n in range(args.rounds):
                for arm in arms.ARMS if n % 2 == 0 else reversed(arms.ARMS):
                    store = work / arm / "run"
                    _, setup = timed(lambda: arms.fresh_copy(work / arm / "pruned", store))
                    if scenario == "partial":
                        for k in left_out:
                            next(store.glob(f"outputs/*/{k}.json")).unlink()
                    x = arms.run(arm, tree[arm], store, work / arm)
                    assert x.green, x.text[-3000:]
                    assert bool(x.built) == (scenario == "partial"), x.built
                    clean(tree[arm])
                    size, packing = timed(lambda: pack(store, work / arm / "store.tar.zst"))
                    (code, text), consumer = timed(lambda: arms.consume(tree[arm], store))
                    clean(tree[arm])
                    print(json.dumps({"scenario": scenario, "round": n, "arm": arm, "compiled": len(x.built), "copy": setup,
                                      **{k: round(v, 2) for k, v in x.seconds.items()}, "list_bytes": x.list_bytes, "pack": packing,
                                      "packed_bytes": size, "consumer": consumer, "consumer_exit": code}), file=out, flush=True)
                    if code != 0:
                        print(f"{scenario} {n} {arm}: a clean consumer would build:\n{text[-3000:]}")
                        return 1
                found = arms.compare(work / "a" / "run", work / "b" / "run")
                if not found.none:
                    print(f"{scenario} {n}: the stores differ: {found}")
                    return 1
                print(f"{scenario} {n}: the stores are the same", flush=True)
                for arm in arms.ARMS:
                    shutil.rmtree(work / arm / "run")
    return 0


if __name__ == "__main__":
    sys.exit(main())
