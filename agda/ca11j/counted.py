#!/usr/bin/env python3
"""Step CA11J: the search by rounds with its work reported, compiled (doc/trace/CA11J.md). Run by hand, about a minute; the study's check covers
the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca11j/counted.py'

1. For small searches, on both stores and all four pairs, each reply has the answers, transitions and status that a model written here
   expects, whether the client holds its session or keeps the sum of the transitions alone. `more-in` gives the same answers and status.
2. No proof is compiled into the client.
3. GHC counts the transitions, in a build without its optimiser: the counted request makes as many as `more-in`, and resuming makes
   the saved ones once.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import importlib.util
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("ca10f", HERE / "ca10f" / "run.py")
assert spec and spec.loader
f = importlib.util.module_from_spec(spec)
sys.modules["ca10f"] = f
spec.loader.exec_module(f)


def fail(message: str) -> NoReturn:
    sys.exit(f"ca11j counted: {message}")


# The model: one list of transitions, and no store -------------------------------------------------------------------------------

@dataclass(frozen=True)
class Tree:
    """`hidden`: one answer, and beside each choice on the way to it a tree of height 40 that only fails. `failing`: such a tree.
    `flood`: a complete tree of answers 1."""
    kind: str
    height: int

    def sides(self) -> "tuple[Tree, Tree]":
        return Tree("failing", 40) if self.kind == "hidden" else Tree(self.kind, self.height - 1), Tree(self.kind, self.height - 1)


ANSWER: Final[dict[str, int | None]] = {"hidden": 0, "flood": 1, "failing": None}
TREES: Final = {"h": "hidden", "c": "flood"}


@dataclass(frozen=True)
class Event:
    """A transition: a step in the tree, perhaps with an answer, or the opening of a round."""
    answer: int | None
    opening: bool = False


def events(tree: str, n: int, first: int) -> Iterator[Event]:
    pending, waiting = [(Tree(TREES[tree], n), first)], []
    while True:
        while pending:
            here, fuel = pending.pop()
            if here.height == 0:
                yield Event(ANSWER[here.kind])
                continue
            left, right = here.sides()
            if fuel:
                pending += [(right, fuel - 1), (left, fuel - 1)]
            else:
                waiting.append((left, right))
            yield Event(None)
        if not waiting:
            return
        pending, waiting = [(side, 0) for left, right in reversed(waiting) for side in (right, left)], []
        yield Event(None, opening=True)


def model(way: str, tree: str, n: int, first: int, wanted: int, quota: int, times: int) -> tuple[str, int]:
    """What is printed, and the transitions but for openings, those made again included."""
    coming = events(tree, n, first)
    held, text, made, advances = next(coming, None), "", 0, 0
    for _ in range(times):
        given: list[int] = []
        used = 0
        advances += made if way == "s" else 0
        while len(given) < wanted and used < quota and held is not None:
            given += [] if held.answer is None else [held.answer]
            used, made, advances = used + 1, made + (not held.opening), advances + (not held.opening)
            held = next(coming, None)
        text += "".join(f"{v} " for v in given) + f"; {0 if way == 'm' else used} {'exhausted' if held is None else 'cut'}\n"
    return text, advances


# The checks ---------------------------------------------------------------------------------------------------------------------

def pages(program: Path) -> None:
    # Written by hand. The tree c of height 1 waits (1), a round opens (2), and there are two equal answers (3, 4).
    work = [("hllc 1 0 1 9 3", "1 ; 3 cut\n1 ; 1 exhausted\n; 0 exhausted\n"), ("slcc 1 0 1 9 3", "1 ; 3 cut\n1 ; 1 exhausted\n; 0 exhausted\n"),
            ("mccc 1 0 2 3 2", "1 ; 0 cut\n1 ; 0 exhausted\n"), ("sxlc 1 0 1 9 3", "not a request\n"), ("sllc 1 0 1 9", "not a request\n")]
    for way, one, other, tree in product("hsm", "lc", "lc", TREES):
        for (n, first), (wanted, quota) in product(((0, 0), (1, 0), (2, 0), (3, 0), (3, 2), (4, 1)), ((1, 99), (2, 5), (3, 1), (0, 9), (9, 0))):
            times = 2 if tree == "h" else 5
            quota = min(quota, 30) if tree == "h" else quota        # what is beside the hidden answer has 2^40 leaves
            work.append((f"{way}{one}{other}{tree} {n} {first} {wanted} {quota} {times}", model(way, tree, n, first, wanted, quota, times)[0]))

    def compare(item: tuple[str, str]) -> None:
        sample = f.run(program, item[0])
        if sample is None or sample.output != item[1]:
            fail(f"'{item[0]}' prints {sample and sample.output[:300]!r}; expected {item[1][:300]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    print(f"replies: {len(work)} runs printed what is expected")


def counts(program: Path) -> None:
    print("search | client | stores | transitions that GHC counted | expected")
    for (tree, n, wanted, quota, times), way, (one, other) in product((("c", 8, 20, 1000, 13), ("h", 8, 1, 60, 8)), "mhs", product("lc", "lc")):
        if way != "s" and one != other:
            continue
        want = model(way, tree, n, 0, wanted, quota, times)
        done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=f"{way}{one}{other}{tree} {n} 0 {wanted} {quota} {times}\n", cwd=program.parent, capture_output=True, text=True, timeout=300)
        lines = (program.parent / "Counted.prof").read_text().split("COST CENTRE")[-1].splitlines()
        found = [re.match(r"\s*du?_advance_\d+\s+MAlonzo\.Code\.CA1(?:4G|7D)\.Machine\s.*?\s(\d+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
        made = sum(int(m[2]) for m in found if m)
        print(f"{tree} {n} | {({'m': 'more-in', 'h': 'counted, holds', 's': 'counted, keeps the sum'})[way]} | {one}{other} | {made} | {want[1]}")
        if done.returncode != 0 or (done.stdout, made) != want:
            fail(f"{way}{one}{other}{tree} {n}: {made} transitions, {done.stdout[-300:]!r}, {done.stderr[-300:]}")


PROOFS: Final = ("CA11J/RoundsCountedCertified", "CA11J/RoundsCountedControls", "CA11J/RoundsCertified", "CA11J/RoundsStoresCertified", "CA19J", "CA20I/Exact", "CA20J", "CA20K", "CA21A/Exact", "CA21B",
                 "CA21C", "CA14G/Demand", "CA10A/Answers", "Cubical")


def build(root: Path, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Counted.agda"],
                          cwd=root / "ca11j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Counted"


def main() -> None:
    if len(sys.argv) != 1:
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca11j"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = build(root, "out")
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [m for m in PROOFS if (code / m).exists() or (code / f"{m}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        pages(program)
        counts(build(root, "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
