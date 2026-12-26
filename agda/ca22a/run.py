#!/usr/bin/env python3
"""Step CA22A: two ways back to a saved place, compiled (doc/trace/CA22A.md). Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca22a/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22a/run.py measure DIRECTORY'   # part 4: raw.csv and measured.txt

1. From every place of small searches, and from two past the end, both ways print the page that a model written here expects.
2. No proof is compiled into the client.
3. GHC counts, in a build without its optimiser, the transitions of the search and the answers that are put in order. Both ways make
   the same transitions, and neither puts an old answer in order. Two wrong ways do, and one of them prints the right page.
4. Time, allocation and the most live data. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import islice
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("ca10f", HERE / "ca10f" / "run.py")
assert spec and spec.loader
f = importlib.util.module_from_spec(spec)
sys.modules["ca10f"] = f
spec.loader.exec_module(f)


def fail(message: str) -> NoReturn:
    sys.exit(f"ca22a: {message}")


def sampled(program: Path, request: str, options: tuple[str, ...] = ()) -> "f.Sample":      # type: ignore[name-defined]
    sample = f.run(program, request, options)
    if sample is None:
        fail(f"'{request}' failed or was stopped by a limit")
    return sample


# The model ----------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Tree:
    """`hidden`: one answer, and beside each choice on the way to it a tree of height 40 that only fails. `failing`: such a tree.
    `flood`: a complete tree of answers 1. `again`: a complete tree, and at the end of each path its first choice again."""
    kind: str
    height: int
    value: int = 0
    first: int | None = None        # the side taken at the first choice

    def sides(self) -> "tuple[Tree, Tree]":
        match self.kind:
            case "hidden":
                return Tree("failing", 40), Tree("hidden", self.height - 1)
            case "again":
                left, right = (Tree("again", self.height - 1, 2 * self.value + side, side if self.first is None else self.first) for side in (0, 1))
                return left, right
            case _:
                return (Tree(self.kind, self.height - 1),) * 2

    def leaf(self) -> list[int | None]:
        """What each transition at a leaf gives."""
        match self.kind:
            case "hidden":
                return [0]
            case "flood":
                return [1]
            case "again":
                return [0] if self.first is None else [None, 2 * self.value + self.first]
            case _:
                return [None]


TREES: Final = {"h": "hidden", "c": "flood", "k": "again"}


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
                yield from map(Event, here.leaf())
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


@dataclass(frozen=True)
class Expected:
    old: list[int]        # the answers before the place
    page: str
    advances: int         # transitions up to the end of the page, without openings


def model(tree: str, n: int, first: int, place: int, wanted: int, quota: int) -> Expected:
    coming = events(tree, n, first)
    before = list(islice(coming, place))
    held, given, after = next(coming, None), [], []
    while len(given) < wanted and len(after) < quota and held is not None:
        after.append(held)
        if held.answer is not None:
            given.append(held.answer)
        held = next(coming, None)
    page = "".join(f"{v} " for v in given) + f"; {'exhausted' if held is None else 'cut'}\n"
    return Expected([e.answer for e in before if e.answer is not None], page, sum(not e.opening for e in before + after))


# 1 ------------------------------------------------------------------------------------------------------------------------------

def places(program: Path) -> None:
    # Written by hand. The tree c of height 1 waits (1), a round opens (2), and there are two answers (3, 4).
    work = [(f"{way}c 1 0 {place} 1 9", want + "\n") for way in "os" for place, want in ((0, "1 ; cut"), (2, "1 ; cut"), (3, "1 ; exhausted"), (4, "; exhausted"), (6, "; exhausted"))]
    work += [("sx 1 0 1 1 1", "not a request\n"), ("xc 1 0 1 1 1", "not a request\n"), ("sc 1 0 1 1", "not a request\n")]
    for tree in TREES:
        for n in range(4):
            for first in (0, 1, n):
                length = sum(1 for _ in events(tree, n, first)) if tree != "h" else 2 ** (n + 1) - 1 + max(0, n - first)
                for place in range(length + 3 if tree != "h" else length):        # the trees that fail have 2^40 leaves
                    if tree == "h" and first:
                        continue
                    want = model(tree, n, first, place, 2, 9).page
                    work += [(f"{way}{tree} {n} {first} {place} 2 9", want) for way in "os"]

    def compare(item: tuple[str, str]) -> None:
        if (got := sampled(program, item[0]).output) != item[1]:
            fail(f"'{item[0]}' prints {got[:300]!r}; expected {item[1][:300]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    print(f"places: {len(work)} runs printed what is expected")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def profiled(program: Path, request: str) -> tuple[str, int, int]:
    """What is printed, the transitions but for openings, and the entries of `onto`: one for each answer put in order, and one for the list."""
    done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=request + "\n", cwd=program.parent, capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"'{request}' failed when profiled: {done.stderr[-300:]}")
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()

    def entered(name: str, module: str) -> int:
        found = [re.match(rf"\s*du?_{name}_\d+\s+MAlonzo\.Code\.{module}\s.*?\s(\d+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
        return sum(int(m[2]) for m in found if m)
    return done.stdout, entered("advance", r"CA14G\.Machine"), entered("onto", r"CA11F\.Machine")


WAYS: Final = {"o": "the ordinary replay", "s": "without the answers", "f": "wrong: goes through the old answers", "e": "wrong: prints the old answers again"}


def work(program: Path) -> None:
    print("place | way back | transitions that GHC counted | answers put in order, and lists")
    for tree, n, first, place in (("c", 8, 8, 400), ("c", 8, 0, 400), ("k", 7, 0, 300), ("h", 8, 0, 300)):
        want = model(tree, n, first, place, 5, 50)
        new = len(want.page.split(";")[0].split())
        for way, what in WAYS.items():
            output, advances, onto = profiled(program, f"{way}{tree} {n} {first} {place} 5 50")
            print(f"{tree} {n} {first}, after {place} | {what} | {advances} | {onto}")
            again = "".join(f"{v} " for v in want.old) if way == "e" else ""
            if output != again + want.page or advances != want.advances or onto != new + 1 + (len(want.old) + 1 if way in "fe" else 0):
                fail(f"{way}{tree} {n} {first} {place}: {output[:200]!r}, {advances} transitions, {onto} put in order; {want.advances}, {new} new and {len(want.old)} old answers are expected")


# 4 ------------------------------------------------------------------------------------------------------------------------------

LOADS: Final = {"65,535 equal answers, depth first": ("c", 16, 16, 131070), "65,535 equal answers, cheapest first": ("c", 16, 0, 131086),
                "65,535 different answers, depth first": ("k", 16, 16, 196605), "65,535 different answers, cheapest first": ("k", 16, 0, 196621), "a gap of 2^17 failures and choices": ("h", 16, 0, 131086)}
ROUNDS: Final = 7
FREQUENT: Final = ("-G1", "-A256k", "-F0.1")        # every collection sees all live data; not timed


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    rows, lines = [], ["load | way back | transitions | median ms (least to most) | allocated MB | most live MB"]
    for load, (tree, n, first, place) in LOADS.items():
        want = model(tree, n, first, place, 1, 9)
        if (len(want.old), want.page.split(";")[0].split()) != ((0, ["0"]) if tree == "h" else (2 ** n - 1, ["1"] if tree == "c" else [str(2 ** (n + 1) - 1)])):
            fail(f"{load}: {len(want.old)} old answers, and then {want.page!r}")
        times: dict[str, list[float]] = {way: [] for way in "os"}
        allocated: dict[str, float] = {}
        for round_ in range(ROUNDS + 1):                    # the first is a warm-up
            for way in "os" if round_ % 2 else "so":
                sample = sampled(program, f"{way}{tree} {n} {first} {place} 1 9")
                if sample.output != want.page:
                    fail(f"{load}, {way}: prints {sample.output[:200]!r}")
                allocated[way] = sample.allocated
                rows.append((load, WAYS[way], round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
                if round_:
                    times[way].append(1000 * sample.elapsed)
        for way, t in times.items():
            live = sampled(program, f"{way}{tree} {n} {first} {place} 1 9", FREQUENT).live
            lines.append(f"{load} | {WAYS[way]} | {place} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[way]:.1f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "way back", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA22A/Exact", "CA22A/Controls", "CA20J", "CA19J", "CA18A", "CA11J/RoundsCertified", "CA14G/Demand", "CA10A/Answers", "Cubical")


def build(root: Path, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"],
                          cwd=root / "ca22a", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca22a"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = build(root, "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [m for m in PROOFS if (code / m).exists() or (code / f"{m}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        places(program)
        work(build(root, "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
