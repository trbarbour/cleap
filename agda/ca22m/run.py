#!/usr/bin/env python3
"""Step CA22M: the client that begins again from one number, compiled (doc/trace/CA22M.md). Run by hand; the study's check covers the
Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca22m/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca22m/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

1. For small searches, all four pairs of stores, one call of the check or many, and numbers up to and past the end, the client
   prints what a model written here expects. The model has one list of transitions and knows nothing of stores or replays.
2. Restart from process to process: each one is given nothing but the number that the one before printed.
3. No proof is compiled into the client.
4. GHC counts, in a build without its optimiser, the transitions of both stores' searches. A client that begins its check again at
   each call prints the same and is found by the count. One that saves only the transitions since the last restart is found by its text.
5. Time, allocation and the most live data. No threshold.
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
    sys.exit(f"ca22m: {message}")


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


class Search:
    """The transitions of one search, made when they are asked for."""

    def __init__(self, tree: str, n: int, first: int) -> None:
        self.coming, self.made = events(tree, n, first), list[Event]()

    def at(self, place: int) -> Event | None:
        while len(self.made) <= place:
            if (event := next(self.coming, None)) is None:
                return None
            self.made.append(event)
        return self.made[place]


@dataclass
class Told:
    text: str
    advances: int       # transitions but for openings, those made again included
    number: int         # at the end


def model(tree: str, n: int, first: int, number: int, doings: str) -> Told:
    search, missing, refused, text, advances = Search(tree, n, first), number, False, "", 0

    def verdict() -> str:
        return "no such number\n" if refused else f"missing {missing}\n" if missing else "there\n"
    for word in doings.split():
        if word[0] == "p" and not missing:
            wanted, quota = map(int, word[1:].split(","))
            given: list[int] = []
            start = number
            while len(given) < wanted and number - start < quota and (event := search.at(number)):
                number, advances = number + 1, advances + (not event.opening)
                given += [] if event.answer is None else [event.answer]
            text += "".join(f"{v} " for v in given) + f"| {number} {'cut' if search.at(number) else 'exhausted'}\n"
            continue
        if word[0] == "a" and missing and not refused:
            for _ in range(min(int(word[1:]), missing)):
                if (event := search.at(number - missing)) is None:
                    break
                missing, advances = missing - 1, advances + (not event.opening)
            refused = missing > 0 and search.at(number - missing) is None
        elif word in ("l", "c") and not refused:
            missing = number
        text += verdict()
    return Told(text, advances, number)


# 1 and 2 -----------------------------------------------------------------------------------------------------------------------

PAIRS: Final = tuple(product("lc", "lc"))


def small(program: Path) -> None:
    # Written by hand. The tree c of height 1 waits (1), a round opens (2), and there are two equal answers (3, 4).
    work = [("nc 1 0 l 0 p1,9 c a9 p1,9 l a1 a2 p1,9", "1 | 3 cut\nmissing 3\nthere\n1 | 4 exhausted\nmissing 4\nmissing 3\nmissing 1\nmissing 1\n"),
            ("nc 1 0 c 4 a4 p1,9", "there\n| 4 exhausted\n"), ("nc 1 0 c 5 a4 p1,9", "no such number\nno such number\n"),
            (f"nc 1 0 l {10 ** 39} a3 a1", f"missing {10 ** 39 - 3}\nno such number\n"), (f"nc 1 0 l {10 ** 40} a3", "too long\n"),
            ("nc 1 0 l 1x a3", "no number\n"), ("nc 1 0 l -1 a3", "no number\n"), ("nc 1 0 x 1 a3", "not a request\n"), ("nc 1 0 l 1 a", "not a request\n")]
    by_hand = len(work)
    sizes = {"c": ((0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 3)), "k": ((1, 0), (2, 0), (2, 2), (3, 1)), "h": ((0, 0), (1, 0), (2, 0))}
    checks = ("a99", "a2 a0 a3 a99", "a1 " * 12 + "a99")
    for tree, places in sizes.items():
        for (n, first), (one, other), check in product(places, PAIRS, checks):
            # Pages with a move after each, back and forth, and a page asked for too early.
            doings = f"p1,9 {other} p1,1 {check} p2,3 {one} {check} p0,5 p1,2 {other} {check} p2,9"
            work.append((f"n{tree} {n} {first} {one} 0 {doings}", model(tree, n, first, 0, doings).text))
        for (n, first), (one, other), check in product(places, PAIRS, checks[:2]):
            # A number from outside, near the end or anywhere if the search is too long to end, and a move in the middle of its check.
            length = sum(1 for _ in events(tree, n, first)) if tree != "h" else 12
            for number in {0, length // 2, length - 1, length, length + 1, length + 7}:
                doings = f"a3 {other} {check} p1,9 {one} a{number} p1,9"
                work.append((f"n{tree} {n} {first} {one} {number} {doings}", model(tree, n, first, number, doings).text))

    def compare(item: tuple[str, str]) -> None:
        if (got := sampled(program, item[0]).output) != item[1]:
            fail(f"'{item[0]}' prints {got[:400]!r}; expected {item[1][:400]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    print(f"small searches: {len(work)} runs printed what is expected, {by_hand} of them written by hand")

    pages = 0
    for tree, n, first in (("c", 4, 0), ("k", 4, 1), ("h", 4, 0)):
        for one, other in PAIRS:
            number, stores, whole = 0, (one, other), []
            for turn in range(8):
                got = sampled(program, f"n{tree} {n} {first} {stores[turn % 2]} {number} a7 a{number} p3,9").output.splitlines()[-1]
                whole.append(got)
                number = int(got.split("| ")[1].split()[0])
            want = model(tree, n, first, 0, "p3,9 " * 8).text.splitlines()
            if whole != want:
                fail(f"from process to process, {tree} {n} {first} on {one}{other}: {whole}; expected {want}")
            pages += len(whole)
    print(f"process to process: {pages} pages, as from one search that never stopped")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def profiled(program: Path, request: str) -> tuple[str, int]:
    """What is printed, and the transitions of both stores' searches but for openings."""
    done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=request + "\n", cwd=program.parent, capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"'{request}' failed when profiled: {done.stderr[-300:]}")
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()
    found = [re.match(r"\s*du?_advance_\d+\s+MAlonzo\.Code\.CA1(?:4G|7D)\.Machine\s.*?\s(\d+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
    return done.stdout, sum(int(m[2]) for m in found if m)


def counts(program: Path) -> None:
    print("search and stores | what is done | transitions that GHC counted | expected")
    for (tree, n, first), (one, other) in product((("c", 7, 0), ("h", 7, 0)), PAIRS):
        for what, doings in (("three pages", "p20,150 p20,150 p20,150"), ("a check in one call after each", f"p20,150 {other} a999 p20,150 {one} a999 p20,150"),
                             ("the same in calls of 10", f"p20,150 {other} {'a10 ' * 60}p20,150 {one} {'a10 ' * 60}p20,150")):
            want = model(tree, n, first, 0, doings)
            text, made = profiled(program, f"n{tree} {n} {first} {one} 0 {doings}")
            print(f"{tree} {n} {first}, {one} and {other} | {what} | {made} | {want.advances}")
            if (text, made) != (want.text, want.advances):
                fail(f"{tree} {n} {first} {one}{other}, {what}: {made} transitions, {text[-300:]!r}; expected {want}")
        text, made = profiled(program, f"b{tree} {n} {first} {one} 0 {doings}")
        print(f"{tree} {n} {first}, {one} and {other} | the same, begun again at each call | {made} | more than {want.advances}")
        if text != want.text or made <= 2 * want.advances:
            fail("the client that begins its check again isn't found by the count")
        if sampled(program, f"f{tree} {n} {first} {one} 0 {doings}").output == want.text:
            fail("the client that forgets isn't found by its text")
    # An overrun costs the search and no more, however large the number is.
    for store in "lc":
        want = model("c", 7, 0, 10 ** 30, "a100 a1000 a1000 l")
        if profiled(program, f"nc 7 0 {store} {10 ** 30} a100 a1000 a1000 l") != (want.text, want.advances):
            fail("an overrun costs other than the search")
        print(f"c 7 0, {store} | a number of 31 digits | {want.advances} | {want.advances}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

LOADS: Final = {"65,535 equal answers were read": ("c", 16, 16, 131070), "a gap of 2^17 transitions": ("h", 16, 0, 131086)}
CALLS: Final = {"one call": 1 << 18, "calls of 10,000": 10_000, "calls of 100": 100}
ROUNDS: Final = 7
FREQUENT: Final = ("-G1", "-A256k", "-F0.1")        # every collection sees all live data; not timed


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    rows, lines = [], ["what is checked, and then one page | store | the check | median ms (least to most) | allocated MB | most live MB"]
    for load, (tree, n, first, number) in LOADS.items():
        asked = {(store, calls): f"n{tree} {n} {first} {store} {number} {f'a{size} ' * -(-number // size)}p1,9" for store in "lc" for calls, size in CALLS.items()}
        want = {calls: model(tree, n, first, number, f"{f'a{size} ' * -(-number // size)}p1,9").text for calls, size in CALLS.items()}
        times: dict[tuple[str, str], list[float]] = {way: [] for way in asked}
        allocated: dict[tuple[str, str], float] = {}
        for round_ in range(ROUNDS + 1):                    # the first is a warm-up
            for way in list(asked)[::1 if round_ % 2 else -1]:
                sample = sampled(program, asked[way])
                if sample.output != want[way[1]]:
                    fail(f"{load}, {way}: prints {sample.output[-200:]!r}")
                allocated[way] = sample.allocated
                rows.append((load, *way, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
                if round_:
                    times[way].append(1000 * sample.elapsed)
        for way, t in times.items():
            live = sampled(program, asked[way], FREQUENT).live
            lines.append(f"{load} | {'list' if way[0] == 'l' else 'compressed'} | {way[1]} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[way]:.1f} | {live:.2f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "store", "the check", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA22M/Exact", "CA22M/Controls", "CA20J", "CA20K", "CA19J", "CA18A", "CA11J/RoundsCertified", "CA11J/RoundsStoresCertified", "CA21A/Exact", "CA21B",
                 "CA21D/Right", "CA14G/Demand", "CA10A/Answers", "Cubical")


def build(root: Path, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"],
                          cwd=root / "ca22m", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca22m"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = build(root, "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [m for m in PROOFS if (code / m).exists() or (code / f"{m}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        small(program)
        counts(build(root, "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
