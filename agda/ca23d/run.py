#!/usr/bin/env python3
"""Step CA23D: the client with one credit for all its replays, compiled (doc/trace/CA23D.md). Run by hand; the study's check covers
the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca23d/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23d/run.py measure DIRECTORY'   # part 4: raw.csv and measured.txt

1. For small searches, all four pairs of stores and numbers up to and past the end, the client prints what a model written here
   expects. The model has one list of transitions and three numbers, and knows nothing of stores or sessions.
2. No proof is compiled into the client.
3. GHC counts, in a build without its optimiser, the transitions of both stores' searches, the openings of rounds included. They are
   the charges and the pages' transitions. A client whose moves give the credit back is found by the count and by its text.
4. Time and allocation of interrupted replays with and without a limit. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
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
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("ca21a", HERE / "ca21a" / "run.py")
assert spec and spec.loader
m = importlib.util.module_from_spec(spec)
sys.modules["ca21a"] = m
spec.loader.exec_module(m)          # CA21A's trees, and its list of the transitions of a search


def fail(message: str) -> NoReturn:
    sys.exit(f"ca23d: {message}")


# The model ----------------------------------------------------------------------------------------------------------------------

NINE: Final = (None, None, 2, None, None, None, None, 1, None)      # by hand, for the first limit 1


class Search:
    """The transitions of one search, made when they are asked for: an answer or None."""

    def __init__(self, tree: str, n: int, first: int) -> None:
        assert tree != "d" or first == 1
        self.coming: Iterator[int | None] = iter(NINE) if tree == "d" else m.events(m.TREES[tree](n), first)
        self.made: list[int | None] = []

    def has(self, place: int) -> bool:
        while len(self.made) <= place:
            try:
                self.made.append(next(self.coming))
            except StopIteration:
                return False
        return True


@dataclass
class Told:
    text: str
    replayed: int       # all charges
    paged: int          # new transitions of pages
    requests: int       # that the client made of a store's search


def model(way: str, tree: str, n: int, first: int, number: int, credit: int, doings: str) -> Told:
    search, given, missing, refused = Search(tree, n, first), credit, number, False
    told = Told("", 0, 0, 0)
    for word in doings.split():
        cost = 0
        if word[0] == "p" and not missing:
            wanted, quota = map(int, word[1:].split(","))
            answers, start = list[int](), number
            while len(answers) < wanted and number - start < quota and search.has(number):
                answers += [] if (v := search.made[number]) is None else [v]
                number += 1
            told.paged += number - start
            told.requests += 1
            told.text += "answered " + "".join(f"{v} " for v in answers) + f"up to {number} {'cut' if search.has(number) else 'exhausted'} | 0\n"
            continue
        if word[0] == "w" and missing and not refused:
            while cost < int(word[1:]) and credit and missing and search.has(number - missing):
                cost, credit, missing = cost + 1, credit - 1, missing - 1
            refused = missing > 0 and not search.has(number - missing)
            told.requests += 1
        elif word in ("l", "c") and not refused:
            missing = number
            credit = given if way == "r" else credit
        told.replayed += cost
        shown = "no such number" if refused else "there" if not missing else f"suspended {missing}" if credit else f"out of credit {missing}"
        told.text += f"{shown} | {cost}\n"
    return told


# 1 ------------------------------------------------------------------------------------------------------------------------------

PAIRS: Final = tuple(product("lc", "lc"))
SIZES: Final = {"c": ((0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 3)), "k": ((1, 0), (2, 0), (2, 2), (3, 1)), "h": ((0, 0), (1, 0), (2, 0)), "d": ((0, 1),)}


def small(program: Path) -> None:
    # Written by hand. The tree c of height 1 waits (1), a round opens (2), and there are two equal answers (3, 4).
    work = [("nc 1 0 l 0 5 p1,9 c w9 p1,9 l w9", "answered 1 up to 3 cut | 0\nsuspended 3 | 0\nthere | 3\nanswered 1 up to 4 exhausted | 0\nsuspended 4 | 0\nout of credit 2 | 2\n"),
            ("nc 1 0 c 5 4 w3 w9", "suspended 2 | 3\nno such number | 1\n"), ("nc 1 0 c 5 3 w3 w9", "out of credit 2 | 3\nout of credit 2 | 0\n"),
            ("nd 0 1 l 10 25 w8 c w8 l w8 w1", "suspended 2 | 8\nsuspended 10 | 0\nsuspended 2 | 8\nsuspended 10 | 0\nsuspended 2 | 8\nno such number | 1\n"),
            ("rd 0 1 l 10 12 w8 l w8", "suspended 2 | 8\nsuspended 10 | 0\nsuspended 2 | 8\n"),
            (f"nc 1 0 l {10 ** 40} 9 w3", "too long\n"), ("nc 1 0 l 1x 9 w3", "no number\n"), ("nc 1 0 x 1 9 w3", "not a request\n"), ("nc 1 0 l 1 w3", "not a request\n")]
    by_hand = len(work)
    rng = random.Random(23)
    for tree, places in SIZES.items():
        for (n, first), (one, other) in product(places, PAIRS):
            length = sum(1 for _ in m.events(m.TREES[tree](n), first)) if tree in "ck" else 9 if tree == "d" else 12
            for number in sorted({0, length // 2, length - 1, length, length + 1, length + 7}):
                for credit in (0, length - 1, length, 2 * length + 3, 10 ** 30):
                    words = [rng.choice((f"w{rng.randrange(length + 2)}", "w99", one, other, f"p{rng.randrange(3)},{rng.randrange(6)}", "p1,99")) for _ in range(12)]
                    if tree == "h":         # these searches are too long to end
                        words = ["p1,5" if word == "p1,99" else word for word in words]
                    doings = " ".join(words)
                    work.append((f"n{tree} {n} {first} {one} {number} {credit} {doings}", model("n", tree, n, first, number, credit, doings).text))

    def compare(item: tuple[str, str]) -> str:
        if (got := m.sampled(program, item[0]).output) != item[1]:
            fail(f"'{item[0]}' prints {got[:600]!r}; expected {item[1][:600]!r}")
        return got
    with ThreadPoolExecutor(4) as pool:
        texts = list(pool.map(compare, work))
    seen = {what: sum(what in text for text in texts) for what in ("answered", "there", "suspended", "out of credit", "no such number")}
    if min(seen.values()) < 50:
        fail(f"the small searches hardly reach some verdict: {seen}")
    print(f"small searches: {len(work)} runs printed what is expected, {by_hand} of them written by hand; runs that show each verdict: {seen}")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def profiled(program: Path, request: str) -> tuple[str, int]:
    """What is printed, and how often the searches of both stores were entered: once for each transition and once for each request."""
    done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=request + "\n", cwd=program.parent, capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"'{request}' failed when profiled: {done.stderr[-300:]}")
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()
    found = [re.match(r"\s*du?_ask'45'counted\S*_\d+\s+MAlonzo\.Code\.CA2(?:0I|1A)\.Counting\s.*?\s(\d+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
    return done.stdout, sum(int(match[2]) for match in found if match)


def counts(program: Path) -> None:
    print("search and stores | what is done | credit | charges | transitions of pages | transitions that GHC counted")
    storm = "w100 {} w100 {} " * 5
    loads = (("d", 0, 1, 10, (25, 12), "eight and a move, twice, and nine", "w8 {} w8 {} w8 w1"),
             ("c", 7, 0, 400, (1000, 300, 261), "ten replays of 100, each abandoned", storm + "w999"),
             ("c", 7, 0, 0, (1000, 300), "a move after each of four pages", "p20,150 {} w999 p20,150 {} w999 p20,150 {} w999 p20,150"))
    for (tree, n, first, number, credits, what, doings), (one, other) in product(loads, PAIRS):
        doings = doings.format(*([other, one] * 5))
        for credit in credits:
            want = model("n", tree, n, first, number, credit, doings)
            text, entries = profiled(program, f"n{tree} {n} {first} {one} {number} {credit} {doings}")
            made = entries - want.requests
            print(f"{tree} {n} {first}, {one} and {other} | {what} | {credit} | {want.replayed} | {want.paged} | {made}")
            if text != want.text or made != want.replayed + want.paged or want.replayed > credit:
                fail(f"{tree} {one}{other}, {what}, {credit}: {made} transitions, {text[-300:]!r}; expected {want}")
        credit = credits[1]
        want, right = (model(way, tree, n, first, number, credit, doings) for way in "rn")
        text, entries = profiled(program, f"r{tree} {n} {first} {one} {number} {credit} {doings}")
        made = entries - want.requests
        print(f"{tree} {n} {first}, {one} and {other} | the same, credit given back at a move | {credit} | {want.replayed} | {want.paged} | {made}")
        if text != want.text or text == right.text or made != want.replayed + want.paged or want.replayed <= credit:
            fail("the client that gets its credit back isn't found")


# 4 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(program: Path, target: Path) -> None:
    """65,535 equal answers were read. The caller abandons ten replays shortly before their end, and lets the last one finish."""
    target.mkdir(parents=True, exist_ok=True)
    tree, n, first, number = "c", 16, 16, 131070
    rows, lines = [], ["credit | stores | median ms (least to most) | allocated MB | transitions charged | last verdict"]
    asked = {}
    for (one, other), credit in product((("l", "l"), ("c", "l"), ("c", "c")), (number, 2 * number, 5 * number, 10 ** 30)):
        doings = f"w130000 {other} w130000 {one} " * 5 + f"w{number}"
        asked[credit, one + other] = (f"n{tree} {n} {first} {one} {number} {credit} {doings}", model("n", tree, n, first, number, credit, doings))
    times: dict[tuple[int, str], list[float]] = {key: [] for key in asked}
    allocated: dict[tuple[int, str], float] = {}
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            request, want = asked[key]
            sample = m.sampled(program, request)
            if sample.output != want.text:
                fail(f"{key}: prints {sample.output[-200:]!r}")
            allocated[key] = sample.allocated
            rows.append((key[0], key[1], round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    for key, t in times.items():
        want = asked[key][1]
        size = f"{key[0] // number} times the number" if key[0] < 10 ** 30 else "without a limit in effect (10^30)"
        lines.append(f"{size} | {key[1]} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {want.replayed} | {want.text.splitlines()[-1].split(' | ')[0]}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("credit", "stores", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA23D/Within", "CA23D/Controls", "CA20J", "CA20K", "CA19J", "CA18A", "CA12A", "CA11J/RoundsCertified", "CA11J/RoundsStoresCertified", "CA21A/Exact",
                 "CA21B", "CA21C", "CA21D/Right", "CA14G/Demand", "CA10A/Answers", "Cubical")


def build(root: Path, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"],
                          cwd=root / "ca23d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca23d"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = build(root, "out")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        small(program)
        counts(build(root, "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
