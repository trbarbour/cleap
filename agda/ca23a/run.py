#!/usr/bin/env python3
"""Step CA23A: clients that keep or discard their session between pages, compiled (doc/trace/CA23A.md). Run by hand; the study's
check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca23a/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23a/run.py measure DIRECTORY'   # part 4: raw.csv and measured.txt

1. For small searches, all four pairs of stores and many schedules, each client prints what a model written here expects: pages,
   numbers, statuses and the transitions made again. The model has one list of transitions, and knows nothing of sessions.
2. No proof is compiled into the clients.
3. GHC counts, in a build without its optimiser, the transitions of both stores' searches, the openings of rounds included. They are
   the last number and all that is made again. The two clients with a wrong count are found by their text.
4. Time, allocation, the most live data at any time, and what is live between two pages. No threshold.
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
    sys.exit(f"ca23a: {message}")


# The model ----------------------------------------------------------------------------------------------------------------------

class Search:
    """The transitions of one search, made when they are asked for: an answer or None."""

    def __init__(self, tree: str, n: int, first: int) -> None:
        self.coming, self.made = m.events(m.TREES[tree](n), first), list[int | None]()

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
    number: int         # at the end
    again: int          # all transitions made again
    rebuilt: int        # sessions built anew


def model(way: str, tree: str, n: int, first: int, words: list[str]) -> Told:
    search, number, away, before = Search(tree, n, first), 0, False, 0
    told = Told("", 0, 0, 0)
    for i, word in enumerate(words):
        if word[0] != "p":
            continue
        wanted, quota = map(int, word[1:].split(","))
        again = number if away else 0
        told.rebuilt += away
        told.again += again
        answers, start = list[int](), number
        while len(answers) < wanted and number - start < quota and search.has(number):
            answers += [] if (v := search.made[number]) is None else [v]
            number += 1
        told.text += "".join(f"{v} " for v in answers) + f"| {number} {'cut' if search.has(number) else 'exhausted'} | {again}\n"
        match way:
            case "d":
                away = i + 1 < len(words) and words[i + 1][0] != "p"
            case "g":
                away = number >= 2 * before
                before = number if away else before
            case _:
                away = way == "a"
    told.number = number
    return told


# 1 ------------------------------------------------------------------------------------------------------------------------------

PAIRS: Final = tuple(map("".join, product("lc", "lc")))
SIZES: Final = {"c": ((0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 3)), "k": ((1, 0), (2, 0), (2, 2), (3, 1)), "h": ((0, 0), (1, 0), (2, 0))}


def compared(program: Path, work: list[tuple[str, str]]) -> None:
    def compare(item: tuple[str, str]) -> None:
        if (got := m.sampled(program, item[0]).output) != item[1]:
            fail(f"'{item[0]}' prints {got[:600]!r}; expected {item[1][:600]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))


def small(program: Path) -> None:
    # Written by hand. The tree c of height 1 waits (1), a round opens (2), and there are two equal answers (3, 4).
    work = [("dc 1 0 ll p1,9 c p0,5 l p1,9 c p1,9", "1 | 3 cut | 0\n| 3 cut | 3\n1 | 4 exhausted | 3\n| 4 exhausted | 4\n"),
            ("nc 1 0 ll p1,9 c p0,5 l p1,9 c p1,9", "1 | 3 cut | 0\n| 3 cut | 0\n1 | 4 exhausted | 0\n| 4 exhausted | 0\n"),
            ("gc 1 0 lc p1,1 p1,1 p1,1 p1,1", "| 1 cut | 0\n| 2 cut | 1\n1 | 3 cut | 2\n1 | 4 exhausted | 0\n"),
            ("qc 1 0 ll p1,9 p1,9", "1 | 9 cut | 0\n| 18 exhausted | 4\n"), ("dc 1 0 l p1,9", "not a request\n"), ("dc 1 0 ll p1,9 x", "not a request\n")]
    by_hand = len(work)
    rng = random.Random(23)
    for tree, places in SIZES.items():
        for (n, first), pair, way in product(places, PAIRS, "dnag"):
            for _ in range(6):
                # Pages of all kinds, empty ones included, with a discard after about half of them. The last one has no reader.
                words = [word for _ in range(9) for word in (f"p{rng.randrange(3)},{rng.randrange(7)}", rng.choice(("", "", "l", "c"))) if word]
                words += ["p1,30", rng.choice("lc")]
                work.append((f"{way}{tree} {n} {first} {pair} {' '.join(words)}", model(way, tree, n, first, words).text))
    compared(program, work)
    print(f"small searches: {len(work)} runs printed what is expected, {by_hand} of them written by hand")


# 3 ------------------------------------------------------------------------------------------------------------------------------

NAMES: Final = {"n": "never discards", "g": "discards when the number has doubled", "a": "discards after each page"}
SCHEDULES: Final = {"60 pages of one transition": ("c", 7, ["p1,1"] * 60), "pages of 20 answers": ("c", 7, ["p20,999"] * 7),
                    "an early answer, then 20 requests for nothing": ("h", 6, ["p1,9999"] + ["p0,9", "p9,0"] * 10)}


def profiled(program: Path, request: str) -> tuple[str, int]:
    """What is printed, and how often the searches of both stores were entered: once for each transition and once for each request."""
    done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=request + "\n", cwd=program.parent, capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"'{request[:80]}' failed when profiled: {done.stderr[-300:]}")
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()
    found = [re.match(r"\s*du?_ask'45'counted\S*_\d+\s+MAlonzo\.Code\.CA2(?:0I|1A)\.Counting\s.*?\s(\d+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
    return done.stdout, sum(int(match[2]) for match in found if match)


def counts(program: Path) -> None:
    print("schedule | stores | client | last number | made again | transitions that GHC counted")
    for (what, (tree, n, words)), pair in product(SCHEDULES.items(), PAIRS):
        for way, name in NAMES.items():
            want = model(way, tree, n, 0, words)
            text, entries = profiled(program, f"{way}{tree} {n} 0 {pair} {' '.join(words)}")
            made = entries - len(words) - want.rebuilt
            print(f"{what} | {pair} | {name} | {want.number} | {want.again} | {made}")
            if text != want.text or made != want.number + want.again:
                fail(f"{what}, {pair}, {name}: {made} transitions, {text[-300:]!r}; expected {want}")
            if way == "g" and want.again > 2 * want.number:
                fail(f"{what}: the geometric policy makes {want.again} again, more than twice {want.number}")
        if what.startswith("60") and model("a", tree, n, 0, words).again != 60 * 59 // 2:
            fail("discarding each time isn't quadratic")
    for way, words in (("q", ["p20,999"] * 7), ("r", ["p5,30"] * 7)):
        want = model("a", "c", 7, 0, words).text
        if m.sampled(program, f"{way}c 7 0 ll {' '.join(words)}").output == want:
            fail(f"the wrong client {way} isn't found")
        print(f"the wrong client {way} is found by its text")


# 4 ------------------------------------------------------------------------------------------------------------------------------

LOADS: Final = {"4,096 equal answers, 100 on a page": ("c", 12, ["p100,99999"] * 41), "a gap of 2^15 transitions, 1,000 on a page": ("h", 14, ["p1,1000"] * 33),
                "2,000 pages of one transition": ("c", 11, ["p1,1"] * 2000), "an answer after 2^15 transitions, then 100 requests for nothing": ("h", 14, ["p1,99999"] + ["p0,9"] * 100)}
ROUNDS: Final = 7
FREQUENT: Final = ("-G1", "-A256k", "-F0.1")        # every collection sees all live data; not timed


def between(marked: Path, request: str) -> list[int]:
    """Bytes live after each page, when its text was dropped."""
    done = subprocess.run([str(marked), "+RTS", "-T", "-RTS"], input=request + "\n", capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"'{request[:80]}' failed: {done.stderr[-300:]}")
    return [int(line) for line in done.stdout.split()]


def measure(program: Path, marked: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    rows = []
    lines = ["load | store | client | last number | made again | sessions built anew | median ms (least to most) | allocated MB | most live between two pages, KB | their mean, KB | most live at any time, KB"]
    ways = list(product("lc", NAMES))
    for load, (tree, n, words) in LOADS.items():
        times: dict[tuple[str, str], list[float]] = {way: [] for way in ways}
        allocated: dict[tuple[str, str], float] = {}
        asked = {(store, way): f"{way}{tree} {n} 0 {store}{store} {' '.join(words)}" for store, way in ways}
        want = {way: model(way, tree, n, 0, words) for way in NAMES}
        for round_ in range(ROUNDS + 1):                    # the first is a warm-up
            shift = round_ % len(ways)
            for store, way in ways[shift:] + ways[:shift]:
                sample = m.sampled(program, asked[store, way])
                if sample.output != want[way].text:
                    fail(f"{load}, {store}, {NAMES[way]}: prints {sample.output[:200]!r}")
                allocated[store, way] = sample.allocated
                rows.append((load, store, NAMES[way], round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
                if round_:
                    times[store, way].append(1000 * sample.elapsed)
        for (store, way), t in times.items():
            live, gaps = m.sampled(program, asked[store, way], FREQUENT).live, between(marked, asked[store, way])
            if len(gaps) != len(words):
                fail(f"{load}, {NAMES[way]}: {len(gaps)} pages were marked")
            told = want[way]
            lines.append(f"{load} | {'list' if store == 'l' else 'compressed'} | {NAMES[way]} | {told.number} | {told.again} | {told.rebuilt} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f})"
                         f" | {allocated[store, way]:.0f} | {max(gaps) / 1000:.0f} | {statistics.mean(gaps) / 1000:.0f} | {1000 * live:.0f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "store", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA23A/Exact", "CA23A/Controls", "CA20J", "CA20K", "CA19J", "CA18A", "CA12A", "CA11J/RoundsCertified", "CA11J/RoundsStoresCertified", "CA21A/Exact",
                 "CA21B", "CA21C", "CA14G/Demand", "CA10A/Answers", "Cubical")


def build(root: Path, name: str, main: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), f"{main}.agda"],
                          cwd=root / "ca23a", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / main


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca23a"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        program = build(root, "out", "Main")
        if sys.argv[1] == "measure":
            measure(program, build(root, "marked", "Marked"), Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the clients: {proofs}")
        print("no proof is compiled into the clients")
        small(program)
        counts(build(root, "counted", "Main", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
