#!/usr/bin/env python3
"""Step CA24A: the client that declines a move that its credit doesn't cover, compiled (doc/trace/CA24A.md). Run by hand; the
study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca24a/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24a/run.py measure DIRECTORY'   # part 4: raw.csv and measured.txt

1. For small searches, all four pairs of stores, both rules, and credits around the number, the client prints what a model written
   here expects. The model has one list of transitions and three numbers, and knows nothing of stores or sessions.
2. No proof is compiled into the client.
3. GHC counts, in a build without its optimiser, the transitions of both stores' searches, the openings of rounds included. They are
   the charges and the pages' transitions. So a declined move makes none. The two wrong guards are found by the text and the count.
4. Time, allocation and live data, with and without the guard. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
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
spec = importlib.util.spec_from_file_location("ca23d", HERE / "ca23d" / "run.py")
assert spec and spec.loader
d = importlib.util.module_from_spec(spec)
sys.modules["ca23d"] = d
spec.loader.exec_module(d)          # CA23D's list of the transitions of a search, and its counting of GHC's entries
m = d.m                             # CA21A's trees and samples


def fail(message: str) -> NoReturn:
    sys.exit(f"ca24a: {message}")


# The model ----------------------------------------------------------------------------------------------------------------------

@dataclass
class Told:
    text: str = ""
    replayed: int = 0       # all charges
    paged: int = 0          # new transitions of pages
    requests: int = 0       # that the client made of a store's search


def model(way: str, tree: str, n: int, first: int, number: int, credit: int, doings: str) -> Told:
    search, given, missing, refused, told = d.Search(tree, n, first), number, number, False, Told()

    def verdict() -> str:
        return "no such number" if refused else "there" if not missing else f"suspended {missing}" if credit else f"out of credit {missing}"

    for word in doings.split():
        cost, line = 0, ""
        if word[0] == "p" and not missing:
            wanted, quota = map(int, word[1:].split(","))
            answers, start = list[int](), number
            while len(answers) < wanted and number - start < quota and search.has(number):
                answers += [] if (v := search.made[number]) is None else [v]
                number += 1
            told.paged += number - start
            told.requests += 1
            line = "answered " + "".join(f"{v} " for v in answers) + f"up to {number} {'cut' if search.has(number) else 'exhausted'}"
        elif word[0] == "w" and missing and not refused:
            while cost < int(word[1:]) and credit and missing and search.has(number - missing):
                cost, credit, missing = cost + 1, credit - 1, missing - 1
            refused = missing > 0 and not search.has(number - missing)
            told.requests += 1
        elif word in ("l", "c") and not refused:
            guarded = way == "a" and missing <= credit or way in "ols" and not missing
            if guarded and credit < (given if way == "s" else number):
                line = f"declined {number} {credit}"
            if not line or way == "l":
                missing = number
        told.replayed += cost
        told.text += f"{line or verdict()} | {cost}\n"
    return told


VERDICTS: Final = ("answered", "there", "suspended", "out of credit", "no such number", "declined")


def last(told: Told) -> str:
    return next(v for v in VERDICTS if told.text.splitlines()[-1].startswith(v))


# 1 ------------------------------------------------------------------------------------------------------------------------------

def small(program: Path) -> None:
    # Written by hand. The tree c of height 1 waits (1), a round opens (2), and there are two equal answers (3, 4).
    work = [("ac 1 0 l 3 6 w9 c w9 l p1,9", "there | 3\nsuspended 3 | 0\nthere | 3\ndeclined 3 0 | 0\nanswered 1 up to 4 exhausted | 0\n"),
            ("oc 1 0 c 3 5 w9 c p1,9", "there | 3\ndeclined 3 2 | 0\nanswered 1 up to 4 exhausted | 0\n"),
            ("nc 1 0 c 3 5 w9 c w9 p1,9", "there | 3\nsuspended 3 | 0\nout of credit 1 | 2\nout of credit 1 | 0\n"),
            ("lc 1 0 c 3 5 w9 c w9 p1,9", "there | 3\ndeclined 3 2 | 0\nout of credit 1 | 2\nout of credit 1 | 0\n"),
            ("ad 0 1 l 10 12 w8 c w8 l", "suspended 2 | 8\ndeclined 10 4 | 0\nno such number | 1\nno such number | 0\n"),
            ("od 0 1 l 10 12 w8 c w8 w8", "suspended 2 | 8\nsuspended 10 | 0\nout of credit 6 | 4\nout of credit 6 | 0\n"),
            ("ac 1 0 l 1x 9 w3", "no number\n"), ("ac 1 0 x 1 9 w3", "not a request\n"), ("xc 1 0 l 1 9 w3", "not a request\n")]
    by_hand = len(work)
    rng = random.Random(24)
    for tree, places in d.SIZES.items():
        for (n, first), (one, other), way in product(places, d.PAIRS, "ao"):
            length = sum(1 for _ in m.events(m.TREES[tree](n), first)) if tree in "ck" else 9 if tree == "d" else 12
            for number in sorted({0, length // 2, length - 1, length, length + 1}):
                for credit in (max(number - 1, 0), number, max(2 * number - 1, 0), 2 * number, 3 * number + 2, 10 ** 30):
                    words = [f"w{number}"] + [rng.choice((f"w{rng.randrange(length + 2)}", "w99", one, other, f"p{rng.randrange(3)},{rng.randrange(6)}", "p1,5")) for _ in range(12)]
                    doings = " ".join(words)
                    work.append((f"{way}{tree} {n} {first} {one} {number} {credit} {doings}", model(way, tree, n, first, number, credit, doings).text))

    def compare(item: tuple[str, str]) -> str:
        if (got := m.sampled(program, item[0]).output) != item[1]:
            fail(f"'{item[0]}' prints {got[:600]!r}; expected {item[1][:600]!r}")
        return got
    with ThreadPoolExecutor(4) as pool:
        texts = list(pool.map(compare, work))
    seen = {what: sum(what in text for text in texts) for what in VERDICTS}
    if min(seen.values()) < 50:
        fail(f"the small searches hardly reach some verdict: {seen}")
    differ = sum(model("a", *asked) != model("o", *asked) for asked in (parts(request) for request, _ in work[by_hand:]))
    if not differ:
        fail("the two rules never differ")
    print(f"small searches: {len(work)} runs printed what is expected, {by_hand} of them written by hand; runs that show each verdict: {seen}; "
          f"the two rules differ on {differ} of the generated requests")


def parts(request: str) -> tuple[str, int, int, int, int, str]:
    way, n, first, _, number, credit, *doings = request.split()
    return way[1], int(n), int(first), int(number), int(credit), " ".join(doings)


# 3 ------------------------------------------------------------------------------------------------------------------------------

WAYS: Final = {"a": "while able", "o": "when ready", "n": "no guard (CA23D)", "l": "compared too late", "s": "compared with the first number"}
LOADS: Final = (("d", 0, 1, 10, 12, "the overrun: eight, a move, and the rest", "w8 {1} w8 w8"),
                ("c", 7, 0, 100, 200, "exact credit for one move, a second one, a page", "w100 {1} w100 {0} w100 p20,150"),
                ("c", 7, 0, 100, 199, "one short, a page", "w100 {1} w100 p20,150"),
                ("c", 7, 0, 100, 350, "four moves to the same store, a page", "w100 {0} w100 {0} w100 {0} w100 {0} w100 p20,150"),
                ("c", 7, 0, 100, 220, "a page, a move, a page", "w100 p20,150 {1} w999 p20,150"),
                ("c", 7, 0, 100, 250, "a move, and another during its replay, a page", "w100 {1} w60 {0} w999 p20,150"))


def counts(program: Path) -> None:
    print("what is done | credit | guard | charges | transitions of pages | transitions that GHC counted | last seen")
    for tree, n, first, number, credit, what, doings in LOADS:
        for way in WAYS:
            made = set()
            for one, other in d.PAIRS:
                done = doings.format(one, other)
                want = model(way, tree, n, first, number, credit, done)
                text, entries = d.profiled(program, f"{way}{tree} {n} {first} {one} {number} {credit} {done}")
                made.add(entries - want.requests)
                if text != want.text or made != {want.replayed + want.paged} or want.replayed > credit:
                    fail(f"{way} {one}{other}, {what}: {made} transitions, {text[-300:]!r}; expected {want}")
            print(f"{what} | {credit} | {WAYS[way]} | {want.replayed} | {want.paged} | {made.pop()} | {last(want)}")
    for way, load in (("l", 2), ("s", 4)):
        if model(way, *LOADS[load][:5], LOADS[load][6].format("l", "c")).text == model("o", *LOADS[load][:5], LOADS[load][6].format("l", "c")).text:
            fail(f"the wrong guard '{WAYS[way]}' isn't found")


# 4 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
FREQUENT: Final = ("-G1", "-A256k", "-F0.1")        # every collection sees all live data; not timed


def measure(program: Path, target: Path) -> None:
    """65,535 equal answers were read. The credit covers one move and half of another. The caller moves twice and asks for a page."""
    target.mkdir(parents=True, exist_ok=True)
    tree, n, first, number, credit = "c", 16, 16, 131070, 327675
    asked: dict[tuple[str, str, str], tuple[str, Told]] = {}
    for (one, other), way in product((("l", "l"), ("l", "c"), ("c", "c")), "aon"):
        for what, doings in (("two moves", f"w{number} {other} w{number} {one} w{number} p1,99"), ("10,000 more moves", f"w{number} {other} w{number} {one} w{number} " + f"{one} {other} " * 5000 + "p1,99")):
            asked[what, one + other, WAYS[way]] = (f"{way}{tree} {n} {first} {one} {number} {credit} {doings}", model(way, tree, n, first, number, credit, doings))
    rows, lines = [], ["what is done | stores | guard | median ms (least to most) | allocated MB | most live MB | transitions charged | last seen"]
    times: dict[tuple[str, str, str], list[float]] = {key: [] for key in asked}
    allocated: dict[tuple[str, str, str], float] = {}
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            request, want = asked[key]
            sample = m.sampled(program, request)
            if sample.output != want.text:
                fail(f"{key}: prints {sample.output[-200:]!r}")
            allocated[key] = sample.allocated
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    for key, t in times.items():
        request, want = asked[key]
        live = m.sampled(program, request, FREQUENT).live
        lines.append(f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.1f} | {want.replayed} | {last(want)}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("what is done", "stores", "guard", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA24A/Right", "CA24A/Controls", *d.PROOFS)


def build(root: Path, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"],
                          cwd=root / "ca24a", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca24a"):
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
