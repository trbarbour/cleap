#!/usr/bin/env python3
"""Step CA25J: a client that keeps no answer of a replay and makes no costly move, compiled (doc/trace/CA25J.md). Run by hand; the
study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca25j/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25j/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

1. For small searches, all four pairs of stores and credits around the number, the client and CA24A's print what CA24A's model
   expects. The model has one list of transitions and three numbers. Two wrong clients are told from the right ones.
2. No proof is compiled into the client.
3. GHC counts, in a build without its optimiser, the transitions of each store's machine: as many as CA24A's client makes.
4. Live data: the client needs less than 1 MB for a replay that finds many answers in one call, and CA24A's needs more.
5. Time, allocation, the most live data at any time, and the live data at the pauses. No threshold.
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
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("ca24a", HERE / "ca24a" / "run.py")
assert spec and spec.loader
a = importlib.util.module_from_spec(spec)
sys.modules["ca24a"] = a
spec.loader.exec_module(a)          # the model, CA23D's sizes and pairs of stores, and CA21A's trees and samples

WAYS: Final = {"f": "this client", "a": "CA24A's client", "g": "wrong: charges the grant", "r": "wrong: a move gives the credit back"}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca25j: {message}")


def model(tree: str, n: int, first: int, number: int, credit: int, doings: str) -> "a.Told":                      # type: ignore[name-defined]
    return a.model("a", tree, n, first, number, credit, doings)


# 1 ------------------------------------------------------------------------------------------------------------------------------

def small(program: Path) -> None:
    # Written by hand. The tree c of height 1 waits (1), a round opens (2), and there are two equal answers (3, 4).
    by_hand = [("fc 1 0 l 3 6 w2 p1,9 w9 c w9 l p1,9", "suspended 1 | 2\nsuspended 1 | 0\nthere | 1\nsuspended 3 | 0\nthere | 3\ndeclined 3 0 | 0\nanswered 1 up to 4 exhausted | 0\n"),
               ("fc 1 0 c 3 5 w9 c p1,9", "there | 3\ndeclined 3 2 | 0\nanswered 1 up to 4 exhausted | 0\n"),
               ("fc 1 0 c 5 9 w3 w9", "suspended 2 | 3\nno such number | 1\n"), ("gc 1 0 c 5 9 w3 w9", "suspended 2 | 3\nno such number | 2\n"),
               ("rc 1 0 l 3 4 w9 c w9", "there | 3\nsuspended 3 | 0\nthere | 3\n"), ("fc 1 0 l 3 4 w9 c w9", "there | 3\ndeclined 3 1 | 0\nthere | 0\n"),
               ("fc 1 0 l 1x 9 w3", "no number\n"), ("fc 1 0 x 1 9 w3", "not a request\n"), ("xc 1 0 l 1 9 w3", "not a request\n")]
    asked: list[tuple[str, str]] = []
    rng = random.Random(25)
    for tree, places in a.d.SIZES.items():
        for (n, first), (one, other) in product(places, a.d.PAIRS):
            length = sum(1 for _ in a.m.events(a.m.TREES[tree](n), first)) if tree in "ck" else 9 if tree == "d" else 12
            for number in sorted({0, length // 2, length - 1, length, length + 1, length + 4}):
                for credit in (max(number - 1, 0), number, max(2 * number - 1, 0), 2 * number, 3 * number + 2, 10 ** 30):
                    words = [f"w{rng.choice((number, number // 2))}"] + [rng.choice((f"w{rng.randrange(length + 2)}", "w99", "w0", one, other, f"p{rng.randrange(3)},{rng.randrange(6)}", "p1,5")) for _ in range(12)]
                    doings = " ".join(words)
                    asked.append((f"{tree} {n} {first} {one} {number} {credit} {doings}", model(tree, n, first, number, credit, doings).text))

    def output(request: str) -> str:
        return a.m.sampled(program, request).output
    with ThreadPoolExecutor(4) as pool:
        for (request, want), got in zip(by_hand, pool.map(output, [r for r, _ in by_hand])):
            if got != want:
                fail(f"'{request}' prints {got!r}; expected {want!r}")
        texts = {way: list(pool.map(output, [way + r for r, _ in asked])) for way in WAYS}
    for way in "fa":
        for (request, want), got in zip(asked, texts[way]):
            if got != want:
                fail(f"'{way}{request}' prints {got[:600]!r}; expected {want[:600]!r}")
    seen = {what: sum(what in want for _, want in asked) for what in a.VERDICTS}
    if min(seen.values()) < 30:
        fail(f"the small searches hardly reach some verdict: {seen}")
    told = {WAYS[way]: sum(got != want for (_, want), got in zip(asked, texts[way])) for way in "gr"}
    if not all(told.values()):
        fail(f"a wrong client isn't told: {told}")
    print(f"small searches: {len(asked)} requests to each of two clients, and {len(by_hand)} written by hand, printed what is expected; requests that show each verdict: {seen}; requests that tell a wrong client: {told}")


# 3 ------------------------------------------------------------------------------------------------------------------------------

MACHINES: Final = {"l": r"CA14G\.Machine", "c": r"CA17D\.Machine"}


def advances(program: Path, request: str) -> tuple[str, dict[str, int]]:
    """What is printed, and the transitions but for openings that each machine made."""
    done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=request + "\n", cwd=program.parent, capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"'{request}' failed when profiled: {done.stderr[-300:]}")
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()
    return done.stdout, {store: sum(int(found[1]) for text in lines
                                    if (found := re.match(rf"\s*du?_advance_\d+\s+MAlonzo\.Code\.{module}\s.*?\s\d+\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", text)))
                         for store, module in MACHINES.items()}


def counts(program: Path) -> None:
    print("what is done | stores | credit | charges | transitions of pages | nodes that GHC counted, list and compressed | the same for CA24A's client")
    for tree, n, first, number, credit, what, doings in a.LOADS:
        for one, other in a.d.PAIRS:
            done = doings.format(one, other)
            want, made = model(tree, n, first, number, credit, done), {}
            for way in "fa":
                text, made[way] = advances(program, f"{way}{tree} {n} {first} {one} {number} {credit} {done}")
                if text != want.text:
                    fail(f"{way} {one}{other}, {what}: {text[-300:]!r}; expected {want}")
            print(f"{what} | {one}{other} | {credit} | {want.replayed} | {want.paged} | {made['f']['l']}, {made['f']['c']} | {made['a']['l']}, {made['a']['c']}")
            if made["f"] != made["a"] or not 0 < sum(made["f"].values()) <= want.replayed + want.paged or want.replayed > credit:
                fail(f"{one}{other}, {what}: {made}; {want}")


# 4 and 5 ------------------------------------------------------------------------------------------------------------------------

LOADS: Final = {"65,535 different answers, depth first": ("k", 16, 16, 196605), "65,535 equal answers, depth first": ("c", 16, 16, 131070),
                "a wide frontier, no answer yet": ("c", 16, 0, 65551), "a wide frontier, and 32,768 answers": ("c", 16, 0, 98319)}
ROUNDS: Final = 7


def asking(load: str, one: str, other: str, calls: int) -> tuple[str, "a.Told"]:                                  # type: ignore[name-defined]
    """The replay in so many calls, a move, the replay again, a move that is declined, and a page."""
    tree, n, first, number = LOADS[load]
    replay = " ".join([f"w{-(-number // calls)}"] * calls)
    doings, credit = f"{replay} {other} {replay} {one} p1,99", 2 * number + 1
    return f"{tree} {n} {first} {one} {number} {credit} {doings}", model(tree, n, first, number, credit, doings)


def held(program: Path, request: str) -> list[int]:
    """The bytes in use at each pause, after all garbage is collected."""
    done = subprocess.run([str(program), "weigh", "+RTS", "-T", "-RTS"], input=request + "\n", capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"'{request[:80]}' failed when weighed: {done.stderr[-300:]}")
    return [int(line) for line in done.stderr.split()]


def most_live(program: Path, request: str) -> float:
    return a.m.sampled(program, request, a.FREQUENT).live


def little(program: Path) -> None:
    print("stores | client | most live MB, one call for each replay | at a pause")
    for one, other in a.d.PAIRS:
        request, _ = asking("65,535 different answers, depth first", one, other, 1)
        for way in "fa":
            live, pauses = most_live(program, way + request), max(held(program, way + request)) / 1e6
            print(f"{one}{other} | {WAYS[way]} | {live:.2f} | {pauses:.2f}")
            if (live < 1) != (way == "f"):
                fail(f"{one}{other}, {WAYS[way]}: {live:.2f} MB in use")


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    rows, lines = [], ["load | calls for each replay | stores | client | median ms (least to most) | allocated MB | most live MB | most live MB at a pause"]
    for load, calls in product(LOADS, (1, 10, 1000)):
        asked = {(one + other, way): asking(load, one, other, calls) for one, other in (("l", "l"), ("c", "c"), ("l", "c")) for way in "fa"}
        times: dict[tuple[str, str], list[float]] = {key: [] for key in asked}
        allocated: dict[tuple[str, str], float] = {}
        for round_ in range(ROUNDS + 1):                    # the first is a warm-up
            at = round_ % len(asked)
            for key in [*asked][at:] + [*asked][:at]:
                request, want = asked[key]
                sample = a.m.sampled(program, key[1] + request)
                if sample.output != want.text or a.last(want) != "answered" or f"declined {LOADS[load][3]} 1 | 0" not in want.text:
                    fail(f"{load}, {key}: prints {sample.output[-200:]!r}")
                allocated[key] = sample.allocated
                rows.append((load, calls, key[0], WAYS[key[1]], round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
                if round_:
                    times[key].append(1000 * sample.elapsed)
        for key, t in times.items():
            request = key[1] + asked[key][0]
            lines.append(f"{load} | {calls} | {key[0]} | {WAYS[key[1]]} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {most_live(program, request):.2f} | {max(held(program, request)) / 1e6:.2f}")
            print(lines[-1], flush=True)
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "calls for each replay", "stores", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA25J/Right", "CA25J/Controls", "CA24B/Exact", *a.PROOFS)


def build(root: Path, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"],
                          cwd=root / "ca25j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "ca25j"):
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
        little(program)
        counts(build(root, "counted", "-O0", "-prof", "-fprof-auto-top"))


if __name__ == "__main__":
    main()
