#!/usr/bin/env python3
"""Step CA17E: what three ways of reading the first k answers hold in memory (doc/reports/REPORT-CA17E.md). Run by hand; the
study's check covers agda/clients/CA17E and agda/test/refused/CA17E only. After `nix-shell agda/toolchain.nix --run`:

    'python3 agda/ca17e/reading.py check'      the output of each way on small trees, against an account without a search; 2 minutes
    'python3 agda/ca17e/reading.py memory'     the check, then the most live memory seen; with GHC's optimisation, as Agda
                                               compiles, and without it; 4 minutes

Works on a copy. Programs are started by CA11I's launcher, through CA13A's `run`. Nothing is timed.
"""
import importlib.util
import itertools
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("ca16a", HERE / "ca16a" / "waiting.py")
assert spec and spec.loader
waiting = importlib.util.module_from_spec(spec)
sys.modules["ca16a"] = waiting
spec.loader.exec_module(waiting)
stream = waiting.stream

WAYS: Final = {"t": "`take`, its list and then its status", "r": "the reader", "h": "the reader, and the status from the stream that was kept"}
TREES: Final = {"f": "full", "c": "climb", "u": "upTo", "t": "triangle"}
OFTEN: Final = ("-G1", "-A64k", "-F0.1")


def priced(tree: str, n: int) -> "waiting.Priced":      # type: ignore[name-defined]
    """Each answer in its order, with its price. The full tree has 2^(n + 1) leaves at one depth."""
    match tree:
        case "f":
            return [((x,), n + 1) for x in range(2 ** (n + 1))]
        case "c":
            return waiting.priced("k", n)
        case _:
            return waiting.priced(tree, n)


@dataclass(frozen=True)
class Request:
    way: str
    tree: str
    n: int
    fuel: int
    k: int

    def text(self) -> str:
        return f"{self.way}{self.tree} {self.n} {self.fuel} {self.k}"

    def expected(self) -> str:
        every = priced(self.tree, self.n)
        found = [answer for answer, price in every if price <= self.fuel]
        checksum = 0
        for number in itertools.chain.from_iterable(found[:self.k]):
            checksum = (31 * checksum + number + 1) % 1000003
        end = "exhausted" if len(found) == len(every) else "cut"
        # The end is seen with a place left. Who has kept the stream can always ask for it.
        return f"{checksum} {end if self.way == 'h' or self.k > len(found) else 'unknown'}\n"


# Written by hand from the meaning of the requests.
BY_HAND: Final = {"ru 2 2 0": "0 unknown\n", "ru 2 2 3": "2946 unknown\n", "ru 2 2 4": "2946 exhausted\n", "tc 2 1 1": "3 unknown\n", "tc 2 1 2": "3 cut\n", "hu 2 2 0": "0 exhausted\n"}


def build(root: Path, *options: str) -> "stream.Timed":      # type: ignore[name-defined]
    for part in ("src", "clients", "ca17e"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={o}" for o in options), "Main.agda"],
                          cwd=root / "ca17e", capture_output=True, text=True)
    if done.returncode != 0:
        waiting.fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    code = root / "out" / "MAlonzo" / "Code"
    if proofs := [m for m in ("CA17E/Boundary", "CA17E/Certified", "CA11J/StreamsCertified", "CA13A/Agreement") if (code / f"{m}.hs").exists()]:
        waiting.fail(f"proofs are compiled into the program: {proofs}")
    return stream.launched(root, root / "out" / "Main")


def sampled(timed: "stream.Timed", q: Request, options: tuple[str, ...] = ()) -> "stream.Sample":      # type: ignore[name-defined]
    sample = stream.run(timed, q.text(), q.expected(), options)
    if sample is None:
        waiting.fail(f"'{q.text()}' was stopped by a limit")
    return sample


def check(timed: "stream.Timed") -> None:      # type: ignore[name-defined]
    for text, want in BY_HAND.items():
        head, n, fuel, k = text.split()
        if (own := Request(head[0], head[1], int(n), int(fuel), int(k)).expected()) != want:
            waiting.fail(f"the account says {own!r} for '{text}', and by hand it is {want!r}")
    jobs = [Request(way, tree, n, fuel, k) for way in WAYS for tree in TREES for n in range(4)
            for fuel in range(max(price for _, price in priced(tree, n)) + 2) for k in range(len(priced(tree, n)) + 2)]
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda q: sampled(timed, q), jobs))
    for text in ("xu 2 2 2", "rx 2 2 2", "ru 2 2", "ru 2 2 x"):
        if stream.run(timed, text, "not a request\n") is None:
            waiting.fail(f"'{text}' was stopped")
    print(f"answers: {len(jobs)} runs printed what was expected", flush=True)


# A tree, its sizes, and the places asked for: one more than there are answers, or half as many.
ROWS: Final = (("f", (11, 13, 15), "all"), ("f", (11, 13, 15), "half"), ("u", (500, 1000, 2000), "all"), ("t", (32, 64, 128), "all"))


def table(timed: "stream.Timed", title: str, rows: Sequence[tuple[str, tuple[int, ...], str]]) -> None:      # type: ignore[name-defined]
    print(f"\n{title}")
    for tree, sizes, places in rows:
        print(f"{TREES[tree]}, {places} | " + " | ".join(map(str, sizes)))
        for way in WAYS:
            live = []
            for n in sizes:
                every = priced(tree, n)
                q = Request(way, tree, n, max(price for _, price in every), len(every) + 1 if places == "all" else len(every) // 2)
                live.append(sampled(timed, q, OFTEN).live)
            print(f"{WAYS[way]} | " + " | ".join(f"{x:.2f}" for x in live), flush=True)


def main() -> None:
    if sys.argv[1:] not in (["check"], ["memory"]):
        waiting.fail("give `check` or `memory`")
    with tempfile.TemporaryDirectory() as one, tempfile.TemporaryDirectory() as two:
        timed = build(Path(one))
        check(timed)
        if sys.argv[1] == "memory":
            print("Most live MB seen, from one run each that collects after every 64 KB: a lower bound")
            table(timed, "As Agda compiles, with -O", ROWS)
            table(build(Path(two), "-O0"), "With -O0", ROWS[:2])


if __name__ == "__main__":
    main()
