#!/usr/bin/env python3
"""Step CA16A: what the stores hold while right sides wait (doc/reports/REPORT-CA16A.md). Run by hand; the study's check
covers agda/clients/CA16A and agda/test/refused/CA16A only. After `nix-shell agda/toolchain.nix --run`:

    'python3 agda/ca16a/waiting.py check'                      the output of every engine and stream on small trees; 1 minute
    'python3 agda/ca16a/waiting.py memory'                     the check, then peak live memory as the trees grow; 7 minutes
    'python3 agda/ca16a/waiting.py census'                     the nodes alive at the first answer of `climb`, by GHC's heap
                                                               census, against CA16A.Cost
    'python3 agda/ca16a/waiting.py measure <rounds> <raw.csv>' the check, then the clock; 20 minutes with 7 rounds
    'python3 agda/ca16a/waiting.py summary <raw.csv>'          the table of a recorded file; needs no toolchain

Works on a copy. Programs are started by CA11I's launcher, through CA13A's `run`. Run nothing else while it measures.
"""
import csv
import importlib.util
import itertools
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import astuple, dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("ca13a", HERE / "ca13a" / "stream.py")
assert spec and spec.loader
stream = importlib.util.module_from_spec(spec)
sys.modules["ca13a"] = stream
spec.loader.exec_module(stream)

STORES: Final = {"l": "list", "t": "plain trie", "c": "compressed"}
WAYS: Final = {"s": "strict", "w": "waiting", "a": "stream"}
TREES: Final = {"k": "climb", "b": "climb's tree, short names", "g": "climb's tree, short names, numbers as generated", "u": "upTo", "t": "triangle"}
OFTEN: Final = ("-G1", "-A256k", "-F0.1")         # every collection sees all live data, and there are many


def fail(message: str) -> NoReturn:
    sys.exit(f"ca16a: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What must be printed, from the meaning of the programs and with no search. An answer comes with its price, the number
# of open choices on the way to it.

Priced = list[tuple[tuple[int, ...], int]]


def up_to(m: int) -> Priced:
    """m first, and each smaller number one choice later. The last choice decides both 1 and 0."""
    return [((x,), m - x + 1 if x else m) for x in range(m, -1, -1)]


def priced(tree: str, n: int) -> Priced:
    match tree:
        case "k" | "b" | "g":
            return up_to(n)[::-1]                 # the same choices, and each one's sides are exchanged
        case "u":
            return up_to(n)
        case "t":
            return [((x, y), p + q) for (x,), p in up_to(n) for (y,), q in up_to(x)]
    fail(f"no such tree: {tree}")


@dataclass(frozen=True)
class Request:
    tree: str
    demand: str
    n: int
    fuel: int

    def text(self, engine: str) -> str:
        return f"{engine}{self.tree}{self.demand} {self.n} {self.fuel}"

    def expected(self) -> str:
        every = priced(self.tree, self.n)
        found = [answer for answer, price in every if price <= self.fuel]
        if self.demand == "f":                    # a full stop ends the list of the answers asked for
            shown = [f"({v[0]},{v[1]}) " if len(v) == 2 else f"{v[0]} " for v in found[:1]]
            return "".join(shown) + ".\n"
        checksum = 0
        for number in itertools.chain.from_iterable(found):
            checksum = (31 * checksum + number + 1) % 1000003
        return f"{checksum} {'exhausted' if len(found) == len(every) else 'cut'}\n"


def whole(tree: str, n: int, demand: str = "c") -> Request:
    """With just enough fuel for every answer."""
    return Request(tree, demand, n, max(price for _, price in priced(tree, n)))


ENGINES: Final = [s + w for s in STORES for w in WAYS]


def called(engine: str) -> str:
    return f"{STORES[engine[0]]}, {WAYS[engine[1]]}"


# ---------------------------------------------------------------------------------------------------------------------
# Building and checking

def build(root: Path) -> "stream.Timed":       # type: ignore[name-defined]
    for part in ("src", "clients", "ca16a"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"],
                          cwd=root / "ca16a", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    code = root / "out" / "MAlonzo" / "Code"
    if proofs := [m for m in ("CA16A/Cost", "CA16A/Controls", "CA11J/StreamsCertified", "CA11C/Agreement", "Cubical") if (code / m).exists() or (code / f"{m}.hs").exists()]:
        fail(f"proofs are compiled into the program: {proofs}")
    return stream.launched(root, root / "out" / "Main")


def sampled(timed: "stream.Timed", engine: str, q: Request, options: Sequence[str] = ()) -> "stream.Sample":      # type: ignore[name-defined]
    sample = stream.run(timed, q.text(engine), q.expected(), options)
    if sample is None:
        fail(f"'{q.text(engine)}' was stopped by a limit")
    return sample


# Written by hand from the meaning of the requests.
BY_HAND: Final = {"kc 2 2": "1026 exhausted\n", "kc 2 1": "3 cut\n", "kf 2 2": "0 .\n", "kf 2 1": "2 .\n", "kf 2 0": ".\n", "uc 1 1": "63 exhausted\n"}


def check(timed: "stream.Timed") -> None:      # type: ignore[name-defined]
    for text, want in BY_HAND.items():
        name, n, fuel = text.split()
        if (own := Request(name[0], name[1], int(n), int(fuel)).expected()) != want:
            fail(f"the account says {own!r} for '{text}', and by hand it is {want!r}")
    small = [Request(tree, demand, n, fuel) for tree in TREES for demand in "cf" for n in range(6) for fuel in range(whole(tree, n).fuel + 2)]
    jobs = [(engine, q) for engine in ENGINES for q in small]
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda job: sampled(timed, *job), jobs))
    for text in ("xsku 2 2", "csxc 2 2", "cskc 2", "cskx 2 2"):
        if stream.run(timed, text, "not a request\n") is None:
            fail(f"'{text}' was stopped")
    print(f"answers: {len(jobs)} runs printed what was expected, on {len(ENGINES)} engines and streams")


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

GROWING: Final = {"k": (500, 1000, 2000), "b": (500, 1000, 2000), "g": (500, 1000, 2000), "u": (500, 1000, 2000), "t": (32, 64, 128)}


def memory(timed: "stream.Timed") -> None:      # type: ignore[name-defined]
    print("Peak live MB, from one run each that collects after every 256 KB: a lower bound")
    for demand, what in (("c", "all answers, then the status"), ("f", "the first answer")):
        for tree, sizes in GROWING.items():
            if demand == "f" and tree != "k":
                continue
            print(f"\n{TREES[tree]}, {what} | " + " | ".join(map(str, sizes)))
            for engine in ENGINES:
                print(f"{called(engine)} | " + " | ".join(f"{sampled(timed, engine, whole(tree, n, demand), OFTEN).live:.2f}" for n in sizes), flush=True)


Look = dict[str, int]      # bytes alive, by kind of closure


def looks_at(timed: "stream.Timed", engine: str, q: Request, *options: str) -> list[Look]:      # type: ignore[name-defined]
    with tempfile.TemporaryDirectory() as name:
        command = [str(timed.program), "+RTS", "-hT", "-i0.00001", "-G1", *options, f"-po{name}/x", "-RTS"]
        done = subprocess.run(command, input=q.text(engine) + "\n", text=True, capture_output=True, check=True, cwd=name)
        if done.stdout != q.expected():
            fail(f"'{q.text(engine)}' prints {done.stdout!r}")
        looks = re.findall(r"BEGIN_SAMPLE [\d.]+\n(.*?)END_SAMPLE", (Path(name) / "x.hp").read_text(), re.S)
    return [{kind: int(size) for kind, size in (line.rsplit("\t", 1) for line in look.splitlines())} for look in looks]


def nodes_in(look: Look) -> int:
    """Of the compressed store. A node is a header and four fields, of 8 bytes each."""
    return sum(size for kind, size in look.items() if "C_node" in kind) // 40


def largest(look: Look) -> str:
    return "; ".join(f"{kind} {size / 1e6:.2f}" for kind, size in sorted(look.items(), key=lambda x: -x[1])[:3])


def census(timed: "stream.Timed") -> None:      # type: ignore[name-defined]
    print("the first answer of climb | nodes of the store alive at most | CA16A.Cost: n(n - 1)/2 | largest kinds then, MB")
    for engine, n in (("ca", 250), ("ca", 500), ("ca", 1000), ("ca", 2000), ("cs", 1000), ("cw", 1000)):
        q = whole("k", n, "f")
        best = max(looks_at(timed, engine, q, "-A16k", "-F0.02"), key=nodes_in)
        # The census comes at collections, by a timer, so it may miss the peak by a moment. It can't find more than there is.
        if not 0.95 * n * (n - 1) / 2 <= nodes_in(best) <= n * (n - 1) // 2:
            fail(f"'{q.text(engine)}': {nodes_in(best)} nodes are alive, and CA16A.Cost says {n * (n - 1) // 2}")
        print(f"{q.text(engine)} | {nodes_in(best)} | {n * (n - 1) // 2} | {largest(best)}", flush=True)
    print("\nall answers, then the status | most alive at once, MB | largest kinds then, MB")
    for engine, tree in (("ls", "k"), ("lw", "k"), ("la", "k"), ("ls", "b"), ("lw", "b"), ("la", "b"), ("ls", "g"), ("la", "g"), ("ls", "u")):
        q = whole(tree, 1000)
        best = max(looks_at(timed, engine, q, "-A64k", "-F0.1"), key=lambda k: sum(k.values()))
        print(f"{q.text(engine)} | {sum(best.values()) / 1e6:.2f} | {largest(best)}", flush=True)


TIMED: Final = [whole("k", 1000), whole("k", 2000), whole("k", 2000, "f"), whole("b", 2000), whole("u", 2000), whole("t", 128)]


def measure(timed: "stream.Timed", rounds: int, raw: Path) -> None:      # type: ignore[name-defined]
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    with raw.open("w", newline="") as file:
        file.write(f"# {time.strftime('%Y-%m-%d %H:%M', time.gmtime())} UTC; {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; round 0 is a warm-up\n")
        rows = csv.writer(file, lineterminator="\n")
        rows.writerow(["round", "engine", "tree", "demand", "n", "fuel", *stream.FIELDS])
        for turn in range(rounds + 1):
            # The engines of one request run one after another. Which comes first changes from round to round, and so does the direction.
            for q in TIMED if turn % 2 else reversed(TIMED):
                for engine in (ENGINES[turn % 9:] + ENGINES[:turn % 9])[::1 if turn % 2 else -1]:
                    sample = sampled(timed, engine, q)
                    rows.writerow([turn, engine, *astuple(q), *(f"{x:.3f}" if isinstance(x, float) else x for x in astuple(sample))])
            print(f"round {turn} of {rounds}", file=sys.stderr, flush=True)


def summary(raw: Path) -> None:
    lines = raw.read_text().splitlines()
    taken: dict[tuple[Request, str], dict[int, list[float]]] = {}
    for turn, engine, tree, demand, n, fuel, *numbers in csv.reader(lines[2:]):
        taken.setdefault((Request(tree, demand, int(n), int(fuel)), engine), {})[int(turn)] = [float(x) for x in numbers]
    rounds = max(map(max, taken.values()))
    if set(taken) != set(itertools.product(TIMED, ENGINES)) or any(sorted(t) != list(range(rounds + 1)) for t in taken.values()):
        fail("runs are missing")
    print(lines[0].removeprefix("# "))
    print(f"medians of {rounds} rounds, with the range of the time; `memory` looks closer at what is alive")
    print("tree | demand | engine | elapsed ms | gc cpu ms | allocated MB | copied MB | collections, major | held MB | resident MB | most live MB seen")
    for q, engine in itertools.product(TIMED, ENGINES):
        columns = list(zip(*(taken[q, engine][turn] for turn in range(1, rounds + 1)), strict=True))
        mid = dict(zip(stream.FIELDS, map(statistics.median, columns), strict=True))
        print(f"{TREES[q.tree]} {q.n} | {'first answer' if q.demand == 'f' else 'all, then status'} | {called(engine)} | {mid['elapsed ms']:.1f} ({min(columns[0]):.1f}-{max(columns[0]):.1f}) | "
              f"{mid['gc cpu ms']:.1f} | {mid['allocated MB']:.1f} | {mid['copied MB']:.1f} | {mid['collections']:.0f}, {mid['major']:.0f} | {mid['held MB']:.1f} | {mid['resident MB']:.1f} | {mid['live MB']:.2f}")


def main() -> None:
    match sys.argv[1:]:
        case ["summary", file]:
            return summary(Path(file))
        case ["check" | "memory" | "census"]:
            pass
        case ["measure", number, _] if number.isdigit() and int(number) >= 5:
            pass
        case _:
            fail("give `check`, `memory`, `census`, `measure <rounds, at least 5> <raw.csv>` or `summary <raw.csv>`")
    with tempfile.TemporaryDirectory() as name:
        timed = build(Path(name))
        check(timed)
        match sys.argv[1]:
            case "memory":
                memory(timed)
            case "census":
                census(timed)
            case "measure":
                measure(timed, int(sys.argv[2]), Path(sys.argv[3]).resolve())


if __name__ == "__main__":
    main()
