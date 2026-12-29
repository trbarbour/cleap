#!/usr/bin/env python3
"""Step CA33T: many rows, asked for by number, in one text, compiled. They are selected in chunks with CA33H's kept levels. Texts, the place of
each number, and what another process reads from there are compared with CA33I's account, which has its own writer and strict reader. What
the program does is counted, and writing is timed for close and for scattered rows, with repeats and misses, against CA32H's levels and none
(doc/reports/REPORT-CA33T.md). Run by hand; the study's check covers agda/clients/CA33T and agda/test/refused/CA33T only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33t/run.py check'          compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33t/run.py record'         the same, but write agda/ca33t/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33t/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca33t" / "recorded.txt"

type Keys = tuple[str, ...]


# What this account uses of CA33I's and CA32T's, and its types. They are loaded by their paths, so mypy can't see them there.

class Plan(Protocol):
    pass


class Request(Protocol):
    @property
    def plan(self) -> Plan: ...


class Spot(Protocol):
    pass


class Bundle(Protocol):
    pass


class Row(Protocol):
    text: str


class Caller(Protocol):
    @property
    def request(self) -> Request: ...
    def all_from(self, spots: Iterable[Spot], k: int) -> str: ...
    def on_from(self, z: Spot, k: int) -> str: ...


class Asked(Protocol):
    @property
    def keys(self) -> Keys: ...


class Case(Protocol):
    @property
    def caller(self) -> Caller: ...
    @property
    def ask(self) -> Asked: ...


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


_spec = importlib.util.spec_from_file_location("ca33i_run", HERE / "ca33i" / "run.py")
assert _spec and _spec.loader
sharing = importlib.util.module_from_spec(_spec)
sys.modules["ca33i_run"] = sharing
_spec.loader.exec_module(sharing)
telling = sharing.telling
saving = sharing.saving

VERSION: Final[int] = sharing.VERSION
asking: Callable[[Request], str] = sharing.asking
rows: Callable[[Request, Keys], list[Row]] = sharing.rows
follow: Callable[[Request, dict[str, int]], Row | None] = sharing.follow
names_of: Callable[[Plan], list[str]] = sharing.names_of
requested: Callable[[int, tuple[tuple[str, int], ...], Plan], Request] = sharing.requested
spot_of: Callable[[str], Spot] = sharing.spot_of
bundle: Callable[[int, Request, tuple[Spot, ...]], Bundle] = sharing.Bundle
text: Callable[[Bundle], str] = sharing.text
caller_of: Callable[[Request], Caller] = sharing.Caller.of
cases_of: Callable[[random.Random], Iterator[Case]] = sharing.cases_of
keys_text: Callable[[Keys], str] = telling.keys_text
numbers_text: Callable[[tuple[int, ...]], str] = telling.numbers_text
tree: Callable[[int, int], Plan] = telling.tree


def fail(message: str) -> NoReturn:
    sys.exit(f"ca33t: {message}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca33t"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca33t", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = saving.plans.earlier.Program(root / "out" / "Main", root / "ca33t" / ".hpc")
    return made


# ---------------------------------------------------------------------------------------------------------------------
# How rows are selected

@dataclass(frozen=True)
class Rule:
    """CA33H's: chunks of `size` numbers, levels, how many earlier chunks count, how many numbers a half needs"""
    size: int
    levels: int
    earlier: int
    uses: int

    def numbers(self) -> str:
        return f"{self.size - 1}. {self.levels}. {self.earlier}. {self.uses}."

    def __str__(self) -> str:
        return f"new rule, levels {self.levels}, earlier chunks {self.earlier}, uses {self.uses}"


@dataclass(frozen=True)
class Following:
    """CA32H's levels, as CA33I selects its rows"""
    size: int
    levels: int

    def numbers(self) -> str:
        return f"{self.size - 1}. {self.levels}."

    def __str__(self) -> str:
        return f"CA32H, {self.levels} levels" if self.levels else "only the first list kept"


def line(engine: str, way: Rule | Following, keys: Keys, numbers: tuple[int, ...], r: Request) -> str:
    return f"{engine} {way.numbers()} {keys_text(keys)} {numbers_text(numbers)} {asking(r)}"


def writes(way: Rule | Following) -> str:
    return "t" if isinstance(way, Rule) else "b"


def slots(found: Sequence[object | None]) -> str:
    """What `l` prints"""
    at = iter(range(len(found)))
    return " ".join("-" if row is None else str(next(at)) for row in found)


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    rng = random.Random(3340)
    every = program.path.parent / "all.tix"
    seen: Counter[str] = Counter()

    def same(requests: list[str], want: list[str]) -> None:
        """Each call is one new process."""
        for request, w, got in zip(requests, want, program.ask(requests, every), strict=True):
            if got.strip() != w:
                fail(f"{request}: the program prints {got!r}; expected {w!r}")

    asked: list[tuple[Case, tuple[int, ...]]] = []
    texts: list[str] = []
    places: list[str] = []
    after: list[str] = []
    one_by_one: list[str] = []
    for c in cases_of(rng):
        r = c.caller.request
        found = rows(r, c.ask.keys)
        numbers = [rng.randrange(len(found) + 2) for _ in range(rng.randrange(12))]
        if len(numbers) > 2 and rng.random() < .5:
            numbers.insert(k := rng.randrange(len(numbers)), numbers[k])
        picked = [found[n] if n < len(found) else None for n in numbers]
        spots = [None if row is None else spot_of(row.text) for row in picked]
        there = tuple(z for z in spots if z is not None)
        asked.append((c, tuple(numbers)))
        texts.append(text(bundle(VERSION, r, there)))
        places.append(slots(spots))
        after.append(c.caller.all_from(there, 3))
        one_by_one.append("".join("-;" if z is None else c.caller.on_from(z, 3) for z in spots))
        seen["requests"] += 1
        seen["  without a place"] += not there
        seen["  with a repeat"] += len(set(numbers)) < len(numbers)
        seen["  with a miss in front of a row"] += any(z is None and any(y is not None for y in spots[at:]) for at, z in enumerate(spots))
        seen["numbers"] += len(numbers)
        seen["  without a row"] += spots.count(None)
    # Each request with four rules. The text and the places are the same.
    for _ in range(4):
        rules = [Rule(rng.choice((1, 2, 3, 9)), rng.choice((0, 1, 2, 9)), rng.randrange(4), rng.randrange(4)) for _ in asked]
        same([line("t", w, c.ask.keys, n, c.caller.request) for w, (c, n) in zip(rules, asked, strict=True)], texts)
        same([line("l", w, c.ask.keys, n, c.caller.request) for w, (c, n) in zip(rules, asked, strict=True)], places)
    same([line("b", Following(2, 1), c.ask.keys, n, c.caller.request) for c, n in asked], texts)
    # Another process, three answers from each place. Read by the numbers' places, it is what selecting again gives.
    opened = [f"m 3. {asking(c.caller.request)} {t}" for (c, _), t in zip(asked, texts, strict=True)]
    same(opened, after)
    for answers, at, want in zip(program.ask(opened, every), places, one_by_one, strict=True):
        states = answers.strip().split(";")
        if "".join("-;" if i == "-" else f"{states[int(i)]};" for i in at.split()) != want:
            fail(f"the places {at} lead elsewhere")
    first = asking(asked[0][0].caller.request)
    malformed = ["t", "l", f"t 0. 0. 0. 0. 0. 0. {first} 1.", f"t 0. 0. 0. 1. 0. {first}", f"l 0. 0. 0. x 0. 0. {first}", f"q 0. 0. 0. 0. 0. 0. {first}"]
    if refused := [got for got in program.ask(malformed, every) if got != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(asked)} requests with keys and numbers of rows, each with four rules drawn from sizes 1, 2, 3, 9, levels 0, 1, 2, 9, 0 to 3 earlier chunks and 0 to 3 uses:",
            "text, places, and what a new process reads from each place", *(f"{name}: {amount}" for name, amount in seen.items()), f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Many rows of larger plans, with 64 equal bits in front of each name

CHUNKS: Final = (Following(16, 0), Following(16, 2), Rule(16, 2, 1, 1), Rule(16, 2, 3, 1), Rule(16, 2, 3, 2))
SINGLE: Final = (Following(1, 0), Following(1, 2), Rule(1, 2, 3, 2), Rule(1, 2, 7, 2))
READ: Final = ("read all", "from single texts", "by number again")


@dataclass(frozen=True)
class Load:
    name: str
    caller: Caller
    keys: Keys
    numbers: tuple[int, ...]
    ways: tuple[Rule | Following, ...]
    read: bool

    def found(self) -> list[Row | None]:
        """No plan here has a guard, so row number n has the bits of n."""
        amount = len(self.keys)

        def one(n: int) -> Row | None:
            return follow(self.caller.request, dict(zip(self.keys, map(int, f"{n:0{amount}b}"), strict=True))) if n < 2 ** amount else None

        return [one(n) for n in self.numbers]


def loads() -> Iterator[Load]:
    rng = random.Random(3341)
    for depth in (5, 7):
        plan = tree(1, depth)
        caller = caller_of(requested(1000, (), plan))
        names = tuple(names_of(plan))
        whole = 2 ** len(names)
        close = [whole - 100 + rng.randrange(120) for _ in range(256)]
        moving = [n for i in range(16) for n in rng.choices(range(whole // 16 * i, whole // 16 * i + 18), k=16)]
        wide = [rng.randrange(whole + whole // 5) for _ in range(256)]
        turns = [n for i in range(64) for n in (whole // 8 + i // 2, whole - 20 + i // 2)]
        for order, keys in (("splits on the last keys", names[::-1]), ("splits on the first keys", names)):
            at = f"{2 ** depth} blocks, {order}"
            yield Load(f"{at}, 256 close", caller, keys, tuple(close), CHUNKS, order.endswith("last keys"))
            yield Load(f"{at}, 256 in a window that moves", caller, keys, tuple(moving), CHUNKS, False)
            yield Load(f"{at}, 256 scattered", caller, keys, tuple(wide), CHUNKS, order.endswith("last keys"))
            yield Load(f"{at}, 128 single ones from two places in turn", caller, keys, tuple(turns), SINGLE, False)


@dataclass(frozen=True)
class Run:
    load: Load
    way: str
    line: str
    want: str


def runs() -> Iterator[Run]:
    for x in loads():
        found = x.found()
        singles = [row.text for row in found if row is not None]
        r = x.caller.request
        one = text(bundle(VERSION, r, tuple(map(spot_of, singles))))
        for way in x.ways:
            yield Run(x, f"write, {way}", line(writes(way), way, x.keys, x.numbers, r), one)
        if x.read:
            after = x.caller.all_from(map(spot_of, singles), 1)
            each = iter(map(spot_of, singles))
            yield Run(x, READ[0], f"m 1. {asking(r)} {one}", after)
            yield Run(x, READ[1], " ".join(["i 1.", asking(r), *singles]), after)
            yield Run(x, READ[2], f"p 15. 2. 1. {keys_text(x.keys)} {numbers_text(x.numbers)} {asking(r)}", "".join("-;" if row is None else x.caller.on_from(next(each), 1) for row in found))


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: labels looked through for the halves of the blocks (going), numbers compared with the size of a half (compared), numbers counted to see if a half is used (used), digits read",
             "request | numbers, different ones, misses | symbols of the text | way | going | compared | used | digits read"]
    for run in runs():
        answer, ticks = program.work(run.line)
        if answer.strip() != run.want:
            fail(f"{run.load.name}, {run.way}: {answer[:2000]}; expected {run.want[:2000]}")
        numbers = run.load.numbers
        going = program.functions(ticks, "CA27P.Merge").get("going", 0)
        below = program.functions(ticks, "CA30H.Batch").get("below", 0)
        used = program.functions(ticks, "CA33H.Policy").get("reaches", 0)
        read = program.functions(ticks, "CA22B.Text").get("read'45'digit", 0)
        size = len(run.want) if run.way.startswith("write") else len(run.line)
        lines.append(f"{run.load.name} | {len(numbers)}, {len(set(numbers))}, {run.load.found().count(None)} | {size} | {run.way} | {going} | {below} | {used} | {read}")
    return lines


# ---------------------------------------------------------------------------------------------------------------------

LIMIT: Final = 120.0


def once(program: Path, request: str, want: str, *options: str) -> tuple[float, dict[str, str]]:
    begin = time.perf_counter()
    done = subprocess.run([str(program), "+RTS", "-t", "--machine-readable", "-M3G", *options, "-RTS"], input=request, capture_output=True, text=True, timeout=LIMIT, check=True)
    taken = 1000 * (time.perf_counter() - begin)
    if done.stdout.strip() != want:
        fail(f"a wrong answer to {request[:500]}")
    return taken, dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))


def measured(program: Path, rounds: int, raw: Path) -> None:
    plan = [("start and stop", "-", "", ""), *((run.load.name, run.way, run.line, run.want) for run in runs())]
    taken: list[list[float]] = [[] for _ in plan]
    print(f"processors {os.cpu_count()}, load before {os.getloadavg()[0]:.2f}")
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "elapsed ms"])
        for turn in range(rounds + 1):
            for at in random.Random(turn).sample(range(len(plan)), len(plan)):
                name, way, request, want = plan[at]
                elapsed, _ = once(program, request, want)
                if turn:
                    taken[at].append(elapsed)
                    table.writerow([turn, name, way, f"{elapsed:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap 3 GB; -rtsopts; one warm-up, then {rounds} rounds, the order mixed; none stopped or skipped")
    print("elapsed: the whole process, with reading the request; allocated and live: one more run with -G1 -A64k -F0.1, but for the single texts with GHC's usual collections, since frequent ones take over 120 s there")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for (name, way, request, want), times in zip(plan, taken, strict=True):
        _, seen = once(program, request, want, *(() if way == READ[1] else ("-G1", "-A64k", "-F0.1")))
        print(f"{name} | {way} | {statistics.median(times):.1f} ({min(times):.1f}-{max(times):.1f}) | {int(seen['bytes allocated']) / 1e6:.1f} | {int(seen['max_bytes_used']) / 1e6:.2f}")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = build(Path(name), "-fhpc")
                report = "\n".join([*compared(program), *counted(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case ["measure", number, file] if number.isdigit() and int(number) >= 5:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name), "-rtsopts").path, int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
