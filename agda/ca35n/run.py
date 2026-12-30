#!/usr/bin/env python3
"""Step CA35N: CA34T's text for many rows by number, with an index of the places that were met in place of the scan of them, compiled. Texts
and references are compared with CA34T's account in Python, which has its own writer, and with CA34T's own way in the same program.
What the index does is counted, keys included, and writing is timed against the scan up to 2,048 numbers: all places different, many
repeats, numbers without a row, and different numbers with one place (doc/reports/REPORT-CA35N.md). Run by hand; the study's check
covers agda/clients/CA35N and agda/test/refused/CA35N only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35n/run.py check'          compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35n/run.py record'         the same, but write agda/ca35n/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35n/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import os
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca35n" / "recorded.txt"

type Keys = tuple[str, ...]


# What this account uses of CA34T's, and its types. It is loaded by its path, so mypy can't see it there.

class Plan(Protocol):
    pass


class Request(Protocol):
    pass


class Spot(Protocol):
    @property
    def choices(self) -> tuple[tuple[str, int], ...]: ...
    @property
    def row(self) -> tuple[int, ...]: ...


class Row(Protocol):
    text: str


class Caller(Protocol):
    @property
    def request(self) -> Request: ...


class Asked(Protocol):
    @property
    def keys(self) -> Keys: ...


class Case(Protocol):
    @property
    def caller(self) -> Caller: ...
    @property
    def ask(self) -> Asked: ...


class Shared(Protocol):
    @property
    def spots(self) -> tuple[Spot, ...]: ...
    @property
    def references(self) -> tuple[int | None, ...]: ...


class Rule(Protocol):
    pass


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


_spec = importlib.util.spec_from_file_location("ca34t_run", HERE / "ca34t" / "run.py")
assert _spec and _spec.loader
before = importlib.util.module_from_spec(_spec)
sys.modules["ca34t_run"] = before
_spec.loader.exec_module(before)

rows: Callable[[Request, Keys], list[Row]] = before.rows
follow: Callable[[Request, dict[str, int]], Row | None] = before.follow
names_of: Callable[[Plan], list[str]] = before.names_of
requested: Callable[[int, tuple[tuple[str, int], ...], Plan], Request] = before.requested
spot_of: Callable[[str], Spot] = before.spot_of
caller_of: Callable[[Request], Caller] = before.caller_of
cases_of: Callable[[random.Random], Iterator[Case]] = before.cases_of
tree: Callable[[int, int], Plan] = before.tree
rule: Callable[[int, int, int, int], Rule] = before.rule
line: Callable[[str, Rule, Keys, tuple[int, ...], Request], str] = before.line
shared: Callable[[Request, Iterable[Spot | None]], Shared] = before.shared
text: Callable[[Shared], str] = before.text
once: Callable[..., tuple[float, dict[str, str]]] = before.once
program_at: Callable[[Path, Path], Program] = before.saving.plans.earlier.Program


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35n: {message}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca35n"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca35n", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return program_at(root / "out" / "Main", root / "ca35n" / ".hpc")


def told(s: Shared) -> str:
    """How many places, and the reference for each number"""
    return f"{len(s.spots)}:" + "".join(" -" if i is None else f" {i}" for i in s.references)


def key_length(z: Spot) -> int:
    """Two bits for each bit, and one at the end of each word: the row, the choices, and each name"""
    return sum(2 * n + 1 for n in (len(z.row), len(z.choices), *(len(name) for name, _ in z.choices)))


def keys_made(s: Shared) -> int:
    return sum(key_length(s.spots[i]) for i in s.references if i is not None)


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    rng = random.Random(3540)
    every = program.path.parent / "all.tix"
    seen: Counter[str] = Counter()

    def same(requests: list[str], want: Sequence[str]) -> None:
        """Each call is one new process."""
        for request, w, got in zip(requests, want, program.ask(requests, every), strict=True):
            if got.strip() != w:
                fail(f"{request}: the program prints {got!r}; expected {w!r}")

    asked: list[tuple[Case, tuple[int, ...], Shared]] = []
    for c in cases_of(rng):
        r = c.caller.request
        found = rows(r, c.ask.keys)
        pool = [rng.randrange(len(found) + 2) for _ in range(rng.randrange(1, 9))]
        numbers = tuple(rng.choice(pool) for _ in range(rng.randrange(16)))
        s = shared(r, (spot_of(found[n].text) if n < len(found) else None for n in numbers))
        there = {n for n in numbers if n < len(found)}
        asked.append((c, numbers, s))
        seen["requests"] += 1
        seen["  without a place"] += not s.spots
        seen["  with a repeat"] += len(there) < sum(i is not None for i in s.references)
        seen["  with two numbers for one place"] += len(s.spots) < len(there)
        seen["  with a miss in front of a row"] += any(i is None and any(j is not None for j in s.references[at:]) for at, i in enumerate(s.references))
        seen["  with a place behind a repeat"] += any(j is not None and any(i is not None and i < j for i in s.references[:at]) and len({i for i in s.references[:at] if i is not None}) < sum(i is not None for i in s.references[:at])
                                                      and j not in s.references[:at] for at, j in enumerate(s.references))
        seen["numbers"] += len(numbers)
        seen["  without a row"] += s.references.count(None)
        seen["places written"] += len(s.spots)

    def lines(engine: str) -> list[str]:
        """The rule is drawn anew, and leaves no trace."""
        return [line(engine, rule(rng.choice((1, 2, 3, 9)), rng.choice((0, 1, 2, 9)), rng.randrange(4), rng.randrange(4)), c.ask.keys, n, c.caller.request) for c, n, _ in asked]

    texts, references = [text(s) for _, _, s in asked], [told(s) for _, _, s in asked]
    for engine in ("j", "w"):
        same(lines(engine), texts)
    for engine in ("e", "g"):
        same(lines(engine), references)
    same(lines("k"), [str(keys_made(s)) for _, _, s in asked])
    # What CA34T's reader, another process, says to the text
    same([f"v 3. {before.asking(c.caller.request)} {t}" for (c, _, _), t in zip(asked, program.ask(lines("j"), every), strict=True)], [before.told(c.caller, s, 3) for c, _, s in asked])
    malformed = [*"jegk", *(f"{e} 0. 0. 0. 0. 0. 0. {before.asking(asked[0][0].caller.request)} 1." for e in "jegk"), "j 1. 1. 1."]
    if refused := [got for got in program.ask(malformed, every) if got != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(asked)} requests with keys and numbers of rows, by the index and by the scan: the whole text, the number of places with all references, and how long all keys are. Three answers for each number from the text of the index",
            *(f"{name}: {amount}" for name, amount in seen.items()), f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Many rows of a plan with 128 blocks and 64 equal bits in front of each name

WAY: Final = rule(16, 2, 3, 2)


@dataclass(frozen=True)
class Load:
    name: str
    caller: Caller
    keys: Keys
    numbers: tuple[int, ...]

    def found(self) -> list[Spot | None]:
        """No plan here has a guard, so row number n has the bits of n. A key that no block asks for changes nothing in the row."""
        made: dict[int, Spot | None] = {}
        amount = len(self.keys)

        def one(n: int) -> Spot | None:
            row = follow(self.caller.request, dict(zip(self.keys, map(int, f"{n:0{amount}b}"), strict=True))) if n < 2 ** amount else None
            return None if row is None else spot_of(row.text)

        for n in self.numbers:
            if n not in made:
                made[n] = one(n)
        return [made[n] for n in self.numbers]


def loads() -> Iterator[Load]:
    rng = random.Random(3541)
    plan = tree(1, 7)
    caller = caller_of(requested(1000, (), plan))
    keys = tuple(names_of(plan)[::-1])
    whole = 2 ** len(keys)
    for amount in (1, 16, 64, 256, 1024, 2048):
        yield Load(f"{amount} numbers, all different", caller, keys, tuple(rng.sample(range(whole), amount)))
    for different in (256, 16, 1):
        pool = rng.sample(range(whole), different)
        yield Load(f"1024 numbers from {different}", caller, keys, tuple(pool[i % different] for i in rng.sample(range(1024), 1024)))
    yield Load("1024 numbers from 80, 16 of them without a row", caller, keys, tuple(rng.choices([*rng.sample(range(whole), 64), *range(whole, whole + 16)], k=1024)))
    # Four more keys that no block asks for, the last ones: 16 numbers in a row for each place
    more = (*keys, *(f"0000000{i:04b}" for i in range(4)))
    first = rng.sample(range(whole), 64)
    yield Load("1024 different numbers, 16 for each of 64 places", caller, more, tuple(rng.sample([16 * n + i for n in first for i in range(16)], 1024)))


@dataclass(frozen=True)
class Run:
    load: Load
    way: str
    line: str
    want: str


WAYS: Final = {"w": "text, scan", "j": "text, index", "g": "references alone, scan", "e": "references alone, index", "k": "all keys to their ends"}


def runs() -> Iterator[tuple[Run, Shared]]:
    for x in loads():
        r = x.caller.request
        s = shared(r, x.found())
        for engine, way in WAYS.items():
            yield Run(x, way, line(engine, WAY, x.keys, x.numbers, r), told(s) if engine in "ge" else str(keys_made(s)) if engine == "k" else text(s)), s


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: places compared by the scan (without, position), bits compared for that (sameID), steps of the index along keys (meet), places put in (put), bits of keys made (two for each `spell` but the last of a word)",
             "request | places | way | without | position | sameID | meet | put | bits of keys made | of"]
    for run, s in runs():
        answer, ticks = program.work(run.line)
        if answer.strip() != run.want:
            fail(f"{run.load.name}, {run.way}: {answer[:2000]}; expected {run.want[:2000]}")
        scan, trie = program.functions(ticks, "CA34T.Once"), program.functions(ticks, "CA11C.Compressed")
        mine = program.functions(ticks, "CA35N.Indexed")
        bits = program.functions(ticks, "Kics.Runtime").get("sameID", 0)
        lines.append(f"{run.load.name} | {len(s.spots)} | {run.way} | {scan.get('without', 0)} | {scan.get('position', 0)} | {bits} | {trie.get('meet', 0)} | {trie.get('put', 0)} | {mine.get('spell', 0)} | {keys_made(s)}")
    return lines


# ---------------------------------------------------------------------------------------------------------------------

LIMIT: Final = 120.0


def measured(program: Path, rounds: int, raw: Path) -> None:
    plan = [("start and stop", "-", "", ""), *((run.load.name, run.way, run.line, run.want) for run, _ in runs())]
    taken: list[list[float]] = [[] for _ in plan]
    allocated: list[int] = [0 for _ in plan]
    print(f"processors {os.cpu_count()}, load before {os.getloadavg()[0]:.2f}")
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "elapsed ms", "allocated bytes"])
        for turn in range(rounds + 1):
            for at in random.Random(turn).sample(range(len(plan)), len(plan)):
                name, way, request, want = plan[at]
                elapsed, seen = once(program, request, want)
                if turn:
                    taken[at].append(elapsed)
                    allocated[at] = int(seen["bytes allocated"])
                    table.writerow([turn, name, way, f"{elapsed:.3f}", seen["bytes allocated"]])
    print(f"limits: {LIMIT:.0f} s, heap 3 GB; -rtsopts; one warm-up, then {rounds} rounds, the order mixed; none stopped or skipped")
    print("elapsed: the whole process, with reading the request; live: the largest in one more run with -G1 -A64k -F0.1")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for (name, way, request, want), times, bytes_ in zip(plan, taken, allocated, strict=True):
        _, seen = once(program, request, want, "-G1", "-A64k", "-F0.1")
        print(f"{name} | {way} | {statistics.median(times):.1f} ({min(times):.1f}-{max(times):.1f}) | {bytes_ / 1e6:.1f} | {int(seen['max_bytes_used']) / 1e6:.2f}")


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
