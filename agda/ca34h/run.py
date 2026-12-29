#!/usr/bin/env python3
"""Step CA34H: the exact number of a union from pairs and triples, if of any four blocks two are apart. Nothing is claimed by the caller.
Each verdict is compared with an account that lists the rows of each block, and with CA33D's test, which is given three classes. What
the program does is counted and timed (doc/reports/REPORT-CA34H.md). Run by hand; the study's check covers agda/clients/CA34H and
agda/test/refused/CA34H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca34h/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34h/run.py record'         the same, but write agda/ca34h/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34h/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. Families, blocks and the reading of counts and times
are those of CA33D's run.py. Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass
from itertools import combinations, product
from math import comb
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca34h" / "recorded.txt"
MALFORMED: Final = ("h", "h 0", "h 0 1 1 1 1 1 0 0", "h 0 1 1 1 1 1 5 0 0", "h 0 1 1 1 1 1 0 0 3", "h 0 1 1 1 1 1 0 0 0 7", "x 0 1 1 1 1 1 0 0 0")


# What this account uses of CA33D's, with its types. It is loaded by its path, so mypy can't see it there.

class Condition(Protocol):
    pass


class Block(Protocol):
    def tuples(self) -> frozenset[tuple[int, ...]]: ...


class Asked(Protocol):
    pass


class Family(Protocol):
    @property
    def blocks(self) -> tuple[Block, ...]: ...
    def everything(self) -> int: ...
    def named(self) -> tuple[Block, ...]: ...
    def text(self, asked: Asked, classes: tuple[int, ...]) -> str: ...


class Load(Protocol):
    @property
    def name(self) -> str: ...
    @property
    def family(self) -> Family: ...
    @property
    def classes(self) -> tuple[int, ...]: ...
    @property
    def union(self) -> int: ...


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Sample(Protocol):
    elapsed: float
    allocated: float
    live: float


_spec = importlib.util.spec_from_file_location("ca33d_run", HERE / "ca33d" / "run.py")
assert _spec and _spec.loader
_earlier = importlib.util.module_from_spec(_spec)
sys.modules["ca33d_run"] = _earlier
_spec.loader.exec_module(_earlier)

fixed: Callable[[int, int], Condition] = _earlier.Fixed
block: Callable[[int, tuple[int, ...], tuple[Condition, ...]], Block] = _earlier.Block
family_of: Callable[[int, tuple[Block, ...]], Family] = _earlier.Family
asked: Callable[[str, int, tuple[int, ...]], Asked] = _earlier.Asked
load: Callable[[str, Family, tuple[int, ...], int], Load] = _earlier.Load
small: Callable[[random.Random], Iterator[Family]] = _earlier.small
by_position: Callable[[Family], frozenset[tuple[int, int]]] = _earlier.by_position
earlier_loads: Callable[[], Iterator[Load]] = _earlier.loads
timed: Callable[..., Sample] = _earlier.timed
spread: Callable[[list[float]], str] = _earlier.spread
LIMIT: Final[float] = _earlier.LIMIT
HEAP: Final[str] = _earlier.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca34h: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# Verdicts, for both tests

@dataclass(frozen=True)
class Known:
    number: int

    def __str__(self) -> str:
        return str(self.number)


@dataclass(frozen=True)
class Refused:
    """The blocks that are named, by their names, and how many more such groups there are"""
    named: tuple[int, ...]
    more: int

    def __str__(self) -> str:
        many = self.more + 1
        return f"{many} pair{'s' * (many > 1)} in one class" if len(self.named) == 2 else f"{many} group{'s' * (many > 1)} of four neighbours"


@dataclass(frozen=True)
class Lacking:
    pairs: int
    triples: int

    def __str__(self) -> str:
        return f"lacks {self.pairs} pairs and {self.triples} triples"


type Verdict = Known | Refused | Lacking


def a_verdict(numbers: Iterator[int], group: int) -> Verdict:
    match next(numbers):
        case 0:
            return Known(next(numbers))
        case 1:
            return Refused(tuple(next(numbers) for _ in range(group)), next(numbers))
        case 2:
            return Lacking(next(numbers), next(numbers))
        case other:
            fail(f"no verdict: {other}")


def finished[T](numbers: Iterator[int], found: T) -> T:
    if list(numbers):
        fail(f"more than was asked for after {found}")
    return found


def group_of(engine: str) -> int:
    """How many blocks a refusal names"""
    return 4 if engine in "hHw" else 2


def completed(engine: str, line: str) -> tuple[Verdict, int, Verdict]:
    """For d and h: the first verdict, the answers given, and the second"""
    numbers = iter([int(n) for n in line.split()])
    return finished(numbers, (a_verdict(numbers, group_of(engine)), next(numbers), a_verdict(numbers, group_of(engine))))


def after_client(engine: str, line: str) -> tuple[int, int, int, Verdict | None]:
    numbers = iter([int(n) for n in line.split()])
    return finished(numbers, (next(numbers), next(numbers), next(numbers), None if engine == "g" else a_verdict(numbers, group_of(engine))))


# ---------------------------------------------------------------------------------------------------------------------
# Compared

def expected(family: Family) -> Verdict:
    """This step's verdict without a solve. Names count from the newest block. Two are apart by position, or if one shows nothing."""
    position, sizes = by_position(family), [len(b.tuples()) for b in family.named()]
    names = range(len(sizes))
    near = {(a, b) for a, b in combinations(names, 2) if (a, b) not in position and sizes[a] and sizes[b]}

    def cliques(size: int) -> list[tuple[int, ...]]:
        return [c for c in combinations(names, size) if all(p in near for p in combinations(c, 2))]
    if fours := cliques(4):
        return Refused(fours[0][::-1], len(fours) - 1)
    pairs, triples = cliques(2), cliques(3)
    return Lacking(len(pairs), len(triples)) if pairs else Known(sum(sizes))


def three_classes(size: int, near: frozenset[tuple[int, int]]) -> tuple[int, ...] | None:
    """Classes with which no two neighbours are in one class, for blocks 0 to size - 1, if there are any"""
    return next((c for c in product(range(3), repeat=size) if all(c[a] != c[b] for a, b in near)), None)


def like(size: int, near: frozenset[tuple[int, int]], free: int) -> Family:
    """Blocks for a graph. For two that aren't neighbours there is a bit, 0 in one and 1 in the other. So these are apart. All others share
    something, and so does each group of neighbours. Each block has one more condition of its own if `free` is a bit for it."""
    others = [p for p in combinations(range(size), 2) if p not in near]
    width = len(others) + free
    return family_of(width, tuple(block(width, tuple(range(width)), (*(fixed(k, int(i == pair[1])) for k, pair in enumerate(others) if i in pair),
                                                                    *((fixed(len(others) + i, 1),) if i < free else ()))) for i in range(size)))


def graphs(rng: random.Random, amount: int) -> Iterator[tuple[int, frozenset[tuple[int, int]]]]:
    """Of four to seven members, with at most eight pairs that aren't neighbours"""
    wheel = frozenset({*((i, (i + 1) % 5) if i < 4 else (0, 4) for i in range(5)), *((i, 5) for i in range(5))})
    yield 6, wheel
    for _ in range(amount):
        size = rng.randrange(4, 8)
        pairs = list(combinations(range(size), 2))
        apart = set(rng.sample(pairs, rng.randrange(min(8, len(pairs)) + 1)))
        yield size, frozenset(p for p in pairs if p not in apart)


def compared(program: Program) -> list[str]:
    rng = random.Random(341)
    asked_for = list[tuple[Family, tuple[int, ...], bool, str]]()
    for family in small(random.Random(33)):
        size = len(family.blocks)
        position, some = by_position(family), [bool(b.tuples()) for b in family.named()]
        near = frozenset((size - 1 - b, size - 1 - a) for a, b in combinations(range(size), 2) if (a, b) not in position and some[a] and some[b])
        fit = three_classes(size, near)
        asked_for.append((family, fit or tuple(rng.randrange(3) for _ in range(size)), fit is not None, "CA33D's families"))
    for size, near in graphs(rng, 2000):
        fit = three_classes(size, near)
        asked_for.append((like(size, near, rng.randrange(3)), fit or tuple(rng.randrange(3) for _ in range(size)), fit is not None, "from graphs"))
    every = program.path.parent / "all.tix"
    amounts = Counter[str]()

    def ask(engine: str, parts: Callable[[Family], tuple[int, ...]]) -> list[str]:
        return program.ask([f.text(asked(engine, 0, parts(f)), c) for f, c, _, _ in asked_for], every)
    lines = {e: ask(e, lambda f: ()) for e in "dhDH"}

    def part(k: int) -> Callable[[Family], tuple[int, ...]]:
        return lambda f: (f.everything() // k,)
    ends = {(e, k): ask(e, part(k)) for e in "vw" for k in (1, 2, 4)}
    for i, (family, classes, fits, title) in enumerate(asked_for):
        shown = Counter(row for b in family.blocks for row in b.tuples())
        images = [b.tuples() for b in family.named()]
        union = len(shown)
        first, given, last = completed("h", lines["h"][i])
        want = expected(family)
        lacks = want.pairs + want.triples if isinstance(want, Lacking) else 0
        if first != want or given != lacks or last != (want if isinstance(want, Refused) else Known(union)):
            fail(f"{family}: {first}, {given}, {last}, and not {want}, {union}")
        old_first, old_given, old_last = completed("d", lines["d"][i])
        if isinstance(old_last, Known) and old_last != last or a_verdict(iter([int(n) for n in lines["H"][i].split()]), 4) != first or a_verdict(iter([int(n) for n in lines["D"][i].split()]), 2) != old_first:
            fail(f"{family}, {classes}: {old_last}, and {last}")
        if fits and (isinstance(first, Refused) or isinstance(old_last, Refused) or old_given < given):
            fail(f"{family}, {classes}: {old_first}, and {first}")
        amounts[f"{title}: families"] += 1
        amounts[f"{title}: three classes fit, and both tests have the number"] += fits
        amounts[f"{title}: no three classes fit, and this test has the number"] += not fits and isinstance(last, Known)
        amounts[f"{title}: four neighbours, no number"] += isinstance(last, Refused)
        amounts[f"{title}: of these, no tuple is in four blocks"] += isinstance(last, Refused) and max(shown.values(), default=0) <= 3
        for k in (1, 2, 4):
            low, high, _, old = after_client("v", ends["v", k][i])
            low_, high_, _, new = after_client("w", ends["w", k][i])
            if (low, high) != (low_, high_) or not low <= union <= high or isinstance(new, Known) and new.number != union or isinstance(old, Known) and new != old:
                fail(f"{family}, {classes}, a part of 1/{k}: {old}, {new}, and the number is {union}")
            if isinstance(new, Refused) and not isinstance(first, Refused):
                fail(f"{family}: {first}, and after more solves {new}")
            if isinstance(new, Refused) and not all(images[a] and images[b] for a, b in combinations(new.named, 2)):
                fail(f"{family}: {new}")
            amounts[f"{title}: after CA32R's client with 1/{k} of all solves: a number, CA33D's test"] += isinstance(old, Known)
            amounts[f"{title}: after CA32R's client with 1/{k} of all solves: a number, this test"] += isinstance(new, Known)
            amounts[f"{title}: after CA32R's client with 1/{k} of all solves: a number, and its own limits don't meet"] += isinstance(new, Known) and low < high
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return ["compared: without a solve, with the answers that are lacking, and after some solves of CA32R's client. Classes that fit are looked for among all choices",
            *(f"{name}: {amount}" for name, amount in amounts.items()), f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Counted

def wheel(bits: int, free: int) -> Load:
    """A ring of 2 · bits - 1 blocks and a hub. The states of a counter that shifts the opposite of its last bit in go round in 2 · bits steps, one bit each.
    A block of the ring shows two states that follow each other, and one block shows three. That one has two free bits, so it shows a fourth
    word too, which is no state. The hub says that one more bit is 1."""
    states = [[int(k < i <= k + bits) for k in range(bits)] for i in range(2 * bits)]
    width = bits + 1 + free

    def of(*several: list[int]) -> Block:
        return block(width, tuple(range(width)), tuple(fixed(k, column[0]) for k, column in enumerate(zip(*several, strict=True)) if len(set(column)) == 1))
    ring = [of(states[i], states[i + 1]) for i in range(2 * bits - 2)] + [of(states[2 * bits - 2], states[2 * bits - 1], states[0])]
    hub = block(width, tuple(range(width)), (fixed(bits, 1),))
    return load(f"a wheel of {len(ring)} blocks and a hub", family_of(width, (*ring, hub)), (*((0, 1) * (bits - 1)), 2, 0), (2 ** bits + 2 * bits + 1) * 2 ** free)


def loads() -> Iterator[Load]:
    yield wheel(20, 4)
    yield wheel(3, 4)
    yield from earlier_loads()


WAYS: Final = {"d": "with classes", "h": "without", "D": "with classes, nothing solved", "H": "without, nothing solved", "g": "CA32R", "v": "CA32R, then with classes", "w": "CA32R, then without"}


def asked_of(item: Load) -> list[tuple[str, Asked]]:
    one = len(item.family.blocks) - 1
    every = item.family.everything()
    return [*((e, asked(e, one, ())) for e in "DHdh"), *((e, asked(e, one, (comb(one + 1, 2) if every > 9000 else every,))) for e in "gvw")]


def ending(item: Load, engine: str, line: str) -> tuple[str, Verdict | None, int]:
    """The limits, the verdict and the solves"""
    if engine in "gvw":
        low, high, paid, verdict = after_client(engine, line)
        limits = f"{low}-{high}"
        if not low <= item.union <= high:
            fail(f"{item.name}, {WAYS[engine]}: {line}; the number is {item.union}")
    elif engine in "dh":
        _, paid, verdict = completed(engine, line)
        limits = "-"
    else:
        numbers = iter([int(n) for n in line.split()])
        limits, paid, verdict = "-", 0, finished(numbers, a_verdict(numbers, group_of(engine)))
    if isinstance(verdict, Known) and verdict.number != item.union:
        fail(f"{item.name}, {WAYS[engine]}: {line}; the number is {item.union}")
    return limits, verdict, paid


def counted(program: Program) -> list[str]:
    lines = ["what one request does. All pairs are tested by position first; for the client one solve for each pair is allowed, or all if there are few blocks",
             "cells: looked up in the ledger; fours: C(n, 4), for a test of any four blocks",
             "request | the number | fours | way | limits | verdict | paid | cells"]
    for item in loads():
        for engine, ask in asked_of(item):
            answer, ticks = program.work(item.family.text(ask, item.classes))
            limits, verdict, paid = ending(item, engine, answer)
            lines.append(" | ".join(map(str, [item.name, item.union, comb(len(item.family.blocks), 4), WAYS[engine], limits, verdict or "-", paid, program.functions(ticks, "CA30R.Ledger")["look"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for item in loads():
        for engine, ask in asked_of(item):
            request = item.family.text(ask, item.classes)
            answer = subprocess.run([str(program)], input=request, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            ending(item, engine, answer)
            plan.append((item.name, WAYS[engine], [request], [answer]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, way): [] for name, way, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 5 % len(plan)
            for name, way, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, way].append(sample)
                    table.writerow([turn, name, way, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, way, requests, want in plan:
        runs: Sequence[Sample] = taken[name, way]
        try:
            live = f"{timed(program, requests, want, '-G1', '-A64k', '-F0.1').live:.2f}"
        except subprocess.TimeoutExpired:
            live = f"stopped at {LIMIT:.0f} s"
        print(f"{name} | {way} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca34h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca34h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = _earlier.Program(root / "out" / "Main", root / "ca34h" / ".hpc")
    return made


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
