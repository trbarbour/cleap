#!/usr/bin/env python3
"""Step CA35F: the fourth intersection from a solved triple, compared with an account from the rows of the blocks, which solves nothing. What the
program does is counted and timed (doc/reports/REPORT-CA35F.md). Run by hand; the study's check covers agda/clients/CA35F and agda/test/refused/CA35F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35f/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35f/run.py record'         the same, but write agda/ca35f/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35f/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. Families, blocks, limits and the reading of counts and
times are those of CA33E's run.py. Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca35f" / "recorded.txt"
# One block with one name and no condition is `1 0 0` for one position.
MALFORMED: Final = ("a", "a 1 4", "a 1 3 1 0 0 1 0 0 1 0 0", "a 1 4 1 0 0 1 0 0 1 0 0 1 0", "a 1 4 1 0 0 1 0 0 1 0 0 1 1 0", "a 1 4 1 0 0 1 0 0 1 0 0 1 0 0 0",
                    "S 1 2 1 0 0 1 0 0", "x 1 4 1 0 0 1 0 0 1 0 0 1 0 0")

type Row = tuple[int, ...]


# What this account uses of the earlier one, with its types. It is loaded by its path, so mypy can't see them there.

class Condition(Protocol):
    def numbers(self) -> list[int]: ...
    def holds(self, row: Row) -> bool: ...


class Block(Protocol):
    def tuples(self) -> frozenset[Row]: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...
    def text(self, *asked: int | str) -> str: ...


class Program(Protocol):
    path: Path
    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Sample(Protocol):
    elapsed: float
    allocated: float
    live: float


class Numbers(Protocol):
    def limits(self) -> tuple[int, int]: ...


def loaded(step: str) -> ModuleType:
    """An earlier step's run.py"""
    name = f"{step}_run"
    spec = importlib.util.spec_from_file_location(name, HERE / step / "run.py")
    if spec is None or spec.loader is None:
        sys.exit(f"{step}/run.py can't be loaded")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


_interval = loaded("ca33e")
fixed: Final[Callable[[int, int], Condition]] = _interval.Fixed
related: Final[Callable[[bool, int, int], Condition]] = _interval.Related
new_block: Final[Callable[[int, tuple[int, ...], tuple[Condition, ...]], Block]] = _interval.Block
new_family: Final[Callable[[int, tuple[Block, ...]], Family]] = _interval.Family
small: Final[Callable[[random.Random], Iterator[Family]]] = _interval.small
numbers_of: Final[Callable[[list[frozenset[Row]]], tuple[Numbers, int]]] = _interval.numbers_of
sums: Final[Callable[[bool, int], Family]] = _interval.sums
planes: Final[Callable[[int], Family]] = _interval.planes
new_program: Final[Callable[[Path, Path], Program]] = _interval.Program
timed: Final[Callable[..., Sample]] = _interval.timed
spread: Final[Callable[[list[float]], str]] = _interval.spread
LIMIT: Final[float] = _interval.LIMIT
HEAP: Final[str] = _interval.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(message)


# ---------------------------------------------------------------------------------------------------------------------
# The ways

FOUR: Final = {"e": "CA33E's way out", "a": "interval, fresh join", "r": "interval, first triple", "l": "interval, triple with the fewest", "h": "interval, triple with the most", "w": "interval, the least work left"}
MORE: Final = {"F": "each a fresh join", "S": "the three solved once"}


@dataclass(frozen=True)
class Told:
    """The union of four blocks, and whether the question for all four was asked"""
    union: int
    asked: bool


def told(way: str, line: str) -> Told:
    ns = [int(n) for n in line.split()]
    if way == "e":
        low, high, _, spare = ns
        if low != high:
            fail(f"CA33E's way out doesn't end: {line}")
        return Told(low, spare == 0)
    union, asked = ns
    return Told(union, bool(asked))


def compared(program: Program) -> list[str]:
    counts = program.path.parent / "all.tix"
    families = list(small(random.Random(35)))
    found = Counter[str]()
    wanted: list[Told] = []
    for f in families:
        images = [b.tuples() for b in f.blocks]
        numbers, _ = numbers_of(images)
        low, high = numbers.limits()
        wanted.append(Told(len(frozenset[Row]().union(*images)), low != high))
        shared = frozenset.intersection(*images)
        triples = [frozenset.intersection(*(images[:k] + images[k + 1:])) for k in range(4)]
        found.update({"asked": low != high, "an empty triple": not all(triples), "all four share something": bool(shared),
                      "asked, and the triples have different sizes": low != high and len({len(t) for t in triples}) > 1})
        if not low <= len(shared) <= high:
            fail(f"{numbers}: the account's own interval is wrong")
    for way, title in FOUR.items():
        lines = program.ask([f.text(way) for f in families], counts)
        for f, want, line in zip(families, wanted, lines, strict=True):
            if told(way, line) != want:
                fail(f"{title}: {f}: {line}, not {want}")
    # One triple and one to five other blocks: the blocks of two families with as many positions
    by_width: dict[int, list[Family]] = {}
    for f in families:
        by_width.setdefault(f.positions, []).append(f)
    longer = [new_family(f.positions, (f.blocks + g.blocks)[:4 + k % 5]) for fs in by_width.values() for k, (f, g) in enumerate(zip(fs, fs[1:]))]
    questions = 0
    for way, title in MORE.items():
        for f, line in zip(longer, program.ask([f.text(way) for f in longer], counts), strict=True):
            first = frozenset.intersection(*(b.tuples() for b in f.blocks[:3]))
            want_all = [len(first & b.tuples()) for b in f.blocks[3:]]
            questions += len(want_all)
            if [int(n) for n in line.split()] != want_all:
                fail(f"{title}: {f}: {line}, not {want_all}")
    if refused := [line for line in program.ask(list(MALFORMED), counts) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(families)} families of four blocks. Each of {len(FOUR)} ways gives the number of the union from the rows, and asks for all four just when the limits from the rows are different",
            "families: " + ", ".join(f"{k} {n}" for k, n in found.items()),
            f"compared: {len(longer)} triples with one to five other blocks, {questions // 2} numbers, both ways",
            f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Load:
    """The numbers are worked out by hand, not from rows."""
    name: str
    family: Family
    ways: dict[str, str]
    want: tuple[int, ...]       # the union, or what each further block shares with the first three

    def request(self, way: str) -> str:
        return self.family.text(way)

    def checked(self, way: str, line: str) -> str:
        got = (told(way, line).union,) if way in FOUR else tuple(int(n) for n in line.split())
        if got != self.want:
            fail(f"{self.name}, {self.ways[way]}: {line}, not {self.want}")
        return line

    def asked(self, way: str, line: str) -> str:
        return ("yes" if told(way, line).asked else "no") if way in FOUR else str(len(self.want))


def all_shown(width: int, *says: tuple[Condition, ...]) -> Family:
    return new_family(width, tuple(new_block(width, tuple(range(width)), s) for s in says))


def deep(length: int) -> Family:
    """The odd sums, but each of the three positions of a block is the end of a chain of hidden names, each equal to the next. The oldest names are related."""
    last = 3 * (length - 1)
    chains = tuple(related(False, n, n + 3) for n in range(last))
    ends = (fixed(last + 2, 1), related(True, last + 2, last + 1), related(True, last + 1, last), fixed(last, 0))
    return new_family(3, tuple(new_block(3 * length, (0, 1, 2), (*chains, says)) for says in ends))


def last_long(length: int) -> Family:
    """The odd sums, and only the last block has the chains"""
    return new_family(3, (*sums(True, 0).blocks[:3], deep(length).blocks[3]))


def one_tight(free: int) -> Family:
    """The odd sums with more bits, and the last block also says that all of these are 1. So the three triples with it have 1 tuple, and the first triple has them all."""
    names = range(3, 3 + free)
    return all_shown(3 + free, (fixed(2, 1),), (related(True, 2, 1),), (related(True, 1, 0),), (fixed(0, 0), *(fixed(n, 1) for n in names)))


def none_shared(free: int) -> Family:
    """The first three contradict each other, and the last says nothing."""
    return all_shown(3 + free, (related(False, 2, 1),), (related(False, 1, 0),), (related(True, 2, 0),), ())


def followers(many: int, free: int) -> Family:
    """The planes' first three blocks, and further blocks that each say that two of the other bits are equal"""
    first = ((related(False, 1, 0),), (related(False, 2, 1),), (fixed(1, 1),))
    return all_shown(3 + free, *first, *((related(False, 3 + k, 4 + k),) for k in range(many)))


def loads() -> Iterator[Load]:
    yield Load("planes, 60 more bits", planes(60), FOUR, (8 * 2 ** 60,))
    yield Load("odd sums, no more bits", sums(True, 0), FOUR, (8,))
    yield Load("odd sums, 60 more bits", sums(True, 60), FOUR, (8 * 2 ** 60,))
    yield Load("odd sums, chains of 40 hidden names", deep(40), FOUR, (8,))
    yield Load("odd sums, chains in the last block only", last_long(40), FOUR, (8,))
    # The first three show 7 of 8 rows, each with all further bits. The eighth is in the last block, with one row of these.
    yield Load("odd sums, the last block fixes 60 bits", one_tight(60), FOUR, (7 * 2 ** 60 + 1,))
    yield Load("an empty triple, 60 more bits", none_shared(60), FOUR, (8 * 2 ** 60,))
    for many in (1, 4, 16):
        yield Load(f"one triple and {many} more, 60 more bits", followers(many, 60), MORE, (2 ** 59,) * many)


def counted(program: Program) -> list[str]:
    lines = ["what one request does. asked: the question for all four, or how many blocks are joined with the triple. solves: blocks whose conditions are solved,",
             "restrictions among them; meet: steps along names in CA13H's store; older: steps that put a name's form into positions; kept: free bits that a solved block shows",
             "request | way | asked | solves | restrictions | meet | older | kept"]
    for item in loads():
        for way, title in item.ways.items():
            line, ticks = program.work(item.request(way))
            item.checked(way, line)
            solved = program.functions(ticks, "CA35F.Solved")
            lines.append(" | ".join(map(str, [item.name, title, item.asked(way, line), program.functions(ticks, "CA27F.Union")["tuples"] + solved["solve'45'block"], solved["restricted"],
                                              program.functions(ticks, "CA13H.Store")["meet"], program.functions(ticks, "CA24K.Classes")["older"], solved["one'45'more"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for item in loads():
        for way, title in item.ways.items():
            line = subprocess.run([str(program)], input=item.request(way), capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            plan.append((item.name, title, [item.request(way)] * REPEATED, [item.checked(way, line)] * REPEATED))
    taken: dict[tuple[str, str], list[Sample]] = {(name, title): [] for name, title, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "requests", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 5 % len(plan)
            for name, title, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, title].append(sample)
                    table.writerow([turn, name, title, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print(f"the whole process, reading and printing included, for the same request {REPEATED} times; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | way | requests | elapsed ms: median (range) | allocated MB | live MB")
    for name, title, requests, want in plan:
        runs = taken[name, title]
        live = timed(program, requests, want, "-G1", "-A64k", "-F0.1").live
        print(f"{name} | {title} | {len(requests)} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live:.2f}")


REPEATED: Final = 20


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca35f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca35f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return new_program(root / "out" / "Main", root / "ca35f" / ".hpc")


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
