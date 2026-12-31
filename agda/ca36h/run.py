#!/usr/bin/env python3
"""Step CA36H: CA35D's test, carried along instead of made again. An account from the rows of the blocks replays each question in a ledger of its own and
says what the fresh test, a glance and a sweep must print. What the program does is counted and timed (doc/reports/REPORT-CA36H.md). Run by hand; the study's
check covers agda/clients/CA36H and agda/test/refused/CA36H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36h/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36h/run.py record'         the same, but write agda/ca36h/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36h/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. The families are those of CA35D's and CA35S's run.py, and the
account's ledger is that of CA35K's. Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from itertools import combinations, pairwise
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca36h" / "recorded.txt"
# One block with one name and no condition is `1 0 0`, after `1 1` for one position and one block.
MALFORMED: Final = ("g", "g 0", "g 0 1", "g 0 1 1 1 1 0 0", "g 0 1 1 1 1 0 0 1", "g 0 1 1 1 1 0 0 1 5 5", "x 0 1 1 1 1 0 0 1 5", "q", "q 1 1 1 0 0", "q 1 1 1 0 0 1", "q 1 1 1 0 0 1 1 4 0 0", "q 1 1 1 0 0 1 1 2 0 1")

type Members = tuple[int, ...]


# What this account uses of the earlier ones, with its types. They are loaded by their paths, so mypy can't see them there.

class Block(Protocol):
    def numbers(self) -> list[int]: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...


class Load(Protocol):
    @property
    def name(self) -> str: ...
    @property
    def family(self) -> Family: ...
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


class Truth(Protocol):
    @property
    def union(self) -> int: ...
    def shared(self, members: Members) -> int: ...


class Ledger(Protocol):
    def limits(self, a: int, b: int) -> tuple[int, int]: ...
    def open(self, members: Members) -> bool: ...
    def solve(self, members: Members) -> None: ...


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


_triples, _queue, _budget = loaded("ca35d"), loaded("ca35k"), loaded("ca35s")

small: Final[Callable[[random.Random], Iterator[Family]]] = _triples.small
images: Final[Callable[[], dict[int, Block]]] = _triples.images
families_of_five: Final[Callable[[Sequence[int]], Iterator[tuple[tuple[int, ...], int]]]] = _triples.families_of_five
family_of: Final[Callable[[int, tuple[Block, ...]], Family]] = _triples.family_of
everything: Final[Callable[[Family], int]] = _triples.everything
side_by_side: Final[Callable[[Program, list[str]], list[str]]] = _triples.side_by_side
regions: Final[Callable[[int, int], Load]] = _budget.side_by_side_regions
triangles: Final[Callable[[int, bool], Load]] = _triples.triangles
no_three: Final[Callable[[int], Load]] = _triples.no_three
earlier_loads: Final[Callable[[], Iterator[Load]]] = _triples.loads
truth: Final[Callable[[Family], Truth]] = _queue.truth
new_ledger: Final[Callable[[Truth], Ledger]] = _queue.Ledger
program_at: Final[Callable[[Path, Path], Program]] = _triples._client.Program
timed: Final[Callable[..., Sample]] = _triples.timed
spread: Final[Callable[[list[float]], str]] = _triples.spread
LIMIT: Final[float] = _triples.LIMIT
HEAP: Final[str] = _triples.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36h: {message}")


def blocks_of(family: Family) -> list[int]:
    return [family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers())]


# ---------------------------------------------------------------------------------------------------------------------
# Compared: any questions in any order

@dataclass(frozen=True)
class Known:
    number: int


@dataclass(frozen=True)
class Never:
    """Four blocks of which each three share something"""


@dataclass(frozen=True)
class Lacking:
    pairs: int
    triples: int


@dataclass(frozen=True)
class Pairs:
    owing: int


@dataclass(frozen=True)
class Triples:
    owing: int
    unsure: int


type Fresh = Known | Never | Lacking
type Carried = Known | Never | Pairs | Triples


@dataclass(frozen=True)
class Look:
    fresh: Fresh
    glance: Carried
    sweep: Carried


def looks(line: str, many: int) -> list[Look]:
    numbers = iter([int(n) for n in line.split()])

    def fresh() -> Fresh:
        match next(numbers):
            case 0:
                return Known(next(numbers))
            case 1:
                return Never()
            case 2:
                return Lacking(next(numbers), next(numbers))
            case other:
                fail(f"no verdict: {other}")

    def carried() -> Carried:
        match next(numbers):
            case 0:
                return Known(next(numbers))
            case 1:
                return Never()
            case 2:
                return Pairs(next(numbers))
            case 3:
                return Triples(next(numbers), next(numbers))
            case other:
                fail(f"nothing that is carried: {other}")
    found = [Look(fresh(), carried(), carried()) for _ in range(many)]
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return found


@dataclass(frozen=True)
class State:
    """What an account's ledger knows: the pairs and triples without an answer, four of which each three are known to share something, and the groups of
    four that are still unsure"""
    pairs: int
    triples: int
    close: bool
    unsure: int
    empty: int      # pairs that are known to share nothing

    def fresh(self, of: Truth) -> Fresh:
        return Never() if self.close else Lacking(self.pairs, self.triples) if self.pairs + self.triples else Known(of.union)

    def swept(self, of: Truth) -> Carried:
        return Pairs(self.pairs) if self.pairs else Never() if self.close else Triples(self.triples, self.unsure) if self.triples else Known(of.union)


def state(of: Truth, size: int, ledger: Ledger) -> State:
    names = range(size)
    apart = {p for p in combinations(names, 2) if ledger.limits(*p)[1] == 0}
    still = {t for t in combinations(names, 3) if ledger.open(t)}
    some = {t for t in combinations(names, 3) if t not in still and of.shared(t)}
    fours = [set(combinations(f, 3)) for f in combinations(names, 4) if not any(p in apart for p in combinations(f, 2))]
    return State(sum(ledger.open(p) for p in combinations(names, 2)), len(still), any(f <= some for f in fours), sum(f <= some | still and not f <= some for f in fours), len(apart))


def in_groups(family: Family, rng: random.Random) -> list[list[Members]]:
    """All pairs and triples, in groups of 0 to 4: in any order, or the pairs first, or last. Each with its members in any order, and some twice"""
    names = range(len(family.blocks))
    pairs, triples = list[Members](combinations(names, 2)), list[Members](combinations(names, 3))
    rng.shuffle(pairs)
    rng.shuffle(triples)
    asked = [pairs + triples, triples + pairs, rng.sample(pairs + triples, len(pairs) + len(triples))][rng.randrange(3)]
    asked = [tuple(rng.sample(m, len(m))) for m in asked]
    if asked:
        asked.insert(rng.randrange(len(asked)), rng.choice(asked))
    groups, at = [list[Members]()], 0
    while at < len(asked):
        many = rng.randrange(5)
        groups.append(asked[at:at + many])
        at += many
    return groups


def questions(family: Family, groups: list[list[Members]]) -> str:
    return " ".join(["q", *map(str, [*blocks_of(family), len(groups), *(n for g in groups for n in (len(g), *(m for q in g for m in (len(q), *q))))])])


def number(seen: Fresh | Carried) -> int | None:
    return seen.number if isinstance(seen, Known) else None


COLUMNS: Final = ("families", "looks", "with a number", "never one", "with an empty pair that takes two triples or more", "the glance has more left than the sweep", "the fresh test names four, the others still wait for pairs")


def compared(program: Program) -> list[str]:
    shown, rng = images(), random.Random(3600)
    of_three = list(shown)
    five = [family_of(3, tuple(shown[of_three[i]] for i in chosen)) for chosen, _ in list(families_of_five(of_three))[::8]]
    lines = [f"compared: every eighth of the families of five blocks that stand for all on three bits, and others with up to 6 blocks. All pairs and triples are asked, in groups of 0 to 4 and in any order.",
             "After each group the fresh test, a glance and a sweep are compared with an account from the rows: the number, or how many pairs, triples and groups of four are open",
             " | ".join(["", *COLUMNS])]
    for title, families in (("five blocks on three bits", five), ("others", list(small(random.Random(33))))):
        groups = [in_groups(f, rng) for f in families]
        table = Counter[str]()
        for family, given, line in zip(families, groups, side_by_side(program, [questions(f, g) for f, g in zip(families, groups, strict=True)]), strict=True):
            of = truth(family)
            ledger, before = new_ledger(of), None
            table["families"] += 1
            for group, look in zip(given, looks(line, len(given)), strict=True):
                for members in group:
                    ledger.solve(members)
                now = state(of, len(family.blocks), ledger)
                if look.fresh != now.fresh(of) or look.sweep != now.swept(of) or number(look.glance) != number(look.fresh):
                    fail(f"{family}, {given}: {look}, and not {now}")
                match look.glance, look.sweep:
                    case (Pairs(a), Pairs(b)) if a >= b:
                        more = a > b
                    case (Triples(a, c), Triples(b, d)) if a >= b and c >= d:
                        more = a > b or c > d
                    case (Triples(), Never()):
                        more = True
                    case (Known(), Known()) | (Never(), Never()):
                        more = False
                    case _:
                        fail(f"{family}, {given}: {look}")
                takes = before is not None and now.empty > before.empty and before.triples - now.triples - sum(len(m) == 3 for m in group) >= 2
                for name, amount in zip(COLUMNS[1:], (1, isinstance(look.fresh, Known), isinstance(look.fresh, Never), takes, more, isinstance(look.fresh, Never) and isinstance(look.sweep, Pairs)), strict=True):
                    table[name] += amount
                before = now
        lines.append(" | ".join([title, *(str(table[c]) for c in COLUMNS)]))
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Counted

WAYS: Final = {"n": "no look", "f": "fresh", "g": "glance", "s": "sweep"}


@dataclass(frozen=True)
class Run:
    """A family, with CA35S's client or with the test alone, and the credit in parts, with a look after each"""
    name: str
    load: Load
    alone: bool
    parts: tuple[int, ...]

    def request(self, way: str) -> str:
        family = self.load.family
        return " ".join([way.upper() if self.alone else way, *map(str, [len(family.blocks) - 1, everything(family), *blocks_of(family), len(self.parts), *self.parts])])


def runs() -> Iterator[Run]:
    earlier = {item.name: item for item in earlier_loads()}
    twelve = regions(0, 12)
    yield Run("12 regions: the client, then a look after each probe", twelve, False, (180, *(1,) * 12))
    yield Run("12 regions: the test alone, a look after each solve", twelve, True, (1,) * 192)
    yield Run("the same, unchanged: 184 solves, then 100 looks", twelve, True, (184, *(0,) * 100))
    yield Run("the same and one that is too close, each solve", regions(1, 12), True, (1,) * 133)
    yield Run("13 triangles and a block that crosses them, each solve", triangles(13, True), True, (1,) * 130)
    yield Run("40 blocks with two images, each solve", earlier["40 blocks with two images"], True, (1,) * 380)
    yield Run("12 blocks, each two share something and no three, each solve", no_three(12), True, (1,) * 286)
    planes = next(iter(earlier.values()))
    yield Run(f"{planes.name}, each 100 solves", planes, True, (100,) * 30)


def limits(run: Run, way: str, line: str) -> tuple[list[tuple[int, int]], int]:
    """The limits after each part, and how many solves were paid"""
    numbers = [int(n) for n in line.split()]
    if len(numbers) != 2 * len(run.parts) + 2:
        fail(f"{run.name}, {WAYS[way]}: {line}")
    seen = list(zip(numbers[0:-2:2], numbers[1:-2:2], strict=True))
    if any(not low <= run.load.union <= high for low, high in seen) or any(b[0] < a[0] or b[1] > a[1] for a, b in pairwise(seen)):
        fail(f"{run.name}, {WAYS[way]}: {line}; the number is {run.load.union}")
    return seen, sum(run.parts) - numbers[-1]


def counted(program: Program) -> list[str]:
    lines = ["what one request does. cells: looked up in the ledger by all, and by the looks only, that is less those without a look. All three ways give the same limits after each part",
             "request | looks | solves | with a number after look | way | cells | by the looks"]
    for run in runs():
        without, wanted = 0, None
        for way in WAYS:
            line, ticks = program.work(run.request(way))
            seen, paid = limits(run, way, line)
            cells = program.functions(ticks, "CA30R.Ledger")["look"]
            if way == "n":
                without = cells
            elif wanted not in (None, (seen, paid)):
                fail(f"{run.name}: the {WAYS[way]} gives {seen}, and the fresh test {wanted}")
            else:
                wanted = seen, paid
            first = next((str(i + 1) for i, (low, high) in enumerate(seen) if low == high), "-")
            lines.append(" | ".join(map(str, [run.name, len(run.parts) if way != "n" else 0, paid, first, WAYS[way], cells, cells - without])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for run in runs():
        for way, called in WAYS.items():
            text = run.request(way)
            line = subprocess.run([str(program)], input=text, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            limits(run, way, line)
            plan.append((run.name, called, [text], [line]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, way): [] for name, way, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 7 % len(plan)
            for name, how, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, how].append(sample)
                    table.writerow([turn, name, how, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, how, requests, want in plan:
        samples = taken[name, how]
        try:
            live = f"{timed(program, requests, want, '-G1', '-A64k', '-F0.1').live:.2f}"
        except subprocess.TimeoutExpired:
            live = f"stopped at {LIMIT:.0f} s"
        print(f"{name} | {how} | {spread([s.elapsed for s in samples])} | {statistics.median(s.allocated for s in samples):.2f} | {live}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca36h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca36h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return program_at(root / "out" / "Main", root / "ca36h" / ".hpc")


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
