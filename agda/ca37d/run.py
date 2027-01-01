#!/usr/bin/env python3
"""Step CA37D: probes for each region of blocks that share nothing with the others, in two orders. An account from the rows of the blocks works the regions out again after each
payment, and looks at whose turn it is and at what was paid for whom. What each probe tells is recorded, and what the program does is counted and timed
(doc/reports/REPORT-CA37D.md). Run by hand; the study's check covers agda/clients/CA37D and agda/test/refused/CA37D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37d/run.py check'          answers, what each probe tells, and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37d/run.py record'         the same, but write agda/ca37d/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37d/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. The families, the account from rows and the tools are those of the run.py of CA36D and of
the steps that it loads. Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca37d" / "recorded.txt"
# One block with one name and no condition is `1 0 0`, after `1 1` for one position and one block.
MALFORMED: Final = ("f", "f 0", "f 0 1", "s 0 1 1 1 1 0 0", "a 0 1 1 1 1 0 0 1", "b 0 1 1 1 1 0 0 1 5 5", "x 0 1 1 1 1 0 0 1 5", "f 0 1 1 1 1 1 0 1 5")

type Row = tuple[int, ...]
type Members = tuple[int, ...]


# What this account uses of the earlier ones, with its types. They are loaded by their paths, so mypy can't see them there.

class Condition(Protocol):
    def holds(self, row: Row) -> bool: ...


class Block(Protocol):
    def numbers(self) -> list[int]: ...
    def tuples(self) -> frozenset[Row]: ...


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
    def images(self) -> tuple[frozenset[Row], ...]: ...


class Ledger(Protocol):
    def open(self, members: Members) -> bool: ...
    def solve(self, members: Members) -> None: ...


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


_regions = loaded("ca36d")
_client = sys.modules["ca35s_run"]

small: Final[Callable[[random.Random], Iterator[Family]]] = _regions.small
images: Final[Callable[[], dict[int, Block]]] = _regions.images
families_of_five: Final[Callable[[Sequence[int]], Iterator[tuple[tuple[int, ...], int]]]] = _regions.families_of_five
two_sides: Final[Callable[[int, random.Random], Iterator[Family]]] = _regions.two_sides
family_of: Final[Callable[[int, tuple[Block, ...]], Family]] = _regions.family_of
block: Final[Callable[[int, tuple[int, ...], tuple[Condition, ...]], Block]] = _regions.block
fixed: Final[Callable[[int, int], Condition]] = _regions.fixed
related: Final[Callable[[bool, int, int], Condition]] = _regions.related
load: Final[Callable[[str, Family, tuple[int, ...], int], Load]] = _regions.load
everything: Final[Callable[[Family], int]] = _regions.everything
side_by_side: Final[Callable[[Program, list[str]], list[str]]] = _regions.side_by_side
earlier_loads: Final[Callable[[], Iterator[Load]]] = _regions.earlier_loads
in_parts: Final[Callable[[int, random.Random], tuple[int, ...]]] = _regions.in_parts
request: Final[Callable[..., str]] = _regions.request
truth: Final[Callable[[Family], Truth]] = _regions.truth
new_ledger: Final[Callable[[Truth], Ledger]] = _regions.new_ledger
regions_of: Final[Callable[[Truth, Iterable[Members]], set[frozenset[int]]]] = _regions.regions_of
new_program: Final[Callable[[Path, Path], Program]] = _regions.new_program
timed: Final[Callable[..., Sample]] = _regions.timed
spread: Final[Callable[[list[float]], str]] = _regions.spread
ONE_PROBE: Final[tuple[tuple[Condition, ...], ...]] = _client.ONE_PROBE
OPEN_FOUR: Final[tuple[tuple[Condition, ...], ...]] = _client.OPEN_FOUR
LIMIT: Final[float] = _regions.LIMIT
HEAP: Final[str] = _regions.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37d: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What is printed

@dataclass(frozen=True)
class Seen:
    """After a part of the credit: the client's own limits, those by region, the probes, and what is left"""
    own: tuple[int, int]
    low: int
    high: int
    probes: int
    left: int

    @property
    def width(self) -> int:
        return self.high - self.low


@dataclass(frozen=True)
class Region:
    low: int
    high: int
    paid: int       # probes that were booked to its members
    members: Members


@dataclass(frozen=True)
class Answer:
    seen: tuple[Seen, ...]
    regions: tuple[Region, ...]     # of the last ledger, if they were asked for
    paid: tuple[Members, ...]       # the earliest first, if they were asked for

    @property
    def end(self) -> Seen:
        return self.seen[-1]


def answer(line: str, parts: int, in_full: bool) -> Answer:
    """in_full: with the regions in the end and what was paid, as for a big letter"""
    numbers = iter([int(n) for n in line.split()])

    def some(many: int) -> tuple[int, ...]:
        return tuple(next(numbers) for _ in range(many))
    seen = list[Seen]()
    for _ in range(parts):
        low, high, *rest = some(6)
        seen.append(Seen((low, high), *rest))
    regions = tuple(Region(next(numbers), next(numbers), next(numbers), some(next(numbers))) for _ in range(next(numbers))) if in_full else ()
    paid = tuple(some(2 + next(numbers)) for _ in range(next(numbers))) if in_full else ()
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return Answer(tuple(seen), regions, paid)


# ---------------------------------------------------------------------------------------------------------------------
# Compared

WHOLE: Final = "W"
AFTER: Final = ("F", "S")       # probes when the client is done, in rotation and the smallest region first
ALONE: Final = ("A", "B")       # the same, but the client asks nothing, so each question is a probe
SAYS: Final = {"W": "CA36D: CA35S's probes for the whole", "F": "in rotation", "S": "the smallest region first", "A": "the regions alone, in rotation", "B": "the regions alone, the smallest first"}
COLUMNS: Final = ("families", "two regions or more", "known", "how far apart together", "solves", "probes", "a split between two probes", "both parts had paid")


def looked_at(family: Family, got: Answer, engine: str) -> tuple[bool, bool]:
    """Nothing is paid that the ledger tells already, and nothing twice. The regions are those of the account. Each number is between its limits, and what the regions have paid adds up to
    the probes. If the regions ask alone, each payment is replayed: it names blocks of one region only, and none is passed over that has a lower rank and asks later.
    The answer says if some region was split between two probes, and if two of its parts had paid then."""
    of = truth(family)
    union, ledger = len(frozenset[Row]().union(*of.images)), new_ledger(of)

    def wrong(what: str) -> NoReturn:
        fail(f"{[b.numbers() for b in family.blocks]}, {engine}: {what}; {got}")
    for members in got.paid:
        if not ledger.open(members):
            wrong(f"{members} tells nothing")
        ledger.solve(members)
    if len({frozenset(m) for m in got.paid}) != len(got.paid):
        wrong("something is paid twice")
    if any(not s.own[0] <= s.low <= union <= s.high <= s.own[1] for s in got.seen):
        wrong(f"the number is {union}")
    if sum(len(r.members) for r in got.regions) != len(of.images) or {frozenset(r.members) for r in got.regions} != regions_of(of, got.paid):
        wrong(f"the regions are {regions_of(of, got.paid)}")
    for r in got.regions:
        if not r.low <= len(frozenset[Row]().union(*(of.images[m] for m in r.members))) <= r.high:
            wrong(f"the limits of {r} are wrong")
    if engine != WHOLE and sum(r.paid for r in got.regions) != got.end.probes:
        wrong(f"the regions have paid for {sum(r.paid for r in got.regions)} probes")
    return replayed(of, got, engine, wrong) if engine in ALONE else (False, False)


def replayed(of: Truth, got: Answer, engine: str, wrong: Callable[[str], NoReturn]) -> tuple[bool, bool]:
    booked, passed, now = Counter[int](), set[frozenset[int]](), regions_of(of, ())
    split = both_paid = False
    if len(got.paid) != got.end.probes:
        wrong("not each question is a probe")

    def rank(region: frozenset[int]) -> int:
        return sum(booked[m] for m in region) if engine == "A" else len(region)
    for i, members in enumerate(got.paid):
        asks = next((r for r in now if r >= set(members)), None)
        if asks is None:
            wrong(f"{members} are in several regions of {now}")
        if asks in passed:
            wrong(f"{set(asks)} was passed over before, though its rank was lower")
        passed |= {r for r in now if rank(r) < rank(asks)}
        booked[members[0]] += 1
        # Only a pair can split a region.
        then = regions_of(of, got.paid[:i + 1]) if len(members) == 2 else now
        parts = [sum(booked[m] for m in r) for r in then if r < asks]
        split |= i + 1 < len(got.paid) and len(parts) > 1
        both_paid |= i + 1 < len(got.paid) and sum(p > 0 for p in parts) > 1
        now = then
    for r in got.regions:
        if r.paid != sum(booked[m] for m in r.members):
            wrong(f"{r} has paid {sum(booked[m] for m in r.members)}")
    return split, both_paid


def compared(program: Program) -> list[str]:
    shown, rng = images(), random.Random(3700)
    of_three = list(shown)
    five = [(family_of(3, tuple(shown[of_three[i]] for i in chosen)), many) for chosen, many in families_of_five(of_three)]
    kinds = [("five blocks on three bits", five), ("others", [(f, 1) for f in small(random.Random(33))]), ("two sides", [(f, 1) for f in two_sides(1500, rng)])]
    lines = [f"compared: {len(five)} families of five blocks that stand for all {sum(m for _, m in five)} on three bits, {len(kinds[1][1])} others with up to 6 blocks, and {len(kinds[2][1])} with two sides of 2 to 5 blocks.",
             "Each with the whole credit and enough probes, and with a credit and a budget that are cut at random, given at once and in parts. The client looks at its limits after each solve.",
             " | ".join(["", "credit", "probes", *COLUMNS])]
    for title, asked in kinds:
        enough = [everything(f) + 1 for f, _ in asked]
        cut = [rng.randrange(c) for c in enough]
        parts, budgets = [in_parts(c, rng) for c in cut], [rng.randrange(1, 9) for _ in asked]

        def ask(engine: str, budget: Sequence[int], given: Sequence[tuple[int, ...]]) -> list[Answer]:
            lines = side_by_side(program, [request(engine, f, b, p, 1) for (f, _), b, p in zip(asked, budget, given, strict=True)])
            return [answer(line, len(p), True) for line, p in zip(lines, given, strict=True)]
        for how, budget, credit in (("whole", enough, enough), ("cut", budgets, cut)):
            for engine in (WHOLE, *AFTER, *ALONE):
                table = Counter[str]()
                answers = ask(engine, budget, [(c,) for c in credit])
                for (family, many), got, given in zip(asked, answers, credit, strict=True):
                    split, both = looked_at(family, got, engine)
                    for name, amount in zip(COLUMNS, (1, len(got.regions) > 1, got.end.width == 0, got.end.width, given - got.end.left, got.end.probes, split, both), strict=True):
                        table[name] += many * amount
                if how == "cut" and engine != WHOLE:
                    for (family, _), got, other in zip(asked, answers, ask(engine, budget, parts), strict=True):
                        if (got.end, got.regions, got.paid) != (other.end, other.regions, other.paid):
                            fail(f"{family}: the parts matter: {got}, {other}")
                lines.append(" | ".join([title, how, SAYS[engine], *(str(table[c]) for c in COLUMNS)]))
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones

# Two more families for a region, from a search among random ones: after the client's rounds one needs two probes, and the other one three. Both show all eight tuples.
TWO_PROBES: Final = ((related(False, 1, 2),), (fixed(0, 0),), (related(True, 0, 2),), (fixed(2, 0), related(True, 1, 0)), (related(True, 1, 2),))
THREE_PROBES: Final = ((fixed(0, 0),), (related(False, 0, 2), related(True, 0, 1)), (fixed(2, 1),), (related(True, 2, 0),), (fixed(1, 0), related(False, 2, 0)), (fixed(2, 0),))
MIXED: Final = (ONE_PROBE, TWO_PROBES, THREE_PROBES) * 4


def regions_with(name: str, kinds: Sequence[tuple[tuple[Condition, ...], ...]], before: tuple[tuple[Condition, ...], ...] = ()) -> Load:
    """Four bits say in which region a tuple is, and three more what is there. `before` are older blocks, which may be in several regions."""
    width = 7
    says = [*before, *((*(fixed(3 + i, k >> i & 1) for i in range(4)), *cs) for k, region in enumerate(kinds) for cs in region)]
    blocks = tuple(block(width, tuple(range(width)), cs) for cs in says)
    return load(name, family_of(width, blocks), (0,) * len(blocks), len(frozenset[Row]().union(*(b.tuples() for b in blocks))))


# In the first two regions. All its tuples are shown already.
BRIDGE: Final = (fixed(0, 0), fixed(1, 0), fixed(2, 0), fixed(4, 0), fixed(5, 0), fixed(6, 0))
# In the first region only, but no single bit tells it from the second one. So the pairs with that one have to be solved.
LATE: Final = (fixed(0, 0), related(False, 3, 4), fixed(4, 0), fixed(5, 0), fixed(6, 0))


def region_loads() -> Iterator[Load]:
    yield regions_with("12 regions, one probe for each", (ONE_PROBE,) * 12)
    yield regions_with("the same, and one that is blocked", (OPEN_FOUR, *(ONE_PROBE,) * 12))
    yield regions_with("12 regions, one to three probes for each", MIXED)
    yield regions_with("the same mixed ones, and one that is blocked", (OPEN_FOUR, *MIXED))
    yield regions_with("the mixed ones, and the oldest block is in two of them", MIXED, (BRIDGE,))
    yield regions_with("the mixed ones, and the oldest block seems to be in two", MIXED, (LATE,))


@dataclass(frozen=True)
class Way:
    name: str
    engine: str
    budget: int | None      # None: enough for all


WAYS: Final = tuple(Way(f"{SAYS[e]}, {name}", e.lower(), budget) for name, budget in (("8 probes", 8), ("enough probes", None)) for e in (WHOLE, *AFTER)) + tuple(Way(f"{SAYS[e]}, enough probes", e.lower(), None) for e in ALONE)


def cases() -> Iterator[tuple[Load, Way]]:
    """And one large region, where all is as in CA35S. There the regions aren't asked alone."""
    for item in region_loads():
        yield from ((item, way) for way in WAYS)
    planes = next(earlier_loads())
    yield from ((planes, way) for way in WAYS if way.budget is None and way.engine in "wf")


def asked_of(item: Load, way: Way, parts: tuple[int, ...] | None = None) -> str:
    """The credit is one more than all pairs and triples. A look after as many solves as there are further blocks"""
    enough = everything(item.family) + 1
    return request(way.engine, item.family, enough if way.budget is None else way.budget, parts or (enough,), len(item.family.blocks) - 1)


def ending(item: Load, way: Way, line: str) -> tuple[str, str, int, int]:
    """The client's own limits, those by region, the solves and the probes"""
    end = answer(line, 1, False).end
    if not end.own[0] <= end.low <= item.union <= end.high <= end.own[1]:
        fail(f"{item.name}, {way.name}: {line}; the number is {item.union}")
    return f"{end.own[0]}-{end.own[1]}", f"{end.low}-{end.high}", everything(item.family) + 1 - end.left, end.probes


def told(program: Program) -> list[str]:
    """How far the limits by region are apart after each probe, or after each tenth one if the regions ask alone. The client's solves before the first probe are one part of the credit."""
    lines = ["what each probe tells: how far the limits by region are apart before the first one, and after each. If the regions ask alone, after each tenth one"]
    asked = [(item, way) for item in region_loads() for way in WAYS if way.budget is None]
    ends = [answer(line, 1, False).end for line in side_by_side(program, [asked_of(item, way) for item, way in asked])]

    def credit(item: Load, way: Way, end: Seen) -> tuple[int, ...]:
        step = 10 if way.engine.upper() in ALONE else 1
        return (everything(item.family) + 1 - end.left - end.probes, *(min(step, end.probes - k) for k in range(0, end.probes, step)))
    parts = [credit(item, way, end) for (item, way), end in zip(asked, ends, strict=True)]
    for (item, way), given, line in zip(asked, parts, side_by_side(program, [asked_of(item, way, given) for (item, way), given in zip(asked, parts, strict=True)]), strict=True):
        seen = answer(line, len(given), False).seen
        if [s.probes for s in seen] != [sum(given[1:k + 1]) for k in range(len(given))]:
            fail(f"{item.name}, {way.name}: a solve between the probes isn't one of them")
        lines.append(" | ".join([item.name, SAYS[way.engine.upper()], " ".join(str(s.width) for s in seen)]))
    return lines


def counted(program: Program) -> list[str]:
    lines = ["what one request does. The credit is enough for all pairs and triples; pairs that share nothing are found by position first",
             "limits: CA35S's; by region: both together. solves: all that are paid, the probes too. cells: looked up in the ledger. renamed: thirds that are copied into the ledger of a region",
             "request | the number | way | limits | by region | solves | probes | cells | renamed"]
    for item, way in cases():
        line, ticks = program.work(asked_of(item, way))
        lines.append(" | ".join(map(str, [item.name, item.union, way.name, *ending(item, way, line), program.functions(ticks, "CA30R.Ledger")["look"], program.functions(ticks, "CA36D.Regions")["renamed"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for item, way in cases():
        text = asked_of(item, way)
        line = subprocess.run([str(program)], input=text, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
        ending(item, way, line)
        plan.append((item.name, way.name, [text], [line]))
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
        runs: Sequence[Sample] = taken[name, how]
        try:
            live = f"{timed(program, requests, want, '-G1', '-A64k', '-F0.1').live:.2f}"
        except subprocess.TimeoutExpired:
            live = f"stopped at {LIMIT:.0f} s"
        print(f"{name} | {how} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca37d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca37d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return new_program(root / "out" / "Main", root / "ca37d" / ".hpc")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = build(Path(name), "-fhpc")
                report = "\n".join([*compared(program), *told(program), *counted(program)]) + "\n"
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
