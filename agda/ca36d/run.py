#!/usr/bin/env python3
"""Step CA36D: CA35S's client, with limits for each region of blocks that share nothing with the others. An account from the rows of the blocks works out the
regions again from what was paid, and looks at the limits of each one. What the program does is counted and timed (doc/reports/REPORT-CA36D.md). Run by hand; the
study's check covers agda/clients/CA36D and agda/test/refused/CA36D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36d/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36d/run.py record'         the same, but write agda/ca36d/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36d/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. The families and the account from rows are those of CA35D's
run.py, the account's ledger is that of CA35K's, and the twelve regions are those of CA35S's. Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from itertools import combinations, pairwise
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca36d" / "recorded.txt"
# One block with one name and no condition is `1 0 0`, after `1 1` for one position and one block.
MALFORMED: Final = ("c", "c 0", "c 0 1", "c 0 1 1 1 1 0 0", "c 0 1 1 1 1 0 0 1", "c 0 1 1 1 1 0 0 1 5 5", "x 0 1 1 1 1 0 0 1 5", "c 0 1 1 1 1 1 0 1 5")

type Row = tuple[int, ...]
type Members = tuple[int, ...]


# What this account uses of the earlier ones, with its types. They are loaded by their paths, so mypy can't see them there.

class Condition(Protocol):
    def holds(self, row: Row) -> bool: ...


class Block(Protocol):
    @property
    def says(self) -> tuple[Condition, ...]: ...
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


class Account(Protocol):
    @property
    def union(self) -> int: ...
    @property
    def now(self) -> object | None: ...      # four blocks of which each three share something, or None


class Truth(Protocol):
    @property
    def images(self) -> tuple[frozenset[Row], ...]: ...
    @property
    def apart(self) -> frozenset[frozenset[int]]: ...       # pairs that fix different bits at one position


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


_client = loaded("ca35s")
_triples, _queue = sys.modules["ca35d_run"], sys.modules["ca35k_run"]

small: Final[Callable[[random.Random], Iterator[Family]]] = _triples.small
images: Final[Callable[[], dict[int, Block]]] = _triples.images
families_of_five: Final[Callable[[Sequence[int]], Iterator[tuple[tuple[int, ...], int]]]] = _triples.families_of_five
family_of: Final[Callable[[int, tuple[Block, ...]], Family]] = _triples.family_of
block: Final[Callable[[int, tuple[int, ...], tuple[Condition, ...]], Block]] = _triples.block
fixed: Final[Callable[[int, int], Condition]] = _triples.fixed
related: Final[Callable[[bool, int, int], Condition]] = _triples.related
load: Final[Callable[[str, Family, tuple[int, ...], int], Load]] = _triples.load
account: Final[Callable[[Sequence[int]], Account]] = _triples.account
everything: Final[Callable[[Family], int]] = _triples.everything
side_by_side: Final[Callable[[Program, list[str]], list[str]]] = _triples.side_by_side
earlier_loads: Final[Callable[[], Iterator[Load]]] = _triples.loads
side_by_side_regions: Final[Callable[[int, int], Load]] = _client.side_by_side_regions
in_parts: Final[Callable[[int, random.Random], tuple[int, ...]]] = _client.in_parts
truth: Final[Callable[[Family], Truth]] = _queue.truth
new_ledger: Final[Callable[[Truth], Ledger]] = _queue.Ledger
new_program: Final[Callable[[Path, Path], Program]] = _triples._client.Program
timed: Final[Callable[..., Sample]] = _triples.timed
spread: Final[Callable[[list[float]], str]] = _triples.spread
LIMIT: Final[float] = _triples.LIMIT
HEAP: Final[str] = _triples.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36d: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What is asked, and what is printed

def request(engine: str, family: Family, budget: int, parts: tuple[int, ...], period: int = 0) -> str:
    return " ".join([engine, *map(str, (period, budget, family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers()), len(parts), *parts))])


@dataclass(frozen=True)
class Seen:
    """After a part of the credit: the client's own limits, those by region, the probes, and what is left"""
    own: tuple[int, int]
    low: int
    high: int
    probes: int
    left: int

    @property
    def known(self) -> bool:
        return self.low == self.high


@dataclass(frozen=True)
class Region:
    low: int
    high: int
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
    regions = tuple(Region(next(numbers), next(numbers), some(next(numbers))) for _ in range(next(numbers))) if in_full else ()
    paid = tuple(some(2 + next(numbers)) for _ in range(next(numbers))) if in_full else ()
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return Answer(tuple(seen), regions, paid)


# ---------------------------------------------------------------------------------------------------------------------
# Compared

COLUMNS: Final = ("families", "two regions or more", "the client's limits meet", "the limits by region meet", "narrower by region", "by how much together", "the regions' sum alone is wider on a side")


def regions_of(family: Truth, paid: Iterable[Members]) -> set[frozenset[int]]:
    """Two blocks are apart if a paid pair says so, or two of their bits, or if one of them shows nothing. All others are joined."""
    apart = set(family.apart) | {frozenset(m) for m in paid if len(m) == 2 and not family.images[m[0]] & family.images[m[1]]}
    joined = {i: frozenset((i,)) for i in range(len(family.images))}
    for a, b in combinations(joined, 2):
        if frozenset((a, b)) not in apart and family.images[a] and family.images[b]:
            both = joined[a] | joined[b]
            joined.update(dict.fromkeys(both, both))
    return set(joined.values())


def looked_at(family: Family, got: Answer, who: str) -> None:
    """Nothing is paid that the ledger tells already, and nothing twice. The regions are those of the account. Each number is between its limits."""
    of = truth(family)
    union, ledger = len(frozenset[Row]().union(*of.images)), new_ledger(of)

    def wrong(what: str) -> NoReturn:
        fail(f"{family}, {who}: {what}; {got}")
    for members in got.paid:
        if not ledger.open(members):
            wrong(f"{members} tells nothing")
        ledger.solve(members)
    if len({frozenset(m) for m in got.paid}) != len(got.paid):
        wrong("something is paid twice")
    if any(not s.own[0] <= s.low <= union <= s.high <= s.own[1] for s in got.seen):
        wrong(f"the number is {union}")
    if any(not old.own[0] <= new.own[0] <= new.own[1] <= old.own[1] for old, new in pairwise(got.seen)):
        wrong("the client's limits get wider")
    if sum(len(r.members) for r in got.regions) != len(of.images) or {frozenset(r.members) for r in got.regions} != regions_of(of, got.paid):
        wrong(f"the regions are {regions_of(of, got.paid)}")
    for r in got.regions:
        if not r.low <= len(frozenset[Row]().union(*(of.images[m] for m in r.members))) <= r.high:
            wrong(f"the limits of {r} are wrong")
    low, high = sum(r.low for r in got.regions), sum(r.high for r in got.regions)
    want = got.end.own if len(got.regions) < 2 or got.end.own[0] == got.end.own[1] else (max(low, got.end.own[0]), min(high, got.end.own[1]))
    if (got.end.low, got.end.high) != want:
        wrong(f"the limits should be {want}")


def two_sides(many: int, rng: random.Random) -> Iterator[Family]:
    """Random blocks on three bits, on two sides that share nothing. One more bit says which side, or two bits together, so that no single bit does, and only solves tell. Some have
    a block that knows no side."""
    def one(says: tuple[Condition, ...]) -> Block:
        more = [fixed(rng.randrange(3), rng.randrange(2)) if rng.randrange(2) else related(bool(rng.randrange(2)), *rng.sample(range(3), 2)) for _ in range(rng.randrange(1, 3))]
        return block(5, tuple(range(5)), (*says, *more))
    for _ in range(many):
        plain = rng.randrange(2)
        sides = [((fixed(3, k), fixed(4, 0)) if plain else (related(bool(k), 3, 4),)) for k in (0, 1)]
        blocks = [one(sides[k]) for k in (0, 1) for _ in range(rng.randrange(2, 6))] + [one(()) for _ in range(rng.randrange(4) == 0)]
        rng.shuffle(blocks)
        yield family_of(5, tuple(blocks))


def compared(program: Program) -> list[str]:
    shown, rng = images(), random.Random(3600)
    of_three = list(shown)
    five = [(family_of(3, tuple(shown[of_three[i]] for i in chosen)), many) for chosen, many in families_of_five(of_three)]
    kinds = [("five blocks on three bits", five), ("others", [(f, 1) for f in small(random.Random(33))]), ("two sides", [(f, 1) for f in two_sides(1500, rng)])]
    lines = [f"compared: {len(five)} families of five blocks that stand for all {sum(m for _, m in five)} on three bits, {len(kinds[1][1])} others with up to 6 blocks, and {len(kinds[2][1])} with two sides of 2 to 5 blocks.",
             "Each with the whole credit and no probes, with probes, and with a credit and a budget that are cut at random, given at once and in parts. All regions and their limits are looked at",
             "With no period the client looks at its own limits only between its rounds, so with a cut credit these can be older than its ledger. One row has a look after each solve instead",
             " | ".join(["", "credit, probes", *COLUMNS])]
    for title, asked in kinds:
        enough = [everything(f) + 1 for f, _ in asked]
        cut = [rng.randrange(c) for c in enough]
        parts, budgets = [in_parts(c, rng) for c in cut], [rng.randrange(3) for _ in asked]

        def ask(budget: Sequence[int], given: Sequence[tuple[int, ...]], period: int = 0) -> list[Answer]:
            lines = side_by_side(program, [request("R", f, b, p, period) for (f, _), b, p in zip(asked, budget, given, strict=True)])
            return [answer(line, len(p), True) for line, p in zip(lines, given, strict=True)]
        at_once = ask(budgets, [(c,) for c in cut])
        for how, answers in (("whole, none", ask([0] * len(asked), [(c,) for c in enough])), ("whole, enough", ask(enough, [(c,) for c in enough])), ("cut", at_once), ("cut, a look after each solve", ask(budgets, [(c,) for c in cut], 1)), ("cut, in parts", ask(budgets, parts))):
            table = Counter[str]()
            for (family, many), got, other in zip(asked, answers, at_once, strict=True):
                looked_at(family, got, how)
                if how == "cut, in parts" and (got.end, got.regions, got.paid) != (other.end, other.regions, other.paid):
                    fail(f"{family}: the parts matter: {got}, {other}")
                own, end, regional = got.end.own, got.end, len(got.regions) > 1 and got.end.own[0] < got.end.own[1]
                saved = own[1] - own[0] - (end.high - end.low)
                wider = regional and (sum(r.low for r in got.regions) < own[0] or sum(r.high for r in got.regions) > own[1])
                for name, amount in zip(COLUMNS, (1, len(got.regions) > 1, own[0] == own[1], end.known, saved > 0, saved, wider), strict=True):
                    table[name] += many * amount
            if how == "cut, in parts":
                lines.append(f"{title}: with a credit in parts, the limits by region are wider on a side after a further part {sum(m * any(new.low < old.low or new.high > old.high for old, new in pairwise(got.seen)) for (_, m), got in zip(asked, answers, strict=True))} times")
            else:
                lines.append(" | ".join([title, how, *(str(table[c]) for c in COLUMNS)]))
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones. The numbers are worked out by hand, not from rows.

def with_a_bridge() -> Load:
    """The twelve regions, and one more block that shares a tuple with blocks of two of them. All its tuples are shown already."""
    twelve = side_by_side_regions(0, 12)
    more = block(7, tuple(range(7)), (*(fixed(i, 0) for i in (0, 1, 2)), *(fixed(3 + i, 0) for i in (1, 2, 3))))
    blocks = (*twelve.family.blocks, more)
    return load("the same twelve, and a block in two of them", family_of(7, blocks), (0,) * len(blocks), twelve.union)


def loads() -> Iterator[Load]:
    yield side_by_side_regions(0, 12)
    yield with_a_bridge()
    yield side_by_side_regions(1, 12)
    yield from earlier_loads()


@dataclass(frozen=True)
class Way:
    name: str
    engine: str
    budget: int | None      # None: enough for all
    credit: int | None = None


WAYS: Final = tuple(Way(f"{who}, {probes}", engine, budget) for probes, budget in (("no probes", 0), ("8 probes", 8), ("enough probes", None)) for who, engine in (("CA35S", "c"), ("by region", "r")))


def cases() -> Iterator[tuple[Load, Way]]:
    """Each load in all ways. And one large region that is still open, since the credit ends too early"""
    for item in loads():
        yield from ((item, way) for way in WAYS)
    planes = next(earlier_loads())
    yield planes, Way("CA35S, credit 300", "c", 0, 300)
    yield planes, Way("by region, credit 300", "r", 0, 300)


def credit_for(item: Load, way: Way) -> int:
    return everything(item.family) + 1 if way.credit is None else way.credit


def asked_of(item: Load, way: Way) -> str:
    """The credit is one more than all pairs and triples, unless the way has its own. A look after as many solves as there are further blocks"""
    enough = everything(item.family) + 1
    return request(way.engine, item.family, enough if way.budget is None else way.budget, (credit_for(item, way),), len(item.family.blocks) - 1)


def ending(item: Load, way: Way, line: str) -> tuple[str, str, int, int]:
    """The client's own limits, those by region, the solves and the probes"""
    end = answer(line, 1, False).end
    if not end.own[0] <= end.low <= item.union <= end.high <= end.own[1]:
        fail(f"{item.name}, {way.name}: {line}; the number is {item.union}")
    return f"{end.own[0]}-{end.own[1]}", "-" if way.engine == "c" else f"{end.low}-{end.high}", credit_for(item, way) - end.left, end.probes


def regions_told(program: Program, item: Load, way: Way) -> str:
    """How many regions there are in the end. This is asked for in a further run that isn't counted."""
    if way.engine == "c":
        return "-"
    return str(len(answer(program.ask([asked_of(item, way).replace("r", "R", 1)], program.path.parent / "all.tix")[0], 1, True).regions))


def counted(program: Program) -> list[str]:
    lines = ["what one request does. The credit is enough for all pairs and triples if no other is named; pairs that share nothing are found by position first",
             "limits: CA35S's; by region: both together. solves: all that are paid, the probes too. cells: looked up in the ledger. renamed: thirds that are copied into the ledger of a region",
             "request | the number | way | limits | by region | solves | probes | cells | renamed | regions, not counted"]
    for item, way in cases():
        line, ticks = program.work(asked_of(item, way))
        lines.append(" | ".join(map(str, [item.name, item.union, way.name, *ending(item, way, line), program.functions(ticks, "CA30R.Ledger")["look"], program.functions(ticks, "CA36D.Regions")["renamed"], regions_told(program, item, way)])))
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
    for part in ("src", "clients", "ca36d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca36d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return new_program(root / "out" / "Main", root / "ca36d" / ".hpc")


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
