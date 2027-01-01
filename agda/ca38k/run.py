#!/usr/bin/env python3
"""Step CA38K: what should run first, with one credit for everything, compiled (doc/reports/REPORT-CA38K.md). Run by hand; the study's check covers
agda/clients/CA38K and agda/test/refused/CA38K.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38k/run.py check known'           the families from before, against agda/ca38k/known.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38k/run.py check fresh'           the fresh sample, against agda/ca38k/fresh.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38k/run.py check work'            the work of single requests, against agda/ca38k/work.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38k/run.py record known'          the same, but write it; or `fresh` or `work`
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38k/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine

The requests are explained in agda/clients/CA38K/Program.agda. The policies were chosen with the families from before. What is pinned is in PINNED, and the fresh
sample is in `fresh`: both were committed before the fresh sample was first run. The account knows the rows that each block shows. Direct counting is followed
by CA37G's model, which says for each solve of which blocks it is. The newest block is 0.
"""
import csv
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, replace
from importlib.util import module_from_spec, spec_from_file_location
from multiprocessing import get_context
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
type Members = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38k: {message}")


class Condition(Protocol): ...


class Block(Protocol):
    def numbers(self) -> list[int]: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...


class Account(Protocol):
    family: Family
    everyone: range
    shared: Callable[[Members], int]
    union: int


class Reply(Protocol):
    low: int
    high: int
    before: tuple[Members, ...]
    paid: tuple[Members, ...]
    fours: tuple[tuple[Members, int], ...]


class Region(Protocol):
    everyone: Members


class Told(Protocol):
    low: int
    high: int
    direct: bool
    found: int
    paid: int
    empty: int
    regions: tuple[Region, ...]
    count: Reply
    @property
    def known(self) -> bool: ...


class Asked(Protocol): ...


class Program(Protocol):
    path: Path
    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Sample(Protocol):
    elapsed: float
    allocated: float
    live: float


class Load(Protocol):
    name: str
    family: Family


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
_joined, _count = landed("ca37r"), landed("ca36r")
new_account: Final[Callable[[Family, bool], Account]] = _count.Account
held_out: Final[Callable[[random.Random, int], Iterator[Account]]] = _count.held_out
small: Final[Callable[[random.Random], Iterator[Family]]] = _count.small
new_family: Final[Callable[[int, tuple[Block, ...]], Family]] = _count.new_family
new_block: Final[Callable[[int, Members, tuple[Condition, ...]], Block]] = _count.new_block
fixed: Final[Callable[[int, int], Condition]] = _count.fixed
related: Final[Callable[[bool, int, int], Condition]] = _count.related
planes: Final[Callable[[int], Family]] = _count.planes
earlier_loads: Final[Callable[[], Iterator[Load]]] = _count.loads
new_program: Final[Callable[[Path, Path], Program]] = _count.new_program
timed: Final[Callable[..., Sample]] = _count.timed
spread: Final[Callable[[list[float]], str]] = _count.spread
read: Final[Callable[[Account, str], Told]] = _joined.told
_right: Final[Callable[[Account, Asked, Told, str], None]] = _joined.right
_changed: Final[Callable[..., Told]] = replace
followed: Final[Callable[[Told, Sequence[int]], tuple[Told, list[Members]]]] = _joined.followed
ANY: Final[Asked] = _count.as_asked((_joined.ALL,))


# ---------------------------------------------------------------------------------------------------------------------
# What is asked

ENOUGH: Final = 10 ** 6
CREDITS: Final = (10, 20, 40, 80, ENOUGH)


@dataclass(frozen=True)
class Way:
    """`first` is how much the client may pay before direct counting. None: as much as there is"""
    name: str
    letter: str
    first: int | None = 0

    def prefix(self, credit: int) -> int:
        return credit if self.first is None else self.first


STRAIGHT: Final = Way("direct at once", "S")
OPTION: Final = Way("the option", "C")
CLIENT_FIRST: Final = Way("all of the client, then direct by region", "A", None)
WAYS: Final = (STRAIGHT, Way("0, then direct by region", "A"), *(Way(f"{k}, then direct by region", "A", k) for k in (5, 10, 20, 40)), CLIENT_FIRST, Way("ordinary alone", "O"), Way("joined (CA37R)", "J"), OPTION)
BY_REGION: Final = WAYS[1]

PINNED: Final = (
    "For the number itself: direct counting at once. It is expected to give the most numbers at a credit of 80 or more, and the least time in each class but the separate regions in sight.",
    f"For limits at a credit that isn't enough: {CLIENT_FIRST.name}. It is expected to give a smaller mean width than direct counting at once, at each credit below 'enough'.",
    "The option, by region only if the hints separate the blocks, is justified as a named choice if it takes at most 0.9 of the time of direct counting at once for the separate regions",
    "in sight, and at most 1.1 of it in each other class.",
)


def request(way: Way, family: Family, credit: int, short: bool = False, first: int | None = None) -> str:
    letter = way.letter.lower() if short else way.letter
    return " ".join(map(str, (letter, way.prefix(credit) if first is None else first, credit, 0, 0, 0, 0, family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers()))))


def shape(got: Told) -> tuple[object, ...]:
    return got.low, got.high, got.direct, got.paid, got.empty, got.regions


def spent(got: Told) -> int:
    return len(got.count.before) + len(got.count.paid) + len(got.count.fours) + got.paid


# ---------------------------------------------------------------------------------------------------------------------
# The families

def drawn(draw: random.Random, width: int, base: int = 0) -> Condition:
    return fixed(base + draw.randrange(width), draw.randrange(2)) if draw.random() < .5 else related(draw.random() < .5, *(base + x for x in draw.sample(range(width), 2)))


def chained(width: int, length: int, says: Callable[[int], tuple[Condition, ...]]) -> Block:
    """Each position is the start of a chain of names, all but the first hidden, and the conditions are about the last ones, from this name on."""
    last = width * (length - 1)
    return new_block(width * length, tuple(range(width)), (*(related(False, n, n + width) for n in range(last)), *says(last)))


def as_before(draw: random.Random, pool: dict[int, list[Block]]) -> Family:
    """CA36R's generator, without its condition that some four share a tuple"""
    width = draw.choice((3, 4, 5))

    def one() -> Block:
        if width in pool and draw.random() < .3:
            return draw.choice(pool[width])
        return new_block(width, tuple(range(width)), tuple(drawn(draw, width) for _ in range(draw.choice((1, 1, 2, 2, 3)))))
    return new_family(width, tuple(one() for _ in range(draw.randrange(5, 10))))


def low_overlap(draw: random.Random) -> Family:
    width = draw.randrange(6, 9)
    return new_family(width, tuple(new_block(width, tuple(range(width)), tuple(drawn(draw, width) for _ in range(draw.randrange(3, 6)))) for _ in range(draw.randrange(6, 17))))


def containment(draw: random.Random) -> Family:
    """A block may say what an earlier one says, and more. Then it lies within that one."""
    width = draw.randrange(4, 7)
    says: list[tuple[Condition, ...]] = [(drawn(draw, width),) for _ in range(2)]
    while len(says) < draw.randrange(5, 12):
        says.append((*draw.choice(says), drawn(draw, width)))
    draw.shuffle(says)
    return new_family(width, tuple(new_block(width, tuple(range(width)), s) for s in says))


def repeated(draw: random.Random) -> Family:
    """Two to four images, and each block shows one of them, often through other names"""
    width = draw.randrange(4, 7)
    images = [[(draw.random() < .5, draw.randrange(width), draw.randrange(width), draw.randrange(2)) for _ in range(draw.randrange(1, 4))] for _ in range(draw.randrange(2, 5))]

    def one() -> Block:
        image = draw.choice(images)
        return chained(width, draw.randrange(1, 4), lambda base: tuple(fixed(base + a, v) if one or a == b else related(bool(v), base + a, base + b) for one, a, b, v in image))
    return new_family(width, tuple(one() for _ in range(draw.randrange(5, 12))))


def hidden_chains(draw: random.Random) -> Family:
    width = draw.randrange(4, 7)
    return new_family(width, tuple(chained(width, draw.randrange(4, 13), lambda base: tuple(drawn(draw, width, base) for _ in range(draw.randrange(1, 4)))) for _ in range(draw.randrange(5, 10))))


def regions(draw: random.Random, hidden: bool) -> Family:
    """Two to sixteen regions of two to five blocks. Four bits say in which one a tuple is. `hidden`: only about the last name of a chain"""
    which = draw.sample(range(16), draw.randrange(2, 17))
    blocks = [chained(7, 2 if hidden else 1, lambda base: (*(fixed(base + 3 + i, k >> i & 1) for i in range(4)), *(drawn(draw, 3, base) for _ in range(draw.randrange(1, 3)))))
              for k in which for _ in range(draw.randrange(2, 6))]
    draw.shuffle(blocks)
    return new_family(7, tuple(blocks))


EACH: Final = 300
HIDING: Final = ("repeated images", "large hidden chains", "separate regions behind hidden names")    # too many names for rows, so CA36F's classes of names are counted


def fresh() -> Iterator[tuple[str, list[Account]]]:
    """The fresh sample. Nothing is filtered out."""
    pool = dict[int, list[Block]]()
    for f in small(random.Random(3801)):
        pool.setdefault(f.positions, []).extend(f.blocks)
    kinds: tuple[tuple[str, Callable[[random.Random], Family]], ...] = (
        ("as before, unfiltered", lambda d: as_before(d, pool)), ("low overlap", low_overlap), ("containment", containment), ("repeated images", repeated),
        ("large hidden chains", hidden_chains), ("separate regions in sight", lambda d: regions(d, False)), ("separate regions behind hidden names", lambda d: regions(d, True)))
    for seed, (name, kind) in enumerate(kinds, start=3810):
        draw = random.Random(seed)
        yield name, [new_account(kind(draw), name not in HIDING) for _ in range(EACH)]


def known() -> Iterator[tuple[str, list[Account]]]:
    yield "the 3,000 held-out families", list(held_out(random.Random(3600), 3000))


# ---------------------------------------------------------------------------------------------------------------------
# Compared

COLUMNS: Final = ("number known", "mean width", "solves", "by the client", "fours", "direct", "direct, and nothing is shared", "direct, and paid before")
type Table = dict[tuple[Way, int], Counter[str]]


def five_share(of: Account, least: int, members: tuple[int, ...] = ()) -> bool:
    """Do some five different blocks share as many tuples? Each block more can only make it less, so a choice that shares too little isn't followed."""
    if members and of.shared(members) < least:
        return False
    return len(members) == 5 or any(five_share(of, least, (*members, m)) for m in of.everyone if not members or m > members[-1])


def right(of: Account, got: Told, what: str) -> None:
    """CA37R's check. There the largest number that five share is looked for among all choices of five, and with 65 blocks that takes many minutes."""
    _right(of, ANY, _changed(got, found=0), what)
    if got.found and not five_share(of, got.found):
        fail(f"{what}: no five share so many: {got}")


def compared_part(path: Path, ofs: list[Account]) -> tuple[Table, Counter[str], list[bool]]:
    """Each reply against the account, and all direct counting against the model"""
    program = new_program(path, path.parent / f"part{id(ofs)}.hpc")
    counts = path.parent / "none.tix"
    plans = [(way, credit) for way in WAYS for credit in CREDITS]
    got = iter(program.ask([request(way, of.family, credit) for of in ofs for way, credit in plans], counts))
    replies = [{plan: read(of, next(got)) for plan in plans} for of in ofs]
    counted = [(way, c) for way, c in plans if way.letter in "SA"]
    # The same client, and no credit for direct counting. What the client paid is its whole credit.
    starts = iter(program.ask([request(way, of.family, paid, first=paid) for of, said in zip(ofs, replies, strict=True) for way, c in counted for paid in (len(said[way, c].count.before),)], counts))
    short = iter(program.ask([request(way, of.family, credit, short=True) for of in ofs for way, credit in plans], counts))
    table: Table = {plan: Counter[str]() for plan in plans}
    best, open_ones = Counter[str](), list[bool]()
    for of, said in zip(ofs, replies, strict=True):
        for (way, credit), r in said.items():
            what = f"{way.name}, {request(way, of.family, credit)}"
            right(of, r, what)
            if spent(r) > credit:
                fail(f"{what}: {spent(r)} solves")
            if list(map(int, next(short).split())) != [r.low, r.high, spent(r)]:
                fail(f"{what}: the short reply is another one")
            before = {tuple(sorted(m)) for m in (*r.count.before, *r.count.paid)}
            again = 0
            if (way, credit) in counted:
                start = read(of, next(starts))
                want, solved = followed(start, (credit - len(r.count.before),))
                if start.paid or start.count.before != r.count.before or shape(r) != shape(want) or len(set(solved)) != len(solved):
                    fail(f"{what}: {r}, and the model says {want}")
                if r.empty != sum(not of.shared(tuple(sorted(m))) for m in solved):
                    fail(f"{what}: the empty ones are wrong")
                again = sum(tuple(sorted(m)) in before for m in solved)
            if credit == ENOUGH and way.letter != "O" and not r.known:
                fail(f"{what}: the number isn't known")
            for name, amount in zip(("families", *COLUMNS), (1, r.known, r.high - r.low, spent(r), len(before), len(r.count.fours), r.paid, r.empty, again), strict=True):
                table[way, credit][name] += amount
        for credit in CREDITS:
            # The option is one of two others, by the number of regions that the hints give.
            if said[OPTION, credit] != said[BY_REGION if len(said[BY_REGION, credit].regions) > 1 else STRAIGHT, credit]:
                fail(f"the option: {request(OPTION, of.family, credit)}")
        least = {way: spent(said[way, ENOUGH]) for way in WAYS if way.letter != "O"}
        for way, n in least.items():
            best[way.name] += n == min(least.values())
        joined = said[WAYS[-2], ENOUGH]
        open_ones.append(bool(joined.direct or joined.count.fours))
    return table, best, open_ones


def rows(title: str, ofs: list[Account], parts: list[tuple[Table, Counter[str], list[bool]]]) -> list[str]:
    table = {plan: sum((t[plan] for t, _, _ in parts), Counter[str]()) for plan in parts[0][0]}
    best = sum((b for _, b, _ in parts), Counter[str]())
    sizes = [len(of.everyone) for of in ofs]
    lines = ["", f"{title}: {len(ofs)} families of {min(sizes)} to {max(sizes)} blocks, {sum(sizes)} in all", " | ".join(["credit", "way", *COLUMNS])]
    for credit in CREDITS:
        for way in WAYS:
            c = table[way, credit]
            lines.append(" | ".join([str(credit) if credit != ENOUGH else "enough", way.name, *(f"{c[n] / c['families']:.2f}" if n == "mean width" else "-" if n.startswith("direct, and paid") and way.letter not in "SA" else str(c[n]) for n in COLUMNS)]))
    return [*lines, "with enough credit, fewest solves, or as few as another: " + ", ".join(f"{w.name} {best[w.name]}" for w in WAYS if w.letter != "O")]


PARTS: Final = 12


def compared(program: Program, samples: Iterator[tuple[str, list[Account]]], split: bool) -> list[str]:
    lines = ["each reply is checked against the rows, and all direct counting is what CA37G's model says: the limits, the solves and the empty ones", "mean width: of the limits, highest less lowest. Solves are for two blocks or more"]
    global _ofs
    for title, ofs in samples:
        _ofs = ofs
        with ProcessPoolExecutor(4, get_context("fork")) as pool:      # the accounts aren't sent, only their places
            parts = list(pool.map(_part, [program.path] * PARTS, range(PARTS)))
        lines += rows(title, ofs, parts)
        if split:
            is_open = [o for k in range(PARTS) for o in parts[k][2]]
            placed = [of for k in range(PARTS) for of in ofs[k::PARTS]]
            _ofs = [of for of, o in zip(placed, is_open, strict=True) if o]
            with ProcessPoolExecutor(4, get_context("fork")) as pool:
                lines += rows("of these, those that stay open when all pairs and triples are known", _ofs, list(pool.map(_part, [program.path] * PARTS, range(PARTS))))
    wrong = ["S", "S 0", "S 0 5", "S 0 5 0 0 0 1 5 1 1 1 0 0", "Z 0 5 0 0 0 0 1 1 1 0 0", "S 0 5 0 0 0 0 1 1 1 0 0 7"]
    if refused := [r for r in program.ask(wrong, program.path.parent / "wrong.tix") if r != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, "", f"refused: {len(wrong)} malformed requests"]


_ofs: list[Account] = []


def _part(path: Path, k: int) -> tuple[Table, Counter[str], list[bool]]:
    return compared_part(path, _ofs[k::PARTS])


# ---------------------------------------------------------------------------------------------------------------------
# One request each

def behind(many: int) -> Family:
    """Rings of four in as many regions, which the blocks tell only about the last of eight names"""
    ring: tuple[Callable[[int], tuple[Condition, ...]], ...] = (lambda b: (fixed(b, 0),), lambda b: (related(False, b, b + 1),), lambda b: (related(False, b + 1, b + 2),), lambda b: (fixed(b + 2, 0),))

    def one(k: int, says: Callable[[int], tuple[Condition, ...]]) -> Block:
        return chained(7, 8, lambda base: (*(fixed(base + 3 + i, k >> i & 1) for i in range(4)), *says(base)))
    return new_family(7, tuple(one(k, says) for k in range(many) for says in ring))


def loads() -> Iterator[tuple[str, Account]]:
    for item in earlier_loads():
        if item.name not in ("one ring of four", "4 rings", "7 blocks that all share something"):
            yield item.name, new_account(item.family, False)
    yield "12 rings behind long hidden names", new_account(behind(12), False)
    for many in (11, 15):
        yield f"{many} blocks that all share something", new_account(planes(many), False)


ONE_BY_ONE: Final = (STRAIGHT, BY_REGION, WAYS[4], CLIENT_FIRST, *WAYS[-3:])


def counted(program: Program) -> list[str]:
    lines = ["what one request does with enough credit. all solved: each time that the conditions of a block, or of some together, are solved, so single blocks count here too. conditions: how many the solver takes in", "",
             "request | blocks | the number | way | limits | by the client | fours | direct | all solved | joins | conditions"]
    for name, of in loads():
        if len(of.everyone) == 15:                       # too much for the program that counts
            continue
        for way in ONE_BY_ONE:
            line, ticks = program.work(request(way, of.family, ENOUGH))
            got = read(of, line)
            if not got.low <= of.union <= got.high or way.letter != "O" and not got.known:
                fail(f"{name}, {way.name}: {got}, and the number is {of.union}")
            # The short reply does the same work, as far as it is counted here.
            brief, again = program.work(request(way, of.family, ENOUGH, short=True))
            numbers = [[program.functions(t, module)[f] for module, f in (("CA13H.Store", "solve"), ("CA27F.Union", "joint"), ("CA13H.Store", "tell"))] for t in (ticks, again)]
            if numbers[0] != numbers[1] or list(map(int, brief.split())) != [got.low, got.high, spent(got)]:
                fail(f"{name}, {way.name}: the short reply does other work: {numbers}, {brief}")
            lines.append(" | ".join(map(str, [name, len(of.everyone), of.union, way.name, got.low if got.known else f"{got.low} to {got.high}", len(got.count.before) + len(got.count.paid), len(got.count.fours), got.paid, *numbers[0]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

LIMIT: Final = 10.0                     # seconds for one process
SOME: Final = 300
REPEATED: Final = 5


@dataclass(frozen=True)
class Job:
    name: str
    credit: int
    way: Way | None
    lines: tuple[str, ...]


def ran(program: Path, job: Job, *options: str) -> tuple[Sample, list[str]] | None:
    """None if it was stopped. `timed` compares what is printed, so the first run is for that."""
    try:
        done = subprocess.run([str(program)], input="\n".join(job.lines), capture_output=True, text=True, timeout=LIMIT, check=True).stdout.splitlines()
        return timed(program, list(job.lines), done, *options), done
    except subprocess.TimeoutExpired:
        return None


def jobs() -> Iterator[tuple[Job, list[Account]]]:
    yield Job("start and stop", 0, None, ()), []
    samples = [("the first held-out families", list(held_out(random.Random(3600), SOME))), *((f"fresh: {name}", ofs) for name, ofs in fresh())]
    for name, ofs in samples:
        for credit in (0, 40, ENOUGH) if name == samples[0][0] else (ENOUGH,):
            for way in ONE_BY_ONE:
                yield Job(name, credit, way, tuple(request(way, of.family, credit, short=True) for of in ofs)), ofs
    for name, of in loads():
        for way in ONE_BY_ONE:
            yield Job(name, ENOUGH, way, (request(way, of.family, ENOUGH, short=True),) * REPEATED), [of] * REPEATED


def measured(program: Program, rounds: int, raw: Path) -> None:
    known_numbers, expected, kept = dict[Job, int](), dict[Job, list[str]](), list[Job]()
    everything = []
    for job, ofs in jobs():                              # this is the warm-up too
        everything.append(job)
        if (first := ran(program.path, job)) is None:
            continue
        said = [tuple(map(int, line.split())) for line in first[1]]
        for of, (low, high, paid) in zip(ofs, said, strict=True):
            if not low <= of.union <= high or paid > job.credit:
                fail(f"{job.name}, {job.way}: {low} to {high} with {paid}, and the number is {of.union}")
        known_numbers[job] = sum(low == high for low, high, _ in said)
        expected[job] = first[1]
        kept.append(job)
    taken: dict[Job, list[Sample]] = {job: [] for job in kept}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "credit", "way", "elapsed ms", "allocated MB"])
        for turn in range(1, rounds + 1):
            for job in random.Random(turn).sample(kept, len(kept)):
                sample = timed(program.path, list(job.lines), expected[job])
                taken[job].append(sample)
                table.writerow([turn, job.name, job.credit, job.way.name if job.way else "-", f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"a whole process, reading and printing included, for {SOME} families or the same request {REPEATED} times; one warm-up, then {rounds} rounds in mixed order")
    print(f"a process is stopped after {LIMIT:.0f} s. What was stopped in the warm-up isn't measured: its time is only known to be more than that")
    print("live: the most that a collection saw in one more run with -G1 -A64k")
    print("request | credit | way | numbers known | elapsed ms: median (range) | allocated MB | live MB")
    for job in everything:
        start = f"{job.name} | {'enough' if job.credit == ENOUGH else job.credit} | {job.way.name if job.way else '-'}"
        if job not in taken:
            print(f"{start} | - | more than {1000 * LIMIT:.0f}, stopped | - | -")
            continue
        runs = taken[job]
        live = timed(program.path, list(job.lines), expected[job], "-G1", "-A64k").live
        print(f"{start} | {known_numbers[job]} of {len(job.lines)} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live:.2f}")


def build(root: Path, name: str, *flags: str) -> Program:
    """More than one program may come from the same sources. Then they are checked once."""
    if not (root / "src").exists():
        for part in ("src", "clients", "ca38k"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *flags, "Main.agda"], cwd=root / "ca38k", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return new_program(root / name / "Main", root / "ca38k" / ".hpc")


def report_of(which: str, root: Path) -> list[str]:
    if which == "fresh":
        return ["pinned before the fresh sample was run:", *PINNED, "", *compared(build(root, "plain"), fresh(), False)]
    return compared(build(root, "plain"), known(), True)


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command, "known" | "fresh" | "work" as which]:
            with tempfile.TemporaryDirectory() as name:
                root = Path(name)
                report = "\n".join(counted(build(root, "counting", "--ghc-flag=-fhpc")) if which == "work" else report_of(which, root)) + "\n"
            recorded = HERE / "ca38k" / f"{which}.txt"
            if command == "record":
                recorded.write_text(report)
            elif report != recorded.read_text():
                fail(f"this isn't what {recorded.name} says: {report}")
            print(f"ca38k {which}: ok")
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name), "plain"), int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
