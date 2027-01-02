#!/usr/bin/env python3
"""Step CA38R: CA38K's two best ways to come to a direct count, with the cap 2^j and without it, at the same total credit, compiled (doc/reports/REPORT-CA38R.md).
Run by hand; the study's check covers agda/clients/CA38R and agda/test/refused/CA38R.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38r/run.py check'                 every way and credit for each family, against agda/ca38r/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38r/run.py record'                the same, but write it
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38r/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine

The requests are explained in agda/clients/CA38R/Program.agda. The families are CA38K's: the 3,000 from before, and its seven classes of 300. The account knows the
rows that each block shows. Direct counting is followed by CA37G's model, which says for each solve of which blocks it is. So the solves that the client had paid for
before are counted one by one. The newest block is 0.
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
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from dataclasses import dataclass, replace
from importlib.util import module_from_spec, spec_from_file_location
from multiprocessing import get_context
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca38r" / "recorded.txt"
type Members = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38r: {message}")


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
    before: tuple[Members, ...]
    paid: tuple[Members, ...]


class Region(Protocol):
    everyone: Members


class Told(Protocol):
    low: int
    high: int
    direct: bool
    paid: int
    empty: int
    regions: tuple[Region, ...]
    count: Reply
    @property
    def known(self) -> bool: ...


class Program(Protocol):
    path: Path
    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Sample(Protocol):
    elapsed: float
    allocated: float
    live: float


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
_first = landed("ca38k")
known: Final[Callable[[], Iterator[tuple[str, list[Account]]]]] = _first.known
classes: Final[Callable[[], Iterator[tuple[str, list[Account]]]]] = _first.fresh
loads: Final[Callable[[], Iterator[tuple[str, Account]]]] = _first.loads
right: Final[Callable[[Account, Told, str], None]] = _first.right
read: Final[Callable[[Account, str], Told]] = _first.read
shape: Final[Callable[[Told], tuple[object, ...]]] = _first.shape
followed: Final[Callable[[Told, Sequence[int]], tuple[Told, list[Members]]]] = _first.followed
new_program: Final[Callable[[Path, Path], Program]] = _first.new_program
timed: Final[Callable[..., Sample]] = _first.timed
spread: Final[Callable[[list[float]], str]] = _first.spread


# ---------------------------------------------------------------------------------------------------------------------
# What is asked

ENOUGH: Final = 10 ** 6
CREDITS: Final = (10, 20, 40, 80, ENOUGH)


@dataclass(frozen=True)
class Way:
    name: str
    letter: str
    cap: bool = False

    @property
    def title(self) -> str:
        return f"{self.name}, with the cap" if self.cap else self.name


AT_ONCE: Final = Way("direct at once", "S")
CLIENT_FIRST: Final = Way("client first, then direct by region", "A")
PLAIN: Final = (AT_ONCE, CLIENT_FIRST)
WAYS: Final = tuple(replace(way, cap=cap) for way in PLAIN for cap in (False, True))


def request(way: Way, family: Family, credit: int, short: bool = False) -> str:
    letter = way.letter.lower() if short else way.letter
    return " ".join(map(str, (letter, int(way.cap), credit, 0, 0, 0, 0, family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers()))))


def named_by_client(got: Told) -> list[Members]:
    return [tuple(sorted(m)) for m in (*got.count.before, *got.count.paid)]


def spent(got: Told) -> int:
    return len(named_by_client(got)) + got.paid


# ---------------------------------------------------------------------------------------------------------------------
# Compared

COLUMNS: Final = ("number known", "width", "solves", "by the client", "direct", "direct, and nothing is shared", "pairs paid again", "triples paid again", "different choices")
BESIDE: Final = ("fewer solves", "solves saved", "more numbers", "narrower", "wider")
type Table = dict[tuple[Way, int], Counter[str]]


def compared_part(path: Path, ofs: list[Account]) -> tuple[Table, list[bool]]:
    """Each reply against the account, and all direct counting against the model"""
    program = new_program(path, path.parent / "part.hpc")
    counts = path.parent / "none.tix"
    plans = [(way, credit) for way in WAYS for credit in CREDITS]
    got = iter(program.ask([request(way, of.family, credit) for of in ofs for way, credit in plans], counts))
    replies = [{plan: read(of, next(got)) for plan in plans} for of in ofs]
    # The same client, and no credit for direct counting. What the client paid is its whole credit.
    starts = iter(program.ask([request(way, of.family, len(named_by_client(said[way, c]))) for of, said in zip(ofs, replies, strict=True) for way, c in plans], counts))
    short = iter(program.ask([request(way, of.family, credit, short=True) for of in ofs for way, credit in plans], counts))
    table: Table = {plan: Counter[str]() for plan in plans}
    is_open = list[bool]()
    for of, said in zip(ofs, replies, strict=True):
        for (way, credit), r in said.items():
            what = f"{way.title}, {request(way, of.family, credit)}"
            right(of, r, what)
            client = named_by_client(r)
            if spent(r) > credit:
                fail(f"{what}: {spent(r)} solves")
            if way.cap and r.high > 2 ** of.family.positions:
                fail(f"{what}: the limits are above the cap: {r}")
            if list(map(int, next(short).split())) != [r.low, r.high, spent(r)]:
                fail(f"{what}: the short reply is another one")
            start = read(of, next(starts))
            want, solved = followed(start, (credit - len(client),))
            if start.paid or named_by_client(start) != client or shape(r) != shape(want):
                fail(f"{what}: {r}, and the model says {want}")
            direct = {tuple(sorted(m)) for m in solved}
            if len(direct) != len(solved) or len(solved) != r.paid or len(set(client)) != len(client):
                fail(f"{what}: some blocks are paid for twice in one phase: {solved}, {client}")
            if r.empty != sum(not of.shared(m) for m in direct):
                fail(f"{what}: the empty ones are wrong")
            if credit == ENOUGH and not r.known:
                fail(f"{what}: the number isn't known")
            again = direct & set(client)
            twice = Counter(map(len, again))
            if set(twice) - {2, 3}:
                fail(f"{what}: the client paid for more than a triple: {again}")
            for name, amount in zip(("families", *COLUMNS), (1, r.known, r.high - r.low, spent(r), len(client), r.paid, r.empty, twice[2], twice[3], len(direct | set(client))), strict=True):
                table[way, credit][name] += amount
        for way in PLAIN:
            for credit in CREDITS:
                a, b = said[way, credit], said[replace(way, cap=True), credit]
                if spent(b) > spent(a) or named_by_client(a) != named_by_client(b):
                    fail(f"{way.name}: the cap costs something: {request(way, of.family, credit)}")
                within = a.low <= b.low and b.high <= a.high
                for name, amount in zip(BESIDE, (spent(b) < spent(a), spent(a) - spent(b), b.known - a.known, within and b.high - b.low < a.high - a.low, not within), strict=True):
                    table[replace(way, cap=True), credit][name] += amount
        is_open.append(said[CLIENT_FIRST, ENOUGH].paid > 0)
    return table, is_open


def rows(title: str, ofs: list[Account], table: Table) -> list[str]:
    sizes = [len(of.everyone) for of in ofs]
    full = sum(of.union == 2 ** of.family.positions for of in ofs)
    lines = ["", f"{title}: {len(ofs)} families of {min(sizes)} to {max(sizes)} blocks, {sum(sizes)} in all; {full} unions have all 2^j rows", " | ".join(["credit", "way", *COLUMNS, *(f"cap: {b}" for b in BESIDE)])]
    for credit in CREDITS:
        for way in WAYS:
            c = table[way, credit]
            lines.append(" | ".join([str(credit) if credit != ENOUGH else "enough", way.title, *(f"{c[n] / c['families']:.2f}" if n == "width" else str(c[n]) for n in COLUMNS), *(str(c[b]) if way.cap else "-" for b in BESIDE)]))
    return lines


PARTS: Final = 12
_ofs: list[Account] = []


def _part(path: Path, k: int) -> tuple[Table, list[bool]]:
    return compared_part(path, _ofs[k::PARTS])


def joined(program: Program, ofs: list[Account]) -> tuple[Table, list[Account]]:
    """In parts at the same time. And the families for which the client alone isn't enough"""
    global _ofs
    _ofs = ofs
    with ProcessPoolExecutor(4, get_context("fork")) as pool:      # the accounts aren't sent, only their places
        parts = list(pool.map(_part, [program.path] * PARTS, range(PARTS)))
    table = {plan: sum((t[plan] for t, _ in parts), Counter[str]()) for plan in parts[0][0]}
    return table, [of for k in range(PARTS) for of, o in zip(ofs[k::PARTS], parts[k][1], strict=True) if o]


def compared(program: Program) -> list[str]:
    lines = ["each reply is checked against the rows, and all direct counting is what CA37G's model says: the limits, the solves and the empty ones. No choice of blocks is paid for twice in one phase",
             "width: the mean, highest less lowest. Solves are for two blocks or more. paid again: by direct counting, after the client paid for the same blocks",
             "cap: beside the same way without it, at the same credit. saved: solves. narrower, wider: families whose limits lie within those without the cap, or not"]
    for k, (title, ofs) in enumerate((*known(), *classes())):
        table, rest = joined(program, ofs)
        lines += rows(title, ofs, table)
        if k == 0:
            lines += rows("of these, those that the client alone can't finish", rest, joined(program, rest)[0])
    wrong = ["S", "S 0", "S 0 5", "S 2 5 0 0 0 0 1 1 1 0 0", "S 0 5 0 0 0 1 5 1 1 1 0 0", "Z 0 5 0 0 0 0 1 1 1 0 0", "S 1 5 0 0 0 0 1 1 1 0 0 7"]
    if refused := [r for r in program.ask(wrong, program.path.parent / "wrong.tix") if r != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, "", f"refused: {len(wrong)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# One request each

def single() -> Iterator[tuple[str, Account]]:
    """CA38K's requests, and family 311, for which CA38D made the cap"""
    yield "family 311", [of for _, ofs in known() for of in ofs[:311]][-1]
    yield from loads()


def counted(program: Program) -> list[str]:
    lines = ["what one request does with enough credit. all solved: each time that the conditions of a block, or of some together, are solved, so single blocks count here too. conditions: how many the solver takes in",
             "request | blocks | the number | way | by the client | direct | all solved | joins | conditions | caps | doublings"]
    for name, of in single():
        if len(of.everyone) == 15:                       # too much for the program that counts
            continue
        for way in WAYS:
            line, ticks = program.work(request(way, of.family, ENOUGH))
            got = read(of, line)
            if not got.known or got.low != of.union:
                fail(f"{name}, {way.title}: {got}, and the number is {of.union}")
            cap = program.functions(ticks, "CA38D.Cap")
            work = [program.functions(ticks, module)[f] for module, f in (("CA13H.Store", "solve"), ("CA27F.Union", "joint"), ("CA13H.Store", "tell"))]
            if cap.get("below", 0) != way.cap:
                fail(f"{name}, {way.title}: the cap is made {cap.get('below', 0)} times")
            lines.append(" | ".join(map(str, [name, len(of.everyone), of.union, way.title, len(named_by_client(got)), got.paid, *work, cap.get("below", 0), max(0, cap.get("doubled", 0) - cap.get("below", 0))])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

LIMIT: Final = 10.0                     # seconds for one process
SOME: Final = 100
REPEATED: Final = 5


@dataclass(frozen=True)
class Job:
    name: str
    credit: int
    way: Way | None
    lines: tuple[str, ...]


def ran(program: Path, job: Job) -> list[str] | None:
    """None if it was stopped"""
    try:
        return subprocess.run([str(program)], input="\n".join(job.lines), capture_output=True, text=True, timeout=LIMIT, check=True).stdout.splitlines()
    except subprocess.TimeoutExpired:
        return None


def jobs() -> Iterator[tuple[Job, list[Account]]]:
    yield Job("start and stop", 0, None, ()), []
    for name, ofs in (*known(), *classes()):
        for credit in (40, ENOUGH):
            for way in WAYS:
                yield Job(f"{name}, the first {SOME}", credit, way, tuple(request(way, of.family, credit, short=True) for of in ofs[:SOME])), ofs[:SOME]
    for name, of in single():
        for way in WAYS:
            yield Job(name, ENOUGH, way, (request(way, of.family, ENOUGH, short=True),) * REPEATED), [of] * REPEATED


def measured(program: Program, rounds: int, raw: Path) -> None:
    known_numbers, expected, kept = dict[Job, int](), dict[Job, list[str]](), list[Job]()
    everything = []
    for job, ofs in jobs():                              # this is the warm-up too
        everything.append(job)
        if (lines := ran(program.path, job)) is None:
            continue
        said = [tuple(map(int, line.split())) for line in lines]
        for of, (low, high, paid) in zip(ofs, said, strict=True):
            if not low <= of.union <= high or paid > job.credit:
                fail(f"{job.name}, {job.way}: {low} to {high} with {paid}, and the number is {of.union}")
        known_numbers[job] = sum(low == high for low, high, _ in said)
        expected[job] = lines
        kept.append(job)
    taken: dict[Job, list[Sample]] = {job: [] for job in kept}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "credit", "way", "elapsed ms", "allocated MB"])
        for turn in range(1, rounds + 1):
            for job in random.Random(turn).sample(kept, len(kept)):
                sample = timed(program.path, list(job.lines), expected[job])
                taken[job].append(sample)
                table.writerow([turn, job.name, job.credit, job.way.title if job.way else "-", f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"a whole process, reading and printing included, for {SOME} families or the same request {REPEATED} times; one warm-up, then {rounds} rounds in mixed order")
    print(f"a process is stopped after {LIMIT:.0f} s. What was stopped in the warm-up isn't measured: its time is only known to be more than that")
    print("live: the most that a collection saw in one more run with -G1 -A64k -F0.1")
    print("request | credit | way | numbers known | elapsed ms: median (range) | allocated MB | live MB")
    for job in everything:
        start = f"{job.name} | {'enough' if job.credit == ENOUGH else job.credit} | {job.way.title if job.way else '-'}"
        if job not in taken:
            print(f"{start} | - | more than {1000 * LIMIT:.0f}, stopped | - | -")
            continue
        runs = taken[job]
        live = timed(program.path, list(job.lines), expected[job], "-G1", "-A64k", "-F0.1").live
        print(f"{start} | {known_numbers[job]} of {len(job.lines)} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live:.2f}")


def build(root: Path, name: str, *flags: str) -> Program:
    """More than one program may come from the same sources. Then they are checked once."""
    if not (root / "src").exists():
        for part in ("src", "clients", "ca38r"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *flags, "Main.agda"], cwd=root / "ca38r", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return new_program(root / name / "Main", root / "ca38r" / ".hpc")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            # The program that counts its calls is slow, so a plain one is compared.
            with tempfile.TemporaryDirectory() as name:
                root = Path(name)
                plain = build(root, "plain")
                with ThreadPoolExecutor(1) as pool:
                    counting = pool.submit(build, root, "counting", "--ghc-flag=-fhpc")
                    report = "\n".join([*compared(plain), "", *counted(counting.result())]) + "\n"
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says: {report}")
            print("ca38r: ok")
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name), "plain"), int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
