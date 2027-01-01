#!/usr/bin/env python3
"""Step CA37G: a direct count with a budget, compiled (doc/reports/REPORT-CA37G.md). Run by hand; the study's check covers agda/clients/CA37G and
agda/test/refused/CA37G.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37g/run.py check'                 the replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37g/run.py record'                the same, but write agda/ca37g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37g/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine

The requests are explained in agda/clients/CA37G/Program.agda. The model knows the rows that the blocks show, or for large blocks the classes of their
names, by CA36R's account. It keeps a stack of open unions, and each solve is of a set of members. So it also sees whether a set is solved twice. The
newest block is 0.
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
from dataclasses import dataclass, field
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca37g" / "recorded.txt"
type Members = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37g: {message}")


class Block(Protocol):
    @property
    def names(self) -> int: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...


class Account(Protocol):
    family: Family
    everyone: range
    shared: Callable[[Members], int]
    nonempty: list[Members]
    union: int


class Load(Protocol):
    name: str
    family: Family


class Program(Protocol):
    path: Path
    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Reply(Protocol):
    low: int
    high: int
    stand: str
    before: tuple[Members, ...]
    paid: tuple[Members, ...]
    fours: tuple[object, ...]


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
_step = landed("ca36r")
new_account: Final[Callable[[Family, bool], Account]] = _step.Account
held_out: Final[Callable[[random.Random, int], Iterator[Account]]] = _step.held_out
small: Final[Callable[[random.Random], Iterator[Family]]] = _step.small
read_reply: Final[Callable[[str], Reply]] = _step.reply
asked_all: Final[Callable[[Program, Sequence[str]], list[str]]] = _step.asked_all
new_block: Final[Callable[[int, Members, tuple[object, ...]], Block]] = _step.new_block
new_family: Final[Callable[[int, tuple[Block, ...]], Family]] = _step.new_family
fixed: Final[Callable[[int, int], object]] = _step.fixed
related: Final[Callable[[bool, int, int], object]] = _step.related
planes: Final[Callable[[int], Family]] = _step.planes
earlier_loads: Final[Callable[[], Iterator[Load]]] = _step.loads
new_program: Final[Callable[[Path, Path], Program]] = _step.new_program
spread: Final[Callable[[list[float]], str]] = _step.spread
timed: Final[Callable[..., Sample]] = _step.timed


# ---------------------------------------------------------------------------------------------------------------------
# What is asked

PLENTY: Final = 100_000                                    # more than any request here can use


def request(way: str, family: Family, turns: Sequence[int], credit: int = 0) -> str:
    given = (0, 0, credit, len(turns), *(n for g in turns for n in (g, PLENTY)))
    return " ".join([way, *map(str, (*given, family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers())))])  # type: ignore[attr-defined]


# ---------------------------------------------------------------------------------------------------------------------
# The model

@dataclass
class Frame:
    """An open union: what the members before the first one brought, the first one, those that it still has to be solved with, those that share something
    with it, and the others"""
    brought: int
    first: Members
    todo: list[Members]
    found: list[Members]
    others: list[Members]


@dataclass
class Model:
    of: Account
    stack: list[Frame] = field(default_factory=list)
    number: int | None = None
    paid: list[Members] = field(default_factory=list)
    empty: int = 0
    members: list[Members] = field(init=False)

    def __post_init__(self) -> None:
        self.members = [(m,) for m in self.of.everyone if self.of.shared((m,))]
        self.low, self.high = 0, sum(map(self.of.shared, self.members))
        self.opened(0, self.members)
        self.look()

    def opened(self, brought: int, members: list[Members]) -> None:
        """A union is wanted. Without a solve it is known only if it has one member or none, and then the unions around it go on."""
        if len(members) > 1:
            self.stack.append(Frame(brought, members[0], members[1:], [], members[1:]))
        else:
            self.known(brought + sum(map(self.of.shared, members)))

    def known(self, number: int) -> None:
        if not self.stack:
            self.number = number
            return
        around = self.stack.pop()
        assert not around.todo
        self.opened(around.brought + self.of.shared(around.first) - number, around.others)

    def solve(self) -> None:
        frame = self.stack[-1]
        both = tuple(sorted({*frame.first, *frame.todo.pop(0)}))
        self.paid.append(both)
        number = self.of.shared(both)
        if number == self.of.shared(frame.first):
            self.stack.pop()
            self.opened(frame.brought, frame.others)
            return
        if number:
            frame.found.insert(0, both)
        else:
            self.empty += 1
        if not frame.todo:
            self.opened(0, frame.found)

    def look(self) -> None:
        """From the innermost union outwards"""
        low, high = (self.number, self.number) if self.number is not None else (0, 0)
        for depth, f in enumerate(reversed(self.stack)):
            own, others = self.of.shared(f.first), [self.of.shared(m) for m in f.others]
            most_shared = max(map(self.of.shared, f.found), default=0) if depth == 0 else low
            least_brought = 0 if depth == 0 else max(0, own - high)
            low, high = f.brought + max(own, *others, least_brought + max(others)), f.brought + own - most_shared + sum(others)
        self.low, self.high = max(self.low, low), min(self.high, high)

    def turn(self, budget: int) -> None:
        if self.low < self.high:
            while budget and self.number is None:
                self.solve()
                budget -= 1
            self.look()

    def told(self) -> list[int]:
        return [self.low, self.high, len(self.paid), self.empty]


# ---------------------------------------------------------------------------------------------------------------------
# Compared

COLUMNS: Final = ("families", "blocks", "solves", "that find nothing", "at most", "choices that share something")


def with_more(draw: random.Random, of: Account) -> Account:
    """Some blocks twice or more, and one that shows nothing"""
    blocks = [*of.family.blocks, *(draw.choice(of.family.blocks) for _ in range(draw.randrange(1, 4))), new_block(of.family.positions, tuple(range(of.family.positions)), (fixed(0, 0), fixed(0, 1)))]
    draw.shuffle(blocks)
    return new_account(new_family(of.family.positions, tuple(blocks)), True)


def compared(program: Program) -> list[str]:
    draw = random.Random(3701)
    first = [new_account(f, True) for f in small(random.Random(3702))]
    later = list(held_out(random.Random(3703), 1500))
    lines = ["the model has the same limits, solves and empty solves after each turn, the number at the end, and no choice of members that is solved twice",
             "at most: what `all-choices` allows, all choices of two or more blocks that show something. The last column: the choices of two or more that share something",
             " | ".join(["families of", *COLUMNS])]
    seen = Counter[str]()
    for title, asked in (("CA35F's comparison", first), ("5 to 9 blocks, of which some four share a tuple", later), ("the same, with repeated blocks and an empty one", [with_more(draw, of) for of in later[:500]])):
        turns = [tuple(draw.choice((0, 1, 2, 5, 20)) for _ in range(draw.randrange(1, 7))) for _ in asked]
        got = asked_all(program, [r for of, gs in zip(asked, turns, strict=True) for r in (request("D", of.family, (PLENTY,)), request("U", of.family, (PLENTY,)), request("L", of.family, gs), request("D", of.family, (*gs, PLENTY)))])
        counts = Counter[str]()
        for k, (of, gs) in enumerate(zip(asked, turns, strict=True)):
            whole, unpacked, in_turns, resumed = ([int(n) for n in line.split()] for line in got[4 * k:4 * k + 4])
            at_once, parts = Model(of), Model(of)
            at_once.turn(PLENTY)
            some = len(at_once.members)
            want = [*at_once.told()[:2], int(at_once.number is not None), *at_once.told()[2:], some]
            if whole != want or unpacked != want or not at_once.low == at_once.high == of.union:
                fail(f"{request('D', of.family, (PLENTY,))}: {whole}, {unpacked}, and the model says {want}; the number is {of.union}")
            said = parts.told()
            for g in gs:
                before = parts.told()
                parts.turn(g)
                said += parts.told()
                seen["turns that stop before the end"] += parts.low < parts.high
                seen["turns that make the limits narrower"] += parts.low > before[0] or parts.high < before[1]
                seen["turns whose limits meet before the work is done"] += parts.low == parts.high and parts.number is None
                if not parts.low <= of.union <= parts.high:
                    fail(f"{request('L', of.family, gs)}: the model's limits are wrong")
            if in_turns != said:
                fail(f"{request('L', of.family, gs)}: {in_turns}, and the model says {said}")
            parts.turn(PLENTY)
            if resumed != [*parts.told()[:2], int(parts.number is not None), *parts.told()[2:], some] or parts.low != of.union or len(parts.paid) > len(at_once.paid):
                fail(f"{request('D', of.family, (*gs, PLENTY))}: {resumed}, and the model says {parts.told()}")
            if len(set(at_once.paid)) != len(at_once.paid) or len(set(parts.paid)) != len(parts.paid) or len(at_once.paid) > 2 ** some - 1 - some:
                fail(f"{request('D', of.family, (PLENTY,))}: a choice is solved twice, or there are too many: {at_once.paid}")
            for name, amount in zip(COLUMNS, (1, some, len(at_once.paid), at_once.empty, 2 ** some - 1 - some, sum(len(m) > 1 for m in of.nonempty)), strict=True):
                counts[name] += amount
        lines.append(" | ".join([title, *(str(counts[c]) for c in COLUMNS)]))
    if not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    wrong = ["D", "D 0", "D 0 0 0 0", "D 0 0 0 1 5 1 1 1 0 0", "L 0 0 0 0 1 1 1 0 0 7", "Z 0 0 0 0 1 1 1 0 0"]
    if refused := [r for r in program.ask(wrong, program.path.parent / "wrong.tix") if r != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, *(f"{name}: {n}" for name, n in seen.items()), f"refused: {len(wrong)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones

def same_blocks(many: int) -> Family:
    return new_family(9, (new_block(9, tuple(range(9)), (fixed(0, 0),)),) * many)


def loads() -> Iterator[tuple[str, Family]]:
    for item in earlier_loads():
        if item.name not in ("one ring of four", "4 rings"):
            yield item.name, item.family
    yield "11 blocks that all share something", planes(11)
    yield "9 blocks that are the same", same_blocks(9)
    rings = next(i.family for i in earlier_loads() if i.name == "12 rings")
    yield "12 rings and an empty block", new_family(7, (*rings.blocks, new_block(7, tuple(range(7)), (fixed(0, 0), fixed(0, 1)))))


@dataclass(frozen=True)
class Way:
    name: str
    letter: str
    budget: int = PLENTY


WAYS: Final = (Way("the client", "o"), Way("the client, then CA36R", "F"), Way("the unproved count", "S"), Way("this count", "D"), Way("this count, whole joint blocks", "U"),
               Way("this count, 50 solves", "D", 50), Way("this count, 500 solves", "D", 500))
# The first one takes the unproved count 2.6 s (CA36R's report), too long when each step is counted. The second one is too much for whole joint blocks.
HARD: Final = ("9 blocks that all share something", "11 blocks that all share something")


def requests() -> Iterator[tuple[str, Account, Way, str]]:
    for name, family in loads():
        of = new_account(family, False)
        for way in WAYS:
            if not (way.letter in "SU" and name == HARD[1]):
                yield name, of, way, request(way.letter, family, (way.budget,), PLENTY if way.letter in "oF" else 0)


def ending(name: str, of: Account, way: Way, line: str) -> list[str]:
    """The limits, and how many solves of two or more members, and how many found nothing"""
    if way.letter == "S":
        if line != str(of.union):
            fail(f"{name}, {way.name}: {line}, and the number is {of.union}")
        return [line, "-", "-"]
    if way.letter in "oF":
        got = read_reply(line)
        low, high, solves, empty = got.low, got.high, len(got.before) + len(got.paid) + len(got.fours), "-"
    else:
        low, high, done, solves, none, _ = map(int, line.split())
        empty = str(none)
        model = Model(of)
        model.turn(way.budget)
        if [low, high, solves, none] != model.told() or done != (model.number is not None):
            fail(f"{name}, {way.name}: {line}, and the model says {model.told()}")
    if not low <= of.union <= high:
        fail(f"{name}, {way.name}: {line}, and the number is {of.union}")
    return [str(low) if low == high else f"{low}-{high}", str(solves), empty]


def counted(program: Program) -> list[str]:
    lines = ["what one request does. solves: of two or more members together. nothing: how many of them found nothing. joins: of two blocks. stores: how often conditions are solved. conditions: how many the solver takes in",
             "request | blocks | the number | way | limits | solves | nothing | joins | stores | conditions"]
    for name, of, way, text in requests():
        if way.letter == "S" and name in HARD:
            continue
        line, ticks = program.work(text)
        store = program.functions(ticks, "CA13H.Store")
        lines.append(" | ".join(map(str, [name, len(of.everyone), of.union, way.name, *ending(name, of, way, line), program.functions(ticks, "CA27F.Union")["joint"], store["solve"], store["tell"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

HEAP: Final = "-M2g"                                       # no run may hold more, and `timed` stops one after 60 s


def measured(program: Path, rounds: int, raw: Path) -> None:
    jobs: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for name, of, way, text in requests():
        line = subprocess.run([program, "+RTS", HEAP, "-RTS"], input=f"{text}\n", capture_output=True, text=True, check=True, timeout=60).stdout.strip()
        ending(name, of, way, line)
        jobs.append((name, way.name, [text], [line]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, title): [] for name, title, _, _ in jobs}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):                   # the first one is a warm-up
            for name, title, lines, want in random.Random(turn).sample(jobs, len(jobs)):
                sample = timed(program, lines, want, HEAP)
                if turn:
                    taken[name, title].append(sample)
                    table.writerow([turn, name, title, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"a whole process for one request, reading and printing included; one warm-up, then {rounds} rounds in mixed order; none was stopped by the limits of 60 s and 2 GB")
    print("live: the most that a collection saw in one more run with -G1 -A64k")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, title, lines, want in jobs:
        runs = taken[name, title]
        print(f"{name} | {title} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {timed(program, lines, want, HEAP, '-G1', '-A64k').live:.2f}")


def build(root: Path, *flags: str) -> Program:
    for part in ("src", "clients", "ca37g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *flags, "Main.agda"], cwd=root / "ca37g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return new_program(root / "out" / "Main", root / "ca37g" / ".hpc")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = build(Path(name), "--ghc-flag=-fhpc")
                report = "\n".join([*compared(program), "", *counted(program)]) + "\n"
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says: {report}")
            print("ca37g: ok")
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name)).path, int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
