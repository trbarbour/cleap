#!/usr/bin/env python3
"""Step CA37K: CA36K's client with a memory of the choices that were used (doc/reports/REPORT-CA37K.md). Run by hand; the study's check covers
agda/clients/CA37K and agda/test/refused/CA37K.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37k/run.py check'                 the replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37k/run.py record'                the same, but write agda/ca37k/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37k/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine

The requests are explained in agda/clients/CA37K/Program.agda. The model of a ledger, with its plan and its greedy choice, is CA36K's. The memory in it is
new: the set of names that a look uses for each block. Three ways are compared for the same moves. "alone" is CA36K's client. "number" has a
look after each move too, and keeps only the best number. "memory" keeps the names as well.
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
from itertools import combinations, pairwise
from math import comb
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca37k" / "recorded.txt"
type Members = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37k: {message}")


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[object, ...]: ...


class Load(Protocol):
    name: str
    family: Family
    union: int


class Truth(Protocol):
    family: Family
    images: tuple[frozenset[Members], ...]
    union: int


class Seen(Protocol):
    low: int
    high: int
    drawn: int
    returned: int


class Offer(Protocol):
    triples: tuple[Members, ...]


class Solves(Protocol):
    many: int
    by: str


type Move = Offer | Solves


class Chosen(Protocol):
    member: int
    saved: int


class Told(Protocol):
    low: int
    high: int
    plan: tuple[Chosen, ...]


class Model(Protocol):
    sizes: tuple[int, ...]
    low: dict[tuple[int, int], int]
    def learn(self, members: Members, by_queue: bool) -> None: ...
    def possible(self, a: int, b: int, x: int) -> int: ...
    def plan(self) -> tuple[list[int], dict[int, int]]: ...
    def together(self, near: Sequence[int], x: int) -> Members: ...
    def told(self) -> Told: ...


class Answer(Protocol):
    looks: tuple[Seen, ...]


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
_step = landed("ca36k")
_blocks = landed("ca36r")
offer: Final[Callable[[tuple[Members, ...]], Offer]] = _step.Offer
solves: Final[Callable[[int, str], Solves]] = _step.Solves
is_offer: Final[Callable[[Move], bool]] = lambda m: isinstance(m, _step.Offer)
new_model: Final[Callable[[Truth, str], Model]] = _step.Model
truth: Final[Callable[[Family], Truth]] = _step.truth
request: Final[Callable[[str, Family, int, str, Sequence[Move]], str]] = _step.request
old_answer: Final[Callable[[str, int], Answer]] = _step.answer
one_seen: Final[Callable[[Iterator[int]], Seen]] = _step.one_seen
pays: Final[Callable[[Program, list[str]], list[str]]] = _step.pays
in_groups: Final[Callable[[int, int], tuple[Solves, ...]]] = _step.in_groups
all_triples: Final[Callable[[int, random.Random], tuple[Members, ...]]] = _step.all_triples
small: Final[Callable[[random.Random], Iterator[Family]]] = _step.small
earlier_loads: Final[Callable[[], Iterator[tuple[Load, tuple[Move, ...], str]]]] = _step.loads
timed: Final[Callable[..., Sample]] = _step.timed
spread: Final[Callable[[list[float]], str]] = _step.spread
new_program: Final[Callable[[Path, Path], Program]] = _step.new_program
LIMIT: Final[float] = _step.LIMIT
HEAP: Final[str] = _step.HEAP
held_out: Final[Callable[[random.Random, int], Iterator[object]]] = _blocks.held_out
new_block: Final[Callable[[int, Members, tuple[object, ...]], object]] = _blocks.new_block
new_family: Final[Callable[[int, tuple[object, ...]], Family]] = _blocks.new_family
fixed: Final[Callable[[int, int], object]] = _blocks.fixed
related: Final[Callable[[bool, int, int], object]] = _blocks.related


def amount(move: Move) -> int:
    """How many solves a move may pay"""
    return 0 if is_offer(move) else int(move.many)  # type: ignore[union-attr]


def everything(family: Family) -> int:
    return comb(len(family.blocks), 2) + comb(len(family.blocks), 3)


# ---------------------------------------------------------------------------------------------------------------------
# What is printed

@dataclass(frozen=True)
class Reading:
    """After one move: the limits, what is left over, the client's own state, and who is noted for each block of the plan"""
    low: int
    high: int
    left: int
    client: Seen
    noted: tuple[tuple[int, frozenset[int]], ...]


@dataclass(frozen=True)
class History:
    readings: tuple[Reading, ...]
    paid: tuple[Members, ...]


def history(line: str, moves: int, blocks: int) -> History:
    numbers = iter([int(n) for n in line.split()])

    def names() -> frozenset[int]:
        return frozenset([next(numbers) for _ in range(next(numbers))])

    readings = tuple(Reading(next(numbers), next(numbers), next(numbers), one_seen(numbers), tuple((next(numbers), names()) for _ in range(blocks))) for _ in range(moves + 1))
    paid = tuple(tuple(next(numbers) for _ in range(2 + next(numbers))) for _ in range(next(numbers)))
    next(numbers)
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return History(readings, paid)


# ---------------------------------------------------------------------------------------------------------------------
# The model

@dataclass
class Memory:
    model: Model
    names: dict[int, frozenset[int]] = field(default_factory=dict)

    def gain(self, taken: Sequence[int], x: int) -> int:
        return max(0, sum(self.model.low[a, x] for a in taken) - sum(self.model.possible(a, b, x) for a, b in combinations(taken, 2)))

    def look(self) -> int:
        """The upper limit with the better choice for each block. That one is noted."""
        order, _ = self.model.plan()
        off = 0
        for place, x in enumerate(order):
            near = [a for a in reversed(order[:place]) if self.model.low[a, x]]
            old, new = [a for a in near if a in self.names.get(x, ())], self.model.together(near, x)
            used = old if self.gain(new, x) <= self.gain(old, x) else new
            self.names[x] = frozenset(used)
            off += max([self.gain(used, x), *(self.gain([a], x) for a in near), *(self.gain(p, x) for p in combinations(near, 2))])
        return sum(self.model.sizes) - off


def followed(of: Truth, moves: Sequence[Move], keeps: bool, got: History, alone: Answer, seen: Counter[str]) -> None:
    """Each look of a history, beside the client alone with the same moves"""
    memory, paid = Memory(new_model(of, "if-gaining")), iter(got.paid)
    start = got.readings[0]
    low, high, before = start.client.low, start.client.high, -1

    def wrong(what: str) -> NoReturn:
        fail(f"{request('m' if keeps else 'n', of.family, 1, 'if-gaining', moves)}: {what}: {got}")

    def look(now: Reading, pairs: bool) -> tuple[int, int]:
        nonlocal before
        if not keeps:
            memory.names.clear()
        upper, told = memory.look(), memory.model.told()
        if keeps and upper > told.high:
            wrong("the memory is worse than the new choice")
        if keeps and before >= 0:
            kind = "with a new pair" if pairs else "without a new pair"
            seen[f"looks {kind}"] += 1
            seen[f"looks {kind} at which the memory alone is wider than before"] += upper > before
            seen[f"looks {kind} at which the client's ledger alone is wider than before"] += told.high > before
        before = upper
        return max(low, now.client.low, told.low), min(high, now.client.high, upper)

    low, high = look(start, True)
    for k, (move, (old, new)) in enumerate(zip(moves, pairwise(got.readings), strict=True)):
        if old.low == old.high:                                     # the limits met: nothing is done any more
            if new.client != old.client or new.left != old.left + amount(move):
                wrong(f"something happens after the limits met, move {k}")
        else:
            if new.client != alone.looks[k + 1] or new.left:
                wrong(f"the client isn't CA36K's after move {k}: {alone.looks[k + 1]}")
            if not is_offer(move):
                news = [next(paid) for _ in range(amount(move) - (new.client.returned - old.client.returned))]
                for q in news:
                    memory.model.learn(q, move.by != "client")  # type: ignore[union-attr]
                low, high = look(new, any(len(q) == 2 for q in news))
        if (new.low, new.high) != (low, high) or not low <= of.union <= high:
            wrong(f"the model says {low}-{high} after move {k}, and the number is {of.union}")
        if keeps and old.low != old.high and not is_offer(move) and dict(new.noted) != memory.names:
            wrong(f"the model notes {memory.names} after move {k}")
    if list(paid) or len({frozenset(q) for q in got.paid}) != len(got.paid):
        wrong("something is paid twice or outside a move")


# ---------------------------------------------------------------------------------------------------------------------
# Compared

COLUMNS: Final = ("both", "alone: number found", "number: found", "memory: found", "memory narrower than number", "by how much in all", "wider", "number narrower than alone", "alone pays", "number pays", "memory pays")


def larger(draw: random.Random, many: int, blocks: int, width: int) -> Iterator[Family]:
    """Blocks with one to three conditions chosen by chance, each of which shows something"""
    for _ in range(many):
        found = list[object]()
        while len(found) < blocks:
            says = tuple(fixed(draw.randrange(width), draw.randrange(2)) if draw.random() < .3 else related(draw.random() < .5, *draw.sample(range(width), 2)) for _ in range(draw.choice((1, 1, 2, 2, 3))))
            one = new_block(width, tuple(range(width)), says)
            if one.tuples():  # type: ignore[attr-defined]
                found.append(one)
        yield new_family(width, tuple(found))


type Schedule = Callable[[Family, random.Random], tuple[Move, ...]]


def client_only(every: int) -> Schedule:
    return lambda f, _: tuple(solves(min(every, everything(f) - k), "client") for k in range(0, everything(f), every))


def with_queue(every: int) -> Schedule:
    """The client pays the pairs in one move, then the queue pays all triples in groups"""
    return lambda f, draw: (offer(all_triples(len(f.blocks), draw)), solves(comb(len(f.blocks), 2), "client"), *in_groups(comb(len(f.blocks), 3), every), solves(everything(f), "client"))


def any_moves(f: Family, draw: random.Random) -> tuple[Move, ...]:
    triples = all_triples(len(f.blocks), draw)
    moves = [offer(tuple(draw.choices(triples, k=draw.randrange(6)))) if triples and draw.random() < .4 else solves(draw.randrange(everything(f) // 3 + 2), draw.choice(("client", "queue", "group"))) for _ in range(draw.randrange(2, 10))]
    return (*moves, solves(everything(f) + 1, "client"))


SCHEDULES: Final[tuple[tuple[str, Schedule], ...]] = (
    ("the client pays one at a time", client_only(1)), ("the client, 4 at a time", client_only(4)), ("pairs, then the queue one at a time", with_queue(1)),
    ("pairs, then the queue in groups of 4", with_queue(4)), ("pairs, then the queue in one group", with_queue(0)), ("moves of any kind", any_moves))


def compared(program: Program) -> list[str]:
    draw = random.Random(3711)
    some = list(small(random.Random(3712)))
    draw.shuffle(some)
    families = (("up to 6 blocks", some[:1000]), ("held out: 5 to 9 blocks", [of.family for of in held_out(random.Random(3713), 500)]),  # type: ignore[attr-defined]
                ("held out: 9 blocks of 5 bits", list(larger(random.Random(3714), 200, 9, 5))), ("held out: 12 blocks of 6 bits", list(larger(random.Random(3715), 60, 12, 6))))
    seen = Counter[str]()
    lines = ["the client looks after each of its solves. alone: CA36K's client. number: a look after each move too, and the best number is kept. memory: the names are kept too",
             "both: families. by how much: rows, for all these families. found: the limits meet at the number. pays: solves of pairs and triples until then, or until nothing is left to ask",
             " | ".join(["families", "moves", *COLUMNS])]
    for title, given in families:
        truths = [truth(f) for f in given]
        for name, schedule in SCHEDULES:
            moves = [schedule(f, draw) for f in given]
            ask = [[request(way, f, 1, "if-gaining", ms) for f, ms in zip(given, moves, strict=True)] for way in "pnm"]
            got = pays(program, [r for rs in ask for r in rs])
            total = Counter[str]()
            for k, (of, ms) in enumerate(zip(truths, moves, strict=True)):
                alone = old_answer(got[k], len(ms))
                number, memory = (history(got[k + shift * len(given)], len(ms), len(of.images)) for shift in (1, 2))
                followed(of, ms, False, number, alone, seen)
                followed(of, ms, True, memory, alone, seen)
                a, b, c = alone.looks[-1], number.readings[-1], memory.readings[-1]
                given_in = sum(map(amount, ms))
                for column, more in zip(COLUMNS, (1, a.low == a.high, b.low == b.high, c.low == c.high, c.high - c.low < b.high - b.low, max(0, b.high - b.low - c.high + c.low), c.high - c.low > b.high - b.low, b.high - b.low < a.high - a.low,
                                                    given_in - a.returned, len(number.paid), len(memory.paid)), strict=True):
                    total[column] += more
            lines.append(" | ".join([title, name, *(str(total[c]) for c in COLUMNS)]))
    if seen["looks without a new pair at which the memory alone is wider than before"] or not all(n for name, n in seen.items() if "with a new pair" in name):
        fail(f"not as proved, or the cases are too weak: {seen}")
    wrong = [w + r[1:] for r in _step.MALFORMED[:-1] for w in "mnMN"]
    if refused := [r for r in program.ask(wrong, program.path.parent / "wrong.tix") if r != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, *(f"{name}: {n}" for name, n in sorted(seen.items())), f"refused: {len(wrong)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones

WAYS: Final = (("alone", "e"), ("number", "N"), ("memory", "M"))


def loads() -> Iterator[tuple[str, int, Family, int, tuple[Move, ...], str]]:
    """CA36K's requests whose limits don't meet after the pairs, and one family of 24 blocks by chance"""
    chance = next(larger(random.Random(3716), 1, 24, 8))
    rng = random.Random(3717)
    triples = all_triples(24, rng)[:1000]
    for item, moves, title in earlier_loads():
        if item.name in ("14 + 13 + 13 planes", "40 lines in five directions", "10 blocks with one bit each") and title in ("the queue in groups of 4", "the queue in one group"):
            yield item.name, item.union, item.family, len(item.family.blocks) - 1, moves, title
    for every, title in ((4, "the queue in groups of 4"), (100, "the queue in groups of 100"), (0, "the queue in one group")):
        yield "24 blocks by chance", truth(chance).union, chance, 23, (offer(triples), solves(comb(24, 2), "client"), *in_groups(len(triples), every), solves(everything(chance), "client")), title


def ending(name: str, union: int, way: str, line: str) -> tuple[int, int, Seen, int]:
    numbers = iter([int(n) for n in line.split()])
    if way == "alone":
        client = one_seen(numbers)
        low, high, left = client.low, client.high, 0
    else:
        low, high, left = next(numbers), next(numbers), next(numbers)
        client = one_seen(numbers)
    next(numbers)
    if list(numbers) or not low <= union <= high:
        fail(f"{name}, {way}: {line}; the number is {union}")
    return low, high, client, left


def counted(program: Program) -> list[str]:
    lines = ["what one request does. The client looks after as many solves as there are further blocks. cells: read in the ledger. gains: of a choice, worked out. entries: names in the notes that a look writes",
             "request | the number | moves | way | limits | paid | cells | possible | gains | entries"]
    for name, union, family, period, moves, title in loads():
        for way, letter in WAYS:
            line, ticks = program.work(request(letter, family, period, "if-gaining", moves))
            low, high, client, left = ending(name, union, way, line)
            many = program.functions(ticks, "CA32D.Many")
            lines.append(" | ".join(map(str, [name, union, title, way, f"{low}-{high}", sum(map(amount, moves)) - client.returned - left, program.functions(ticks, "CA30R.Ledger")["look"],
                                              program.functions(ticks, "CA31D.Two")["possible"], many["gain"], program.functions(ticks, "CA37K.Recall")["noted"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    jobs: list[tuple[str, str, str, list[str], list[str]]] = [("start and stop", "-", "-", [], [])]
    for name, union, family, period, moves, title in loads():
        for way, letter in WAYS:
            asked = request(letter, family, period, "if-gaining", moves)
            line = subprocess.run([str(program)], input=asked, capture_output=True, text=True, check=True, timeout=LIMIT).stdout.strip()
            ending(name, union, way, line)
            jobs.append((name, title, way, [asked], [line]))
    taken: dict[tuple[str, str, str], list[Sample]] = {(name, title, way): [] for name, title, way, _, _ in jobs}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "moves", "way", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):                   # the first one is a warm-up
            for name, title, way, lines, want in random.Random(turn).sample(jobs, len(jobs)):
                sample = timed(program, lines, want)
                if turn:
                    taken[name, title, way].append(sample)
                    table.writerow([turn, name, title, way, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"a whole process for one request, reading and printing included; one warm-up, then {rounds} rounds in mixed order; none was stopped by the limits of {LIMIT:.0f} s and {HEAP}")
    print("live: the most that a collection saw in one more run with -G1 -A64k -F0.1")
    print("request | moves | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, title, way, lines, want in jobs:
        runs = taken[name, title, way]
        print(f"{name} | {title} | {way} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {timed(program, lines, want, '-G1', '-A64k', '-F0.1').live:.2f}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca37k"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca37k", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return new_program(root / "out" / "Main", root / "ca37k" / ".hpc")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = build(Path(name), "-fhpc")
                report = "\n".join([*compared(program), "", *counted(program)]) + "\n"
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says: {report}")
            print("ca37k: ok")
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name), "-rtsopts").path, int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
