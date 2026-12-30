#!/usr/bin/env python3
"""Step CA35K: CA34S's client and a queue of triples beside it, one ledger for both. An account of its own keeps a ledger from the rows of the blocks and
follows each turn: it predicts what the queue pays and what it reads in vain, and looks at each question that the client pays. What the program
does is counted and timed (doc/reports/REPORT-CA35K.md). Run by hand; the study's check covers agda/clients/CA35K and agda/test/refused/CA35K only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35k/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35k/run.py record'         the same, but write agda/ca35k/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35k/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. Families, blocks and the reading of counts and times
are those of CA33R's run.py, and graphs and wheels are those of CA34H's. Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from itertools import combinations, pairwise
from math import comb
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca35k" / "recorded.txt"
# One block with one name and no condition, and then the turns. The fourth has a turn that is none, and the sixth names a block that isn't there.
MALFORMED: Final = ("p", "p 0", "p 0 1", "p 0 1 1 1 1 0 0 1 4 1", "p 0 1 1 1 1 0 0 1 0 1 0 0 0", "p 0 1 1 1 1 0 0 1 0 1 0 0 0 1", "p 0 1 1 1 1 0 0 1 2", "p 0 1 1 1 1 0 0 0 5", "q 0 1 1 1 1 0 0 0")

type Row = tuple[int, ...]
type Members = tuple[int, ...]


# What this account uses of the earlier ones, with its types. They are loaded by their paths, so mypy can't see them there.

class Condition(Protocol):
    def numbers(self) -> list[int]: ...


class Block(Protocol):
    @property
    def selected(self) -> tuple[int, ...]: ...
    @property
    def says(self) -> tuple[Condition, ...]: ...
    def numbers(self) -> list[int]: ...
    def tuples(self) -> frozenset[Row]: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...
    def everything(self) -> int: ...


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


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


_client, _graphs = loaded("ca33r"), loaded("ca34h")

small: Callable[[random.Random], Iterator[Family]] = _client.small
client_loads: Callable[[], Iterator[Load]] = _client.loads
like: Callable[[int, frozenset[tuple[int, int]], int], Family] = _graphs.like
graphs: Callable[[random.Random, int], Iterator[tuple[int, frozenset[tuple[int, int]]]]] = _graphs.graphs
wheel: Callable[[int, int], Load] = _graphs.wheel
timed: Callable[..., Sample] = _client.timed
spread: Callable[[list[float]], str] = _client.spread
LIMIT: Final[float] = _client.LIMIT
HEAP: Final[str] = _client.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35k: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What is asked

@dataclass(frozen=True)
class Offer:
    """Groups of four. All their triples go to the queue, or each set of members once."""
    groups: tuple[Members, ...]
    once: bool = False

    def numbers(self) -> list[int]:
        return [int(self.once), len(self.groups), *(n for g in self.groups for n in g)]

    def triples(self) -> list[Members]:
        all_of: list[Members] = [t for a, b, c, e in self.groups for t in ((a, b, c), (a, b, e), (a, c, e), (b, c, e))]
        return first_of_each(all_of) if self.once else all_of


def first_of_each(triples: list[Members]) -> list[Members]:
    kept: dict[frozenset[int], Members] = {}
    for t in triples:
        kept.setdefault(frozenset(t), t)
    return list(kept.values())


@dataclass(frozen=True)
class Solves:
    many: int
    by_queue: bool

    def numbers(self) -> list[int]:
        return [2 + self.by_queue, self.many]


type Turn = Offer | Solves


def request(engine: str, family: Family, period: int, turns: Sequence[Turn], every: bool = True) -> str:
    """every: an answer from the queue is kept under all orders of its members."""
    return " ".join([engine, *map(str, (period, int(every), family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers()), len(turns), *(n for t in turns for n in t.numbers())))])


# ---------------------------------------------------------------------------------------------------------------------
# What is printed

@dataclass(frozen=True)
class Seen:
    low: int
    high: int
    drawn: int
    wasted: int
    returned: int
    counted: int | None     # by the certificate


def one_seen(numbers: Iterator[int]) -> Seen:
    low, high, drawn, wasted, returned = (next(numbers) for _ in range(5))
    counted: int | None = None
    match next(numbers):
        case 0:
            counted = next(numbers)
        case 1:
            for _ in range(4):
                next(numbers)
        case 2 | 3:
            next(numbers)
        case other:
            fail(f"no certificate: {other}")
    return Seen(low, high, drawn, wasted, returned, counted)


@dataclass(frozen=True)
class Answer:
    looks: tuple[Seen, ...]      # after the opening and after each turn
    paid: tuple[Members, ...]    # the earliest first
    queued: int


def answer(line: str, turns: int) -> Answer:
    numbers = iter([int(n) for n in line.split()])
    looks = tuple(one_seen(numbers) for _ in range(turns + 1))
    paid = tuple(tuple(next(numbers) for _ in range(2 + next(numbers))) for _ in range(next(numbers)))
    found = Answer(looks, paid, next(numbers))
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return found


def the_end(line: str) -> tuple[Seen, int]:
    numbers = iter([int(n) for n in line.split()])
    end = one_seen(numbers), next(numbers)
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return end


# ---------------------------------------------------------------------------------------------------------------------
# The account

@dataclass(frozen=True)
class Truth:
    """From the rows of each block. A block's name counts from the newest one."""
    family: Family
    images: tuple[frozenset[Row], ...]
    union: int
    apart: frozenset[frozenset[int]]     # pairs that fix different bits at one position
    four: bool                           # do any four blocks share something in pairs?

    def shared(self, members: Members) -> int:
        return len(frozenset.intersection(*(self.images[m] for m in members)))


def fixes(block: Block) -> list[int | None]:
    """The bit at each position, if a condition says so. The first one counts."""
    says = [c.numbers() for c in reversed(block.says)]
    bits = {name[0]: kind for kind, *name in says if kind < 2}
    return [bits.get(x) for x in block.selected]


def truth(family: Family) -> Truth:
    blocks = family.blocks[::-1]
    images = tuple(b.tuples() for b in blocks)
    marks = [fixes(b) for b in blocks]
    names = range(len(blocks))
    apart = frozenset(frozenset(p) for p in combinations(names, 2) if any(x is not None and y is not None and x != y for x, y in zip(marks[p[0]], marks[p[1]], strict=True)))
    near = {p for p in combinations(names, 2) if images[p[0]] & images[p[1]]}
    return Truth(family, images, len(frozenset().union(*images)), apart, any(all(p in near for p in combinations(f, 2)) for f in combinations(names, 4)))


@dataclass
class Ledger:
    """What the paid questions tell. A pair that isn't solved lies between 0 and its smaller member."""
    of: Truth
    pairs: dict[frozenset[int], int] = field(default_factory=dict)
    triples: set[frozenset[int]] = field(default_factory=set)

    def limits(self, a: int, b: int) -> tuple[int, int]:
        key = frozenset((a, b))
        if key in self.pairs:
            return self.pairs[key], self.pairs[key]
        return 0, 0 if key in self.of.apart else min(len(self.of.images[a]), len(self.of.images[b]))

    def open(self, members: Members) -> bool:
        """Can the answer tell more than is known?"""
        if len(members) == 2:
            low, high = self.limits(*members)
            return low < high
        a, b, c = members
        least = max(self.limits(x, y)[0] + self.limits(y, z)[0] - len(self.of.images[y]) for x, y, z in ((a, b, c), (b, a, c), (a, c, b)))
        return frozenset(members) not in self.triples and max(0, least) < min(self.limits(*p)[1] for p in combinations(members, 2))

    def solve(self, members: Members) -> None:
        if len(members) == 2:
            self.pairs[frozenset(members)] = self.of.shared(members)
        else:
            self.triples.add(frozenset(members))


def followed(of: Truth, turns: Sequence[Turn], got: Answer) -> None:
    """Each turn in the account's own ledger"""
    ledger, queue, spent = Ledger(of), list[Members](), 0

    def wrong(what: str) -> NoReturn:
        fail(f"{of.family}, {turns}: {what}; {got}")

    def pay(members: Members) -> None:
        nonlocal spent
        if spent >= len(got.paid) or got.paid[spent] != members or not ledger.open(members):
            wrong(f"{members} isn't what is paid, or tells nothing")
        ledger.solve(members)
        spent += 1

    if got.looks[0].drawn or got.looks[0].wasted or got.looks[0].returned:
        wrong("something is done at the opening")
    for turn, (old, new) in zip(turns, pairwise(got.looks), strict=True):
        if not old.low <= new.low <= of.union <= new.high <= old.high or new.counted not in (None, of.union):
            wrong(f"the number is {of.union}")
        back, known = new.returned - old.returned, new.low == new.high
        match turn:
            case Offer():
                queue += turn.triples()
                if new != old:
                    wrong("an offer changes something")
            case Solves(many, False):
                if new.drawn != old.drawn or new.wasted != old.wasted or not 0 <= back <= many:
                    wrong("the client reads the queue")
                for _ in range(many - back):
                    pay(got.paid[spent])
            case Solves(many, True):
                if new.drawn - old.drawn != many - back:
                    wrong("solves are lost")
                reads = 0
                for _ in range(many - back):
                    while queue and not ledger.open(queue[0]):
                        queue.pop(0)
                        reads += 1
                    if not queue:
                        wrong("the queue has nothing to pay")
                    pay(queue.pop(0))
                if back and not known:      # Then it has looked for another one, to the end.
                    reads += len(queue)
                    if any(map(ledger.open, queue)):
                        wrong("the queue has a question left")
                    queue.clear()
                if new.wasted - old.wasted != reads:
                    wrong(f"{reads} are read in vain")
    if spent != len(got.paid) or got.queued != len(queue) or len({frozenset(m) for m in got.paid}) != spent:
        wrong("something is paid twice, or the queue is another one")


# ---------------------------------------------------------------------------------------------------------------------
# Compared

def all_groups(size: int, rng: random.Random, most: int = 10 ** 9) -> tuple[Members, ...]:
    """The members of each group in any order, and the groups in any order"""
    names = list(combinations(range(size), 4)) if comb(size, 4) <= 4 * most else list({tuple(sorted(rng.sample(range(size), 4))) for _ in range(most)})
    names.sort()
    rng.shuffle(names)
    return tuple(tuple(rng.sample(g, 4)) for g in names[:most])


ALONE: Final = "the client alone"
QUEUE: Final = "the queue first"
PAIRS: Final = "the client's pairs, then the queue"
TURNS: Final = "one solve each in turn"
ANY: Final = "any turns"


def schedules(family: Family, groups: tuple[Members, ...], once: bool) -> dict[str, tuple[Turn, ...]]:
    enough, size = family.everything() + 1, len(family.blocks)
    offer = Offer(groups, once)
    return {ALONE: (Solves(enough, False),),
            QUEUE: (offer, Solves(enough, True), Solves(enough, False)),
            PAIRS: (offer, Solves(comb(size, 2), False), Solves(enough, True), Solves(enough, False)),
            TURNS: (offer, *(Solves(1, by_queue) for _ in range(enough) for by_queue in (True, False)), Solves(enough, False))}


def any_turns(family: Family, groups: tuple[Members, ...], rng: random.Random) -> tuple[Turn, ...]:
    enough, turns = family.everything() + 1, list[Turn]()
    for _ in range(rng.randrange(2, 9)):
        turns.append(Offer(tuple(rng.choices(groups, k=rng.randrange(4))) if groups else (), rng.random() < .5) if rng.random() < .4 else Solves(rng.randrange(enough // 3 + 2), rng.random() < .5))
    return (*turns, Solves(enough, False))


def in_parts(turns: tuple[Turn, ...], rng: random.Random) -> tuple[Turn, ...]:
    """The same credit, but each turn is split in two at any place"""
    def split(turn: Turn) -> tuple[Turn, ...]:
        if isinstance(turn, Offer):
            return (turn,)
        some = rng.randrange(turn.many + 1)
        return Solves(some, turn.by_queue), Solves(turn.many - some, turn.by_queue)
    return tuple(part for t in turns for part in split(t))


KEPT: Final = {False: "one order", True: "all orders"}      # under which a queued triple's answer is kept
COLUMNS: Final = ("paid", "from the queue", "offered", "read in vain", "more than alone", "fewer", "wider", "narrower")


def compared(program: Program) -> list[str]:
    rng = random.Random(350)
    truths = [truth(f) for f in small(random.Random(33))] + [truth(like(size, near, rng.randrange(3))) for size, near in graphs(random.Random(341), 1500)]

    def ask(requests: list[str]) -> list[str]:
        """Four processes side by side. Each writes its own counts, which nobody reads."""
        size = len(requests) // 4 + 1
        with ThreadPoolExecutor(4) as pool:
            return [line for lines in pool.map(lambda k: program.ask(requests[k * size:(k + 1) * size], program.path.parent / f"all{k}.tix"), range(4)) for line in lines]

    lines = [f"compared: {len(truths)} families of up to 7 blocks, after each turn. All groups of four are offered, with their members in any order. Each question that is paid",
             "tells something, none is paid twice, the limits are always around the number, and the queue pays and drops what the account says. At the end the client has enough for all",
             "pairs and triples. more, fewer: families in which both together pay more questions than the client alone, or fewer. wider, narrower: the same for the limits in the end",
             " | ".join(["looks", "queue", "turns", *COLUMNS])]
    groups = [all_groups(len(t.family.blocks), rng) for t in truths]
    for period in (0, 1):
        alone: list[Answer] = []
        for title, once, every in ((ALONE, False, True), *((title, once, every) for once, every in ((False, False), (False, True), (True, True)) for title in (QUEUE, PAIRS, TURNS))):
            turns = [schedules(t.family, g, once)[title] for t, g in zip(truths, groups, strict=True)]
            found = [answer(line, len(w)) for line, w in zip(ask([request("p", t.family, period, w, every) for t, w in zip(truths, turns, strict=True)]), turns, strict=True)]
            if title == ALONE:
                alone = found
            amounts = Counter[str]()
            for t, w, a, own in zip(truths, turns, found, alone, strict=True):
                followed(t, w, a)
                end, was = a.looks[-1], own.looks[-1]
                if not t.four and end.low != end.high:
                    fail(f"{t.family}, {w}: no number in the end: {end}")
                amounts.update({"paid": len(a.paid), "from the queue": end.drawn, "offered": sum(len(x.triples()) for x in w if isinstance(x, Offer)), "read in vain": end.wasted,
                                "more than alone": len(a.paid) > len(own.paid), "fewer": len(a.paid) < len(own.paid),
                                "wider": end.high - end.low > was.high - was.low, "narrower": end.high - end.low < was.high - was.low})
            queue = "-" if title == ALONE else f"{'each set once' if once else 'as they come'}, {KEPT[every]}"
            lines.append(" | ".join(["after each solve" if period else "between the rounds", queue, title, *(str(amounts[c]) for c in COLUMNS)]))
        other = [any_turns(t.family, all_groups(len(t.family.blocks), rng), rng) for t in truths]
        parts = [in_parts(w, rng) for w in other]
        kept = [rng.random() < .5 for _ in truths]
        whole, split = (ask([request("p", t.family, period, w, every) for t, w, every in zip(truths, ws, kept, strict=True)]) for ws in (other, parts))
        for t, w, v, one, two in zip(truths, other, parts, whole, split, strict=True):
            a, b = answer(one, len(w)), answer(two, len(v))
            followed(t, w, a)
            followed(t, v, b)
            if (a.looks[-1], a.paid, a.queued) != (b.looks[-1], b.paid, b.queued):
                fail(f"{t.family}: {w} and {v} differ: {a}, {b}")
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, f"{ANY}, 2 to 8 of them with offers between them, and the same with each credit in two parts: both ways are as the account says, and pay the same",
            f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones

SAMPLE: Final = 500


def loads() -> Iterator[tuple[Load, tuple[Turn, ...], str, bool]]:
    """Up to 500 groups of four, chosen by chance. So there are up to 2,000 questions in the queue, with repetitions."""
    rng = random.Random(351)
    wanted = ("14 + 13 + 13 planes", "40 lines in five directions", "40 blocks in a path", "40 blocks with two images", "10 blocks with one bit each")
    for item in (wheel(3, 4), *(item for item in client_loads() if item.name in wanted)):
        size, enough = len(item.family.blocks), item.family.everything()
        groups = all_groups(size, rng, SAMPLE)
        plans = schedules(item.family, groups, False)
        some = len(plans[TURNS]) // 2 if enough < 1000 else 1000
        yield item, plans[ALONE], ALONE, True
        yield item, plans[QUEUE], QUEUE, True
        yield item, plans[PAIRS], PAIRS, True
        yield item, plans[PAIRS], f"{PAIRS}, {KEPT[False]}", False
        yield item, schedules(item.family, groups, True)[PAIRS], f"{PAIRS}, each set once", True
        yield item, (*plans[TURNS][:1 + 2 * some], Solves(enough, False)), TURNS, True


def ending(item: Load, turns: tuple[Turn, ...], line: str) -> tuple[Seen, int]:
    end, queued = the_end(line)
    if not end.low <= item.union <= end.high or end.counted not in (None, item.union):
        fail(f"{item.name}: {end}; the number is {item.union}")
    return end, queued


def many_offered(turns: Sequence[Turn]) -> int:
    return sum(len(t.triples()) for t in turns if isinstance(t, Offer))


def counted(program: Program) -> list[str]:
    lines = ["what one request does. All pairs are tested by position first; the upper limit first, a look after as many solves as there are further blocks",
             "offered: triples in the queue; paid: by both; cells: looked up in the ledger; reads of the limits: by both",
             "request | the number | turns | offered | limits | paid | from the queue | read in vain | still queued | cells | reads of the limits"]
    for item, turns, title, every in loads():
        line, ticks = program.work(request("e", item.family, len(item.family.blocks) - 1, turns, every))
        end, queued = ending(item, turns, line)
        paid = sum(t.many for t in turns if isinstance(t, Solves)) - end.returned
        lines.append(" | ".join(map(str, [item.name, item.union, title, many_offered(turns), f"{end.low}-{end.high}", paid, end.drawn, end.wasted, queued,
                                          program.functions(ticks, "CA30R.Ledger")["look"], program.functions(ticks, "CA32R.Combined")["many'45'bounds"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for item, turns, title, every in loads():
        asked = request("e", item.family, len(item.family.blocks) - 1, turns, every)
        line = subprocess.run([str(program)], input=asked, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
        ending(item, turns, line)
        plan.append((item.name, title, [asked], [line]))
        if title.endswith("each set once"):       # what it costs to make the queue without repetitions, and nothing else
            only = request("o", item.family, 0, turns)
            many = subprocess.run([str(program)], input=only, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            if int(many) != many_offered(turns):
                fail(f"{item.name}: {many} sets of members, and not {many_offered(turns)}")
            plan.append((item.name, "reading, and each set once", [only], [many]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, way): [] for name, way, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "turns", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 7 % len(plan)
            for name, way, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, way].append(sample)
                    table.writerow([turn, name, way, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | turns | elapsed ms: median (range) | allocated MB | live MB")
    for name, way, requests, want in plan:
        runs: Sequence[Sample] = taken[name, way]
        try:
            live = f"{timed(program, requests, want, '-G1', '-A64k', '-F0.1').live:.2f}"
        except subprocess.TimeoutExpired:
            live = f"stopped at {LIMIT:.0f} s"
        print(f"{name} | {way} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca35k"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca35k", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = _client.Program(root / "out" / "Main", root / "ca35k" / ".hpc")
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
