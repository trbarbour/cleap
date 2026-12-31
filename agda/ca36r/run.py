#!/usr/bin/env python3
"""Step CA36R: a count that pays for fours, after an ordinary client, compiled (doc/reports/REPORT-CA36R.md). Run by hand; the study's check covers
agda/clients/CA36R and agda/test/refused/CA36R.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36r/run.py check'                 the replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36r/run.py record'                the same, but write agda/ca36r/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36r/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine

The requests are explained in agda/clients/CA36R/Program.agda. The account knows the rows that the blocks show, and for large blocks the classes of
their names. It follows each payment in CA35K's ledger of what is known. Here too the newest block is 0.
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
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca36r" / "recorded.txt"
STATES: Final = 453                                        # families of five that CA35S's client leaves open (doc/reports/REPORT-CA36E.md)
type Members = tuple[int, ...]
type Turn = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36r: {message}")


class Condition(Protocol):
    def numbers(self) -> list[int]: ...


class Block(Protocol):
    @property
    def names(self) -> int: ...
    def numbers(self) -> list[int]: ...
    def tuples(self) -> frozenset[tuple[int, ...]]: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...


class Program(Protocol):
    path: Path
    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Sample(Protocol):
    elapsed: float
    allocated: float
    live: float


class Ledger(Protocol):
    def open(self, members: Members) -> bool: ...
    def solve(self, members: Members) -> None: ...


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
_union, _triples, _queue, _fours = landed("ca35f"), landed("ca35d"), landed("ca35k"), landed("ca36f")
fixed: Final[Callable[[int, int], Condition]] = _union.fixed
related: Final[Callable[[bool, int, int], Condition]] = _union.related
new_block: Final[Callable[[int, tuple[int, ...], tuple[Condition, ...]], Block]] = _union.new_block
new_family: Final[Callable[[int, tuple[Block, ...]], Family]] = _union.new_family
small: Final[Callable[[random.Random], Iterator[Family]]] = _union.small
new_program: Final[Callable[[Path, Path], Program]] = _union.new_program
timed: Final[Callable[..., Sample]] = _union.timed
spread: Final[Callable[[list[float]], str]] = _union.spread
images: Final[Callable[[], dict[int, Block]]] = _triples.images
families_of_five: Final[Callable[[Sequence[int]], Iterator[tuple[tuple[int, ...], int]]]] = _triples.families_of_five
family_of: Final[Callable[[int, tuple[Block, ...]], Family]] = _triples.family_of
truth: Final[Callable[[Family], object]] = _queue.truth
new_ledger: Final[Callable[[object], Ledger]] = _queue.Ledger
by_classes: Final[Callable[[Sequence[Block]], int]] = _fours.shared


# ---------------------------------------------------------------------------------------------------------------------
# What is asked, and what is printed

@dataclass(frozen=True)
class Asked:
    """How the client works, and the turns after it"""
    period: int
    probes: int
    credit: int
    turns: tuple[Turn, ...]


def request(way: str, family: Family, asked: Asked) -> str:
    given = (asked.period, asked.probes, asked.credit, len(asked.turns), *(n for t in asked.turns for n in t))
    return " ".join([way, *map(str, (*given, family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers())))])


@dataclass(frozen=True)
class Reply:
    low: int
    high: int
    stand: str                  # settled, five, threes, fours or client
    named: Members              # the five
    left: int                   # how many are lacking
    before: tuple[Members, ...]
    paid: tuple[Members, ...]   # pairs and triples, after the client
    fours: tuple[tuple[Members, int], ...]

    @property
    def known(self) -> bool:
        return self.low == self.high


def reply(line: str) -> Reply:
    numbers = iter([int(n) for n in line.split()])

    def some(many: int) -> tuple[int, ...]:
        return tuple(next(numbers) for _ in range(many))
    low, high, code = some(3)
    stand = ("settled", "five", "threes", "fours", "client")[code]
    named = some(5) if stand == "five" else ()
    left = next(numbers) if stand in ("threes", "fours") else 0
    client, many = some(2)
    paid = tuple(some(2 + next(numbers)) for _ in range(many))
    fours = tuple((some(4), next(numbers)) for _ in range(next(numbers)))
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return Reply(low, high, stand, named, left, paid[:client], paid[client:], fours)


# ---------------------------------------------------------------------------------------------------------------------
# The account

class Account:
    """`shared` says how many tuples some members have in common. By rows or by classes of names."""
    def __init__(self, family: Family, rows: bool) -> None:
        self.family = family
        newest = family.blocks[::-1]
        self.everyone: Final = range(len(newest))
        sets = [b.tuples() for b in newest] if rows else []

        @cache
        def shared(members: Members) -> int:
            return len(frozenset.intersection(*(sets[m] for m in members))) if rows else by_classes([newest[m] for m in members])
        self.shared: Final[Callable[[Members], int]] = shared
        self.nonempty: Final = self.each_nonempty()
        self.union: Final = sum((-1) ** (len(m) + 1) * shared(m) for m in self.nonempty)
        if rows and self.union != len(frozenset().union(*sets)):
            fail(f"{family}: the account's own sum is wrong")

    def each_nonempty(self) -> list[Members]:
        """All choices of members that share something. A choice has one only if all smaller ones do."""
        found: list[Members] = []
        level: list[Members] = [(m,) for m in self.everyone if self.shared((m,))]
        while level:
            found += level
            level = [(*m, x) for m in level for x in range(m[-1] + 1, len(self.everyone)) if self.shared((*m, x))]
        return found

    @property
    def positive(self) -> int:
        return sum(len(m) == 4 for m in self.nonempty)

    def candidate(self, members: Members) -> bool:
        return all(self.shared(t) for t in combinations(sorted(members), 3))

    @property
    def candidates(self) -> int:
        """Counted from the triples, since most choices of four aren't one"""
        near = [set[int]() for _ in self.everyone]
        triples = {m for m in self.nonempty if len(m) == 3}
        for a, b, c in triples:
            near[a] |= {b, c}
        return sum((a, b, d) in triples and (a, c, d) in triples and (b, c, d) in triples for a, b, c in triples for d in near[a] if d > c)

    @property
    def fives(self) -> bool:
        """Do five members exist of which each four share something?"""
        fours = {m for m in self.nonempty if len(m) == 4}
        return any(all((*t, x) in fours for t in combinations(f, 3)) for f in fours for x in range(f[-1] + 1, len(self.everyone)))


def looked_at(of: Account, asked: Asked, got: Reply, who: str, ledger: Ledger | None) -> None:
    """Whatever the budgets were"""
    def wrong(what: str) -> NoReturn:
        fail(f"{who}: {what}; {got}; {request('F', of.family, asked)}")
    if not got.low <= of.union <= got.high:
        wrong(f"the number is {of.union}")
    for members in (*got.before, *got.paid):
        if ledger:
            if not ledger.open(members):
                wrong(f"{members} tells nothing")
            ledger.solve(members)
    if len({frozenset(m) for m in (*got.before, *got.paid)}) != len(got.before) + len(got.paid) or len({frozenset(m) for m, _ in got.fours}) != len(got.fours):
        wrong("something is paid twice")
    for members, number in got.fours:
        if len(set(members)) != 4 or not of.candidate(members) or number != of.shared(tuple(sorted(members))):
            wrong(f"{members} is no candidate, or its answer is wrong")
    if len(got.paid) > sum(b for b, _ in asked.turns) or len(got.fours) > sum(b for _, b in asked.turns):
        wrong("a budget is exceeded")
    if (got.stand == "settled") != got.known and got.stand != "client":
        wrong("it doesn't stand there")
    if got.stand == "five" and not (len(set(got.named)) == 5 and all(of.shared(tuple(sorted(f))) for f in combinations(got.named, 4))):
        wrong("the five are wrong")
    if got.stand == "threes" and not got.left or got.stand == "fours" and got.left != of.candidates - len(got.fours):
        wrong(f"there are {of.candidates} candidates")


def related_well(of: Account, client: Reply, step: Reply, asked: Asked) -> None:
    """The step goes on from the client's limits."""
    if client.before != step.before or not client.low <= step.low <= step.high <= client.high or client.known and (step.paid or step.fours):
        fail(f"{request('F', of.family, asked)}: {client}, and then {step}")


# ---------------------------------------------------------------------------------------------------------------------
# Compared

PLENTY: Final = 10_000                                     # more than any of these families has pairs, triples or fours


def as_asked(turns: tuple[Turn, ...] = ((PLENTY, PLENTY),), probes: int = 0, period: int = 0) -> Asked:
    """A client with enough credit"""
    return Asked(period, probes, PLENTY, turns)


def held_out(draw: random.Random, many: int) -> Iterator[Account]:
    """Five to nine blocks that show four or five bits, with one or two conditions; a third of the blocks have other names, some of them hidden. Only
    families in which some four share a tuple"""
    pool = dict[int, list[Block]]()
    for f in small(random.Random(3601)):
        pool.setdefault(f.positions, []).extend(f.blocks)
    while many:
        width = draw.choice((3, 4, 5))

        def one() -> Block:
            if width in pool and draw.random() < .3:
                return draw.choice(pool[width])
            says = tuple(fixed(draw.randrange(width), draw.randrange(2)) if draw.random() < .5 else related(draw.random() < .5, *draw.sample(range(width), 2)) for _ in range(draw.choice((1, 1, 2, 2, 3))))
            return new_block(width, tuple(range(width)), says)
        of = Account(new_family(width, tuple(one() for _ in range(draw.randrange(5, 10)))), True)
        if of.positive:
            many -= 1
            yield of


COLUMNS: Final = ("families", "number known", "five named", "mean width", "pairs and triples", "fours")


def asked_all(program: Program, lines: Sequence[str]) -> list[str]:
    size = len(lines) // 16 + 1
    with ThreadPoolExecutor(4) as pool:
        parts = pool.map(lambda k: program.ask(list(lines[k * size:(k + 1) * size]), program.path.parent / f"part{k}.tix"), range(16))
        return [line for part in parts for line in part]


def direct(of: Account, way: str) -> bool:
    return len(of.everyone) <= 6 if way == "X" else len(of.nonempty) <= 80 if way == "S" else True


def compared(program: Program) -> list[str]:
    shown, draw = images(), random.Random(3602)
    of_three = list(shown)
    standing = [(family_of(3, tuple(shown[of_three[i]] for i in chosen)), many) for chosen, many in families_of_five(of_three)]
    replies = [reply(line) for line in asked_all(program, [request("o", f, as_asked((), PLENTY)) for f, _ in standing])]
    left = [(Account(f, True), many) for (f, many), r in zip(standing, replies, strict=True) if not r.known]
    if len(left) != STATES:
        fail(f"the client leaves {len(left)} families open, and not {STATES}")
    lines = [f"of {len(standing)} families of five on three bits, which stand for all, CA35S's client with all its probes leaves {len(left)} open. They stand for {sum(m for _, m in left)}",
             "the others are new random families of 5 to 9 blocks in which some four share a tuple. Each reply agrees with the account: the limits, what is paid and what is named",
             "mean width: of the limits, highest less lowest. fours: how many are solved"]
    titles = {"o": "the client, no probes", "q": "the client with all probes", "F": "the client, then this step", "G": "the same, budgets of up to 3 in up to 3 turns", "A": "this step alone"}
    for title, asked in (("left open by the client", left), ("held out", [(of, 1) for of in held_out(random.Random(3600), 3000)])):
        plans = [{"o": as_asked(), "q": as_asked((), PLENTY), "F": as_asked(), "A": as_asked(),
                  "G": Asked(draw.choice((0, 2)), draw.randrange(3), draw.choice((3, PLENTY)), tuple((draw.randrange(4), draw.randrange(4)) for _ in range(draw.randrange(4))))} for of, _ in asked]
        every = {"o": "o", "q": "o", "F": "F", "P": "P", "J": "J", "A": "A", "G": "F", "g": "P", "O": "o", "X": "X", "S": "S"}
        of_plan = {w: {"P": "F", "J": "F", "g": "G", "O": "G", "X": "F", "S": "F"}.get(w, w) for w in every}
        # Direct counts are slow, so they are only asked for where there isn't much to solve.
        got = iter(asked_all(program, [request(way, of.family, plan[of_plan[w]]) for (of, _), plan in zip(asked, plans, strict=True) for w, way in every.items() if direct(of, way)]))
        table = {w: Counter[str]() for w in titles}
        for (of, many), plan in zip(asked, plans, strict=True):
            said = {w: next(got) for w, way in every.items() if direct(of, way)}
            if len({said[w] for w in "FPJ"}) != 1 or said["G"] != said["g"] or any(said.get(w, str(of.union)) != str(of.union) for w in "XS"):
                fail(f"{request('F', of.family, plan['F'])}: {said}, and the number is {of.union}")
            read = {w: reply(said[w]) for w in (*titles, "O")}
            rows = truth(of.family)
            for w, r in read.items():
                looked_at(of, plan[of_plan[w]], r, w, new_ledger(rows))
            related_well(of, read["o"], read["F"], plan["F"])
            related_well(of, read["O"], read["G"], plan["G"])
            for w in "FA":
                if read[w].stand != ("settled" if read[w].known else "five") or not read[w].known and not of.fives:
                    fail(f"{request(w, of.family, plan[w])}: it isn't at an end: {read[w]}")
            for w, counts in table.items():
                r = read[w]
                for name, amount in zip(COLUMNS, (1, r.known, r.stand == "five", r.high - r.low, len(r.before) + len(r.paid), len(r.fours)), strict=True):
                    counts[name] += many * amount
        lines += ["", f"{title}: {len(asked)} families", " | ".join(["way", *COLUMNS])]
        for w, counts in table.items():
            lines.append(" | ".join([titles[w], *(f"{counts[c] / counts['families']:.2f}" if c == "mean width" else str(counts[c]) for c in COLUMNS)]))
        solves = Counter[str]()
        for of, many in asked:
            solves["all"] += many * (2 ** len(of.everyone) - 1)
            solves["nonempty"] += many * len(of.nonempty)
        lines.append(f"direct counting: {solves['all']} choices of members, the single ones too, of which {solves['nonempty']} share something. The program counted each choice for {sum(direct(of, 'X') for of, _ in asked)} families, and the choices that share something for {sum(direct(of, 'S') for of, _ in asked)}, and got each number")
    wrong = ["F", "F 0", "F 0 0 0 0", "F 0 0 0 1 5 1 1 1 0 0", "F 0 0 0 0 1 1 1 0 0 7", "Z 0 0 0 0 1 1 1 0 0", "S 0 0 0 0 1 2 1 0 0"]
    if refused := [r for r in program.ask(wrong, program.path.parent / "wrong.tix") if r != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, "", f"refused: {len(wrong)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones

type Says = tuple[Condition, ...]
FOUR_SHARE: Final[tuple[Says, ...]] = ((fixed(0, 0),), (fixed(1, 0),), (related(False, 0, 2),), (related(True, 0, 2),), (fixed(0, 0), related(False, 1, 2)))   # CA35S's
RING: Final[tuple[Says, ...]] = ((fixed(0, 0),), (related(False, 0, 1),), (related(False, 1, 2),), (fixed(2, 0),))


def region(k: int) -> Says:
    return tuple(fixed(3 + i, k >> i & 1) for i in range(4))


def in_regions(*regions: tuple[Says, ...]) -> Family:
    """Four further bits say in which region a tuple is. Blocks of two regions share nothing, and the client sees that by position."""
    return new_family(7, tuple(new_block(7, tuple(range(7)), (*region(k), *says)) for k, some in enumerate(regions) for says in some))


def common_triple(many: int, chain: int) -> Family:
    """Three blocks of a ring, and the fourth in each region apart. In each region one tuple is in all four. Each bit is the start of a chain of hidden
    names, and the conditions are about its end."""
    last = 7 * (chain - 1)
    links = tuple(related(False, n, n + 7) for n in range(last))

    def one(says: Says) -> Block:
        return new_block(7 * chain, tuple(range(7)), (*links, *says))
    others = tuple(one((*(fixed(last + 3 + i, k >> i & 1) for i in range(4)), fixed(last + 2, 0))) for k in range(many))
    return new_family(7, (one((fixed(last, 0),)), one((related(False, last, last + 1),)), one((related(False, last + 1, last + 2),)), *others))


def planes(many: int) -> Family:
    """Each says that another bit is 0, so any of them share something."""
    return new_family(many, tuple(new_block(many, tuple(range(many)), (fixed(x, 0),)) for x in range(many)))


@dataclass(frozen=True)
class Load:
    name: str
    family: Family


def loads() -> Iterator[Load]:
    yield Load("the ordinary limits meet: 24 blocks in 16 regions", in_regions(*[(RING[0],)] * 8, *[(RING[3], (fixed(0, 1), fixed(2, 1)))] * 8))
    yield Load("one ring of four", in_regions(RING))
    yield Load("4 rings", in_regions(*[RING] * 4))
    yield Load("12 rings", in_regions(*[RING] * 12))
    yield Load("12 fives in which four share something", in_regions(*[FOUR_SHARE] * 12))
    yield Load("16 fours with a common triple", common_triple(16, 1))
    yield Load("the same with long hidden names", common_triple(16, 12))
    yield Load("7 blocks that all share something", planes(7))
    yield Load("9 blocks that all share something", planes(9))


@dataclass(frozen=True)
class Way:
    name: str
    letter: str
    probes: int = 0
    turns: tuple[Turn, ...] = ((PLENTY, PLENTY),)
    most: int = 99              # no more blocks than this


WAYS: Final = (Way("the client", "o"), Way("the client with all probes", "o", PLENTY), Way("then this step, by frequency", "F"), Way("then this step, by the oldest three", "P"), Way("then this step, fresh joins", "J"),
               Way("then this step, at most 3 fours", "F", 0, ((PLENTY, 3),)), Way("this step alone", "A"), Way("direct, every choice", "X", most=9), Way("direct, nothing empty", "S"))


def requests() -> Iterator[tuple[Load, Account, Way, Asked]]:
    """The client also looks at its limits after as many solves as there are further blocks."""
    for item in loads():
        of = Account(item.family, False)
        for way in WAYS:
            if len(of.everyone) <= way.most:
                yield item, of, way, as_asked(way.turns, way.probes, len(of.everyone) - 1)


def ending(of: Account, way: Way, asked: Asked, line: str) -> list[str]:
    """The limits, how it stands, the client's solves, the step's, and the fours"""
    if way.letter in "XS":
        if line != str(of.union):
            fail(f"{way.name}: {line}, and the number is {of.union}")
        return [line, "-", "-", "-", "-"]
    got = reply(line)
    looked_at(of, asked, got, way.name, None)
    return [str(got.low) if got.known else f"{got.low}-{got.high}", got.stand if got.stand in ("client", "settled", "five") else f"{got.left} {got.stand} left", *(str(len(x)) for x in (got.before, got.paid, got.fours))]


def counted(program: Program) -> list[str]:
    lines = ["what one request does. The credit and the budgets are enough for all, if nothing else is said. ends: `client` if only the client was asked, `five` if five are named",
             "before, after: the pairs and triples that the client pays, and this step. joins: of two blocks. restricted: blocks that a solved triple is restricted to. numbers: how often tuples are counted. conditions: how many the solver takes in",
             "request | blocks | the number | way | limits | ends | before | after | fours | joins | restricted | numbers | conditions"]
    for item, of, way, asked in requests():
        line, ticks = program.work(request(way.letter, item.family, asked))
        union, store = program.functions(ticks, "CA27F.Union"), program.functions(ticks, "CA13H.Store")
        lines.append(" | ".join(map(str, [item.name, len(of.everyone), of.union, way.name, *ending(of, way, asked, line), union["joint"], program.functions(ticks, "CA35F.Solved")["restricted"], union["tuples"], store["tell"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

REPEATED: Final = 5


def measured(program: Path, rounds: int, raw: Path) -> None:
    jobs: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for item, of, way, asked in requests():
        text = request(way.letter, item.family, asked)
        line = subprocess.run([program], input=f"{text}\n", capture_output=True, text=True, check=True, timeout=120).stdout.strip()
        ending(of, way, asked, line)
        jobs.append((item.name, way.name, [text] * REPEATED, [line] * REPEATED))
    taken: dict[tuple[str, str], list[Sample]] = {(name, title): [] for name, title, _, _ in jobs}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):                   # the first one is a warm-up
            for name, title, lines, want in random.Random(turn).sample(jobs, len(jobs)):
                sample = timed(program, lines, want)
                if turn:
                    taken[name, title].append(sample)
                    table.writerow([turn, name, title, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"a whole process, reading and printing included, for the same request {REPEATED} times; one warm-up, then {rounds} rounds in mixed order; none was stopped")
    print("live: the most that a collection saw in one more run with -G1 -A64k")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, title, lines, want in jobs:
        runs = taken[name, title]
        print(f"{name} | {title} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {timed(program, lines, want, '-G1', '-A64k').live:.2f}")


def build(root: Path, *flags: str) -> Program:
    for part in ("src", "clients", "ca36r"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *flags, "Main.agda"], cwd=root / "ca36r", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return new_program(root / "out" / "Main", root / "ca36r" / ".hpc")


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
            print("ca36r: ok")
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name)).path, int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
