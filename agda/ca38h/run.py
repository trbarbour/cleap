#!/usr/bin/env python3
"""Step CA38H: the direct count with a view of known empty pairs and triples, compiled (doc/reports/REPORT-CA38H.md). Run by hand; the study's check covers
agda/clients/CA38H and agda/test/refused/CA38H.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38h/run.py check'                 the replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38h/run.py record'                the same, but write agda/ca38h/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38h/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine

The requests are explained in agda/clients/CA38H/Program.agda. The model is CA37G's stack of open unions. It uses a known 0 exactly if all blocks of some
known empty pair or triple are in the choice that would be solved next. So it also checks that no known 0 is missed. In the model the newest block is 0, in
Agda the oldest one.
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
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca38h" / "recorded.txt"
type Members = tuple[int, ...]
type Turn = tuple[int, int]
type Answer = tuple[Members, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38h: {message}")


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


class Frame(Protocol):
    first: Members
    todo: list[Members]
    found: list[Members]


class Model(Protocol):
    stack: list[Frame]
    paid: list[Members]
    members: list[Members]
    empty: int
    low: int
    high: int
    number: int | None
    def opened(self, brought: int, members: list[Members]) -> None: ...
    def solve(self) -> None: ...
    def look(self) -> None: ...


class Program(Protocol):
    path: Path
    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Reply(Protocol):
    low: int
    high: int
    before: tuple[Members, ...]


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
_step = landed("ca37g")
new_account: Final[Callable[[Family, bool], Account]] = _step.new_account
held_out: Final[Callable[[random.Random, int], Iterator[Account]]] = _step.held_out
small: Final[Callable[[random.Random], Iterator[Family]]] = _step.small
with_more: Final[Callable[[random.Random, Account], Account]] = _step.with_more
new_model: Final[Callable[[Account], Model]] = _step.Model
asked_all: Final[Callable[[Program, Sequence[str]], list[str]]] = _step.asked_all
read_reply: Final[Callable[[str], Reply]] = _step.read_reply
new_block: Final[Callable[[int, Members, tuple[object, ...]], Block]] = _step.new_block
new_family: Final[Callable[[int, tuple[Block, ...]], Family]] = _step.new_family
fixed: Final[Callable[[int, int], object]] = _step.fixed
planes: Final[Callable[[int], Family]] = _step.planes
earlier_loads: Final[Callable[[], Iterator[Load]]] = _step.earlier_loads
new_program: Final[Callable[[Path, Path], Program]] = _step.new_program
spread: Final[Callable[[list[float]], str]] = _step.spread
timed: Final[Callable[..., Sample]] = _step.timed


# ---------------------------------------------------------------------------------------------------------------------
# What is asked

PLENTY: Final = 100_000                                    # more than any request here can use
WHOLE: Final[tuple[Turn, ...]] = ((PLENTY, PLENTY),)


def request(way: str, family: Family, turns: Sequence[Turn], credit: int = 0, answers: Sequence[Answer] | None = None) -> str:
    """An answer names blocks as the model does."""
    given = [] if answers is None else [len(answers), *(n for p, k in answers for n in (len(p) - 2, *(len(family.blocks) - 1 - m for m in p), k))]
    return " ".join([way, *map(str, [*given, 0, 0, credit, len(turns), *(n for t in turns for n in t), family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers())])])


# ---------------------------------------------------------------------------------------------------------------------
# The model

@dataclass
class Count:
    of: Account
    known: frozenset[Members]
    limits: tuple[int, int] | None = None
    used: int = 0

    def __post_init__(self) -> None:
        self.model = new_model(self.of)
        if self.limits:
            self.model.low, self.model.high = self.limits
            self.model.look()

    def is_known(self) -> bool:
        frame = self.model.stack[-1]
        both = {*frame.first, *frame.todo[0]}
        return any(both.issuperset(z) for z in self.known)

    def turn(self, solves: int, answers: int) -> None:
        model = self.model
        if model.low >= model.high:
            return
        while model.number is None:
            if self.is_known():
                if not answers:
                    break
                answers -= 1
                self.used += 1
                frame = model.stack[-1]
                frame.todo.pop(0)
                if not frame.todo:
                    model.opened(0, frame.found)
            elif solves:
                solves -= 1
                model.solve()
            else:
                break
        model.look()

    def turns(self, given: Sequence[Turn]) -> "Count":
        for g, q in given:
            self.turn(g, q)
        return self

    def told(self) -> list[int]:
        m = self.model
        return [m.low, m.high, int(m.number is not None), len(m.paid), m.empty, self.used, len(m.members)]


# ---------------------------------------------------------------------------------------------------------------------
# Compared

def few(of: Account) -> list[Members]:
    """The pairs and triples that share nothing"""
    return [c for k in (2, 3) for c in combinations(of.everyone, k) if not of.shared(c)]


def some_answers(draw: random.Random, of: Account) -> tuple[list[Answer], frozenset[Members]]:
    """Each one is right, or there is a right one for the same blocks. What may be used: the zeros that no other answer denies"""
    def mixed(p: Members) -> Members:
        return tuple(draw.sample(p, len(p)))
    part = draw.choice((0, .1, .5, 1))
    answers: list[Answer] = []
    for k in (2, 3):
        for c in combinations(of.everyone, k):
            if draw.random() < part:
                number = of.shared(c)
                answers.append((mixed(c), number))
                if draw.random() < .2:
                    answers.append((mixed(c), number))
                if number and draw.random() < .3:
                    answers.append((mixed(c), 0))
    draw.shuffle(answers)
    sets = {(tuple(sorted(p)), k > 0) for p, k in answers}
    return answers, frozenset(p for p, positive in sets if not positive and (p, True) not in sets)


def divided(draw: random.Random) -> list[Turn]:
    return [(draw.choice((0, 1, 2, 5, 20, 1000)), draw.choice((0, 1, 2, 5, 20, 1000))) for _ in range(draw.randrange(1, 7))]


COLUMNS: Final = ("families", "solves of CA37G", "solves", "known answers used", "solves that find nothing", "narrower than CA37G with the same credit", "wider")


def told_apart(numbers: list[int]) -> tuple[list[int], list[int], frozenset[Members]]:
    """The client's part, the count's part, and what the view says"""
    rest, found = numbers[10:], list[Members]()
    while rest:
        size = rest[0] + 2
        found.append(tuple(rest[1:1 + size]))
        rest = rest[1 + size:]
    return numbers[:3], numbers[3:10], frozenset(found)


def compared(program: Program) -> list[str]:
    draw = random.Random(3811)
    first = [new_account(f, True) for f in small(random.Random(3812))]
    later = list(held_out(random.Random(3813), 1000))
    more = [with_more(draw, of) for of in later[:500]]
    lines = ["the model has the same limits, solves, empty solves and used answers, with and without turns; a finished count has the number",
             "a finished count has used as many known answers as it pays less than CA37G's. Both count with one turn",
             " | ".join(["families of", *COLUMNS])]
    seen = Counter[str]()

    def row(title: str, counts: Counter[str]) -> str:
        return " | ".join([title, *(str(counts[c]) for c in COLUMNS)])

    for title, asked in (("CA35F's comparison", first), ("5 to 9 blocks, of which some four share a tuple", later), ("the same, with repeated blocks and an empty one", more)):
        # Answers from elsewhere
        given = [(*some_answers(draw, of), divided(draw)) for of in asked]
        got = asked_all(program, [r for of, (answers, _, turns) in zip(asked, given, strict=True) for r in
                                  (request("V", of.family, WHOLE, 0, answers), request("V", of.family, turns, 0, answers), request("D", of.family, WHOLE))])
        counts = Counter[str]()
        for k, (of, (answers, known, turns)) in enumerate(zip(asked, given, strict=True)):
            whole, parts, before = ([int(n) for n in line.split()] for line in got[3 * k:3 * k + 3])
            for what, said, want in (("at once", whole, Count(of, known).turns(WHOLE)), ("in turns", parts, Count(of, known).turns(turns)), ("CA37G", before, Count(of, frozenset()).turns(WHOLE))):
                if said != want.told() or not said[0] <= of.union <= said[1] or said[2] and not said[0] == said[1] == of.union:
                    fail(f"{request('V', of.family, turns, 0, answers)}, {what}: {said}, and the model says {want.told()}; the number is {of.union}")
            if whole[2] and before[2] and whole[3] + whole[5] != before[3]:
                fail(f"{request('V', of.family, WHOLE, 0, answers)}: {whole}, and CA37G pays {before[3]}")
            seen["answers 0 that another answer denies"] += any(not k and tuple(sorted(p)) not in known for p, k in answers)
            seen["turns that end before the work"] += not parts[2]
            for name, amount in zip(COLUMNS[:5], (1, before[3], whole[3], whole[5], whole[4]), strict=True):
                counts[name] += amount
        lines.append(row(f"{title}, answers from elsewhere", counts))

        # After the client, both counts with the same credit from the same limits
        works = [(draw.choice((1, 3, 10, 30)), draw.choice((1, 3, 10, 30, 1000))) for _ in asked]
        got = asked_all(program, [r for of, (credit, solves) in zip(asked, works, strict=True) for r in
                                  (request("Z", of.family, ((solves, PLENTY),), credit), request("G", of.family, ((solves, 0),), credit), request("o", of.family, (), credit))])
        counts = Counter[str]()
        for k, (of, (credit, solves)) in enumerate(zip(asked, works, strict=True)):
            client, here, claimed = told_apart([int(n) for n in got[3 * k].split()])
            known = frozenset(tuple(sorted(len(of.everyone) - 1 - m for m in z)) for z in claimed)
            client_before, before, _ = told_apart([int(n) for n in got[3 * k + 1].split()])
            asked_before = read_reply(got[3 * k + 2]).before
            limits = (client[0], client[1])
            if client != client_before or client[2] != len(asked_before):
                fail(f"{request('Z', of.family, (), credit)}: not the same client")
            if any(of.shared(z) for z in known) or any(not of.shared(q) and not any(set(z) <= set(q) for z in known) for q in asked_before):
                fail(f"{request('Z', of.family, (), credit)}: the view says {known}, and the client was told {asked_before}")
            for said_now, want in ((here, Count(of, known, limits).turns(((solves, PLENTY),))), (before, Count(of, frozenset(), limits).turns(((solves, 0),)))):
                if said_now != want.told() or not said_now[0] <= of.union <= said_now[1]:
                    fail(f"{request('Z', of.family, ((solves, PLENTY),), credit)}: {said_now}, and the model says {want.told()}; the number is {of.union}")
            narrower, wider = here[1] - here[0] < before[1] - before[0], here[1] - here[0] > before[1] - before[0]
            seen["ledgers with an empty triple"] += any(len(z) == 3 for z in known)
            seen["ledgers that say nothing"] += not known
            for name, amount in zip(COLUMNS, (1, before[3], here[3], here[5], here[4], narrower, wider), strict=True):
                counts[name] += amount
        lines.append(row(f"{title}, after the client", counts))
    if not all(seen.values()) or len(seen) != 4:
        fail(f"the cases are too weak: {seen}")
    wrong = ["V", "V 1 0 0 1", "V 1 2 0 1 0 0 0 0 0 1 1 1 0 0", "D", "Z 0", "Y 0 0 0 0 1 1 1 0 0 7", "G 0 0 0 1 5 1 1 1 0 0", "Q 0 0 0 0 1 1 1 0 0"]
    if refused := [r for r in program.ask(wrong, program.path.parent / "wrong.tix") if r != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, *(f"{name}: {n}" for name, n in seen.items()), f"refused: {len(wrong)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones

def points(bits: int) -> Family:
    return new_family(bits, tuple(new_block(bits, tuple(range(bits)), tuple(fixed(x, k >> x & 1) for x in range(bits))) for k in range(1 << bits)))


def orders(answers: Sequence[Answer]) -> list[Answer]:
    """Each answer with its blocks the other way round, and the list too"""
    return [(p[::-1], k) for p, k in reversed(answers)]


@dataclass(frozen=True)
class Asked:
    """One input, and the ways that count it: a name, a letter, and the answers that are given"""
    name: str
    of: Account
    credit: int
    ways: tuple[tuple[str, str, tuple[Answer, ...] | None], ...]

    def requests(self) -> Iterator[tuple[str, str, str, frozenset[Members]]]:
        for title, letter, answers in self.ways:
            denied = {tuple(sorted(p)) for p, k in answers or () if k}
            yield title, letter, request(letter, self.of.family, WHOLE, self.credit, answers), frozenset(q for q in (tuple(sorted(p)) for p, k in answers or () if not k) if q not in denied)


def pairs(of: Account) -> tuple[list[Answer], list[Answer]]:
    every = [(c, of.shared(c)) for c in combinations(of.everyone, 2)]
    return [a for a in every if not a[1]], [a for a in every if a[1]]


def inputs() -> Iterator[Asked]:
    family = {item.name: item.family for item in earlier_loads()}
    after: tuple[tuple[str, str, None], ...] = (("CA37G", "G", None), ("with the ledger", "Y", None))
    for name, credit in (("12 rings", 0), ("12 rings", 100), ("12 rings", PLENTY), ("12 fives in which four share something", PLENTY), ("16 fours with a common triple", PLENTY),
                         ("the same with long hidden names", PLENTY), ("9 blocks that all share something", 60)):
        yield Asked(f"{name}, after the client with {'all it wants' if credit == PLENTY else f'credit {credit}'}", new_account(family[name], False), credit, after)
    rings, same, apart = new_account(family["12 rings"], False), new_account(planes(9), False), new_account(points(6), False)
    zeros, others = pairs(rings)
    yield Asked("12 rings, answers given", rings, 0, (("CA37G", "D", None), ("no answer", "V", ()), ("20 zeros", "V", tuple(random.Random(3821).sample(zeros, 20))), ("all zeros", "V", tuple(zeros)),
                ("all zeros, other order", "V", tuple(orders(zeros))), ("all zeros, and a false 0 beside each other answer", "V", (*zeros, *others, *((p, 0) for p, _ in others)))))
    shared = pairs(same)[1]
    yield Asked("9 blocks that all share something, answers given", same, 0, (("CA37G", "D", None), ("no answer", "V", ()), ("36 positive answers, and a false 0 beside each", "V", (*shared, *((p, 0) for p, _ in shared)))))
    none = pairs(apart)[0]
    yield Asked("64 blocks that share nothing, answers given", apart, 0, (("CA37G", "D", None), ("no answer", "V", ()), ("100 zeros", "V", tuple(random.Random(3822).sample(none, 100))), ("all zeros", "V", tuple(none))))


def ending(asked: Asked, title: str, letter: str, line: str, known: frozenset[Members] | None) -> list[str]:
    """The limits before the count and after it, the client's solves, and those of the count, the empty ones, and the known answers that were used"""
    numbers = [int(n) for n in line.split()]
    client, count = (numbers[:3], numbers[3:10]) if letter in "GYZ" else (None, numbers)
    union = asked.of.union
    if not count[0] <= union <= count[1] or count[2] and count[0] != count[1]:
        fail(f"{asked.name}, {title}: {line}, and the number is {union}")
    if known is not None:
        want = Count(asked.of, known, (client[0], client[1]) if client else None).turns(WHOLE).told()
        if count != want:
            fail(f"{asked.name}, {title}: {count}, and the model says {want}")
    return [f"{client[0]}-{client[1]}" if client else "-", str(client[2]) if client else "-", str(count[0]) if count[0] == count[1] else f"{count[0]}-{count[1]}", *map(str, count[3:6])]


ENTERED: Final = ("apart", "at'45'place", "any'45'of", "change'45'at", "denied")     # as the compiler writes `apart`, `at-place` and so on


def counted(program: Program) -> list[str]:
    lines = ["what one request does. nothing: how many of the solves found nothing. used: known answers. asked: how often the view was asked. places: how many places were passed while rows and cells were looked for.",
             "thirds: how many lists of third blocks were looked at. changed: places passed to make the view. denied: answers compared with others. joins: of two blocks, the client's too",
             "input | blocks | the number | way | limits before | client's solves | limits | solves | nothing | used | asked | places | thirds | changed | denied | joins"]
    for asked in inputs():
        for title, letter, text, known in asked.requests():
            line, ticks = program.work(text)
            if letter == "Y":
                more = program.ask(["Z" + text[1:]], program.path.parent / "view.tix")[0]
                first, count, said = told_apart([int(n) for n in more.split()])
                if line.split() != [str(n) for n in (*first, *count)]:
                    fail(f"{asked.name}: {line}, and then {more}")
                known = frozenset(tuple(sorted(len(asked.of.everyone) - 1 - m for m in z)) for z in said)
            view = program.functions(ticks, "CA38H.View")
            if not set(ENTERED) <= set(view):
                fail(f"the view's functions have other names: {sorted(view)}")
            lines.append(" | ".join(map(str, [asked.name, len(asked.of.everyone), asked.of.union, title, *ending(asked, title, letter, line, known),
                                              *(view[f] for f in ENTERED), program.functions(ticks, "CA27F.Union")["joint"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

HEAP: Final = "-M2g"                                       # no run may hold more, and `timed` stops one after 60 s


def measured(program: Path, rounds: int, raw: Path) -> None:
    jobs: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for asked in inputs():
        for title, letter, text, _ in asked.requests():
            line = subprocess.run([program, "+RTS", HEAP, "-RTS"], input=f"{text}\n", capture_output=True, text=True, check=True, timeout=60).stdout.strip()
            ending(asked, title, letter, line, None)
            jobs.append((asked.name, title, [text], [line]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, title): [] for name, title, _, _ in jobs}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "input", "way", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):                   # the first one is a warm-up
            for name, title, lines, want in random.Random(turn).sample(jobs, len(jobs)):
                sample = timed(program, lines, want, HEAP)
                if turn:
                    taken[name, title].append(sample)
                    table.writerow([turn, name, title, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"a whole process for one request, reading and printing included; one warm-up, then {rounds} rounds in mixed order; none was stopped by the limits of 60 s and 2 GB")
    print("live: the most that a collection saw in one more run with -G1 -A64k")
    print("input | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, title, lines, want in jobs:
        runs = taken[name, title]
        print(f"{name} | {title} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {timed(program, lines, want, HEAP, '-G1', '-A64k').live:.2f}")


def build(root: Path, *flags: str) -> Program:
    for part in ("src", "clients", "ca38h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *flags, "Main.agda"], cwd=root / "ca38h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return new_program(root / "out" / "Main", root / "ca38h" / ".hpc")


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
            print("ca38h: ok")
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name)).path, int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
