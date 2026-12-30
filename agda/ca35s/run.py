#!/usr/bin/env python3
"""Step CA35S: CA33F's client with CA35D's test. An account from the rows of the blocks says which numbers are possible, looks at each question that is
paid, and compares with the client alone. What the program does is counted and timed (doc/reports/REPORT-CA35S.md). Run by hand; the study's check
covers agda/clients/CA35S and agda/test/refused/CA35S only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35s/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35s/run.py record'         the same, but write agda/ca35s/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35s/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. The families and the account from rows are those of CA35D's
run.py, and the account's ledger is that of CA35K's. Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from itertools import combinations, product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca35s" / "recorded.txt"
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


_triples, _queue = loaded("ca35d"), loaded("ca35k")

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
truth: Final[Callable[[Family], object]] = _queue.truth
new_ledger: Final[Callable[[object], Ledger]] = _queue.Ledger
new_program: Final[Callable[[Path, Path], Program]] = _triples._client.Program
timed: Final[Callable[..., Sample]] = _triples.timed
spread: Final[Callable[[list[float]], str]] = _triples.spread
LIMIT: Final[float] = _triples.LIMIT
HEAP: Final[str] = _triples.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35s: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What is asked, and what is printed

def request(engine: str, family: Family, budget: int, parts: tuple[int, ...], period: int = 0) -> str:
    return " ".join([engine, *map(str, (period, budget, family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers()), len(parts), *parts))])


@dataclass(frozen=True)
class Seen:
    """After a part of the credit: the client's own limits, those with the verdict, the probes, and what is left"""
    own: tuple[int, int]
    low: int
    high: int
    probes: int
    left: int

    @property
    def known(self) -> bool:
        return self.low == self.high


@dataclass(frozen=True)
class Answer:
    seen: tuple[Seen, ...]
    number: int | None          # the verdict's, if it was asked for
    named: Members | None       # or four blocks that it names
    paid: tuple[Members, ...]   # the earliest first, if they were asked for

    @property
    def end(self) -> Seen:
        return self.seen[-1]


def answer(line: str, parts: int, in_full: bool) -> Answer:
    """in_full: with the verdict in the end and what was paid, as for a big letter"""
    numbers = iter([int(n) for n in line.split()])

    def some(many: int) -> tuple[int, ...]:
        return tuple(next(numbers) for _ in range(many))
    seen = list[Seen]()
    for _ in range(parts):
        low, high, *rest = some(6)
        seen.append(Seen((low, high), *rest))
    number: int | None = None
    named: Members | None = None
    paid: tuple[Members, ...] = ()
    if in_full:
        match next(numbers):
            case 0:
                number = next(numbers)
            case 1:
                named = some(4)
            case 2:
                pass
            case other:
                fail(f"no verdict: {other}")
        paid = tuple(some(2 + next(numbers)) for _ in range(next(numbers)))
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return Answer(tuple(seen), number, named, paid)


# ---------------------------------------------------------------------------------------------------------------------
# Compared

COLUMNS: Final = ("families", "the client's solves", "its limits meet", "with the verdict, no probe", "with probes", "probes", "families with probes", "known by the client with probes and by the test alone", "there the client pays, with probes", "there the test alone pays",
                  "limits meet, and the client pays less than the test alone", "limits meet, and the test alone pays less")


def looked_at(family: Family, of: Account, got: Answer, who: str) -> None:
    """Nothing is paid that the ledger tells already, and nothing twice. The number is between the limits."""
    ledger = new_ledger(truth(family))
    for members in got.paid:
        if not ledger.open(members):
            fail(f"{family}, {who}: {members} tells nothing; {got}")
        ledger.solve(members)
    if len({frozenset(m) for m in got.paid}) != len(got.paid):
        fail(f"{family}, {who}: something is paid twice; {got}")
    for old, new in zip(got.seen, got.seen[1:]):
        if not old.own[0] <= new.own[0] <= new.own[1] <= old.own[1]:
            fail(f"{family}, {who}: the limits get wider; {got}")
    if any(not s.own[0] <= s.low <= of.union <= s.high <= s.own[1] for s in got.seen) or got.number not in (None, of.union):
        fail(f"{family}, {who}: the number is {of.union}; {got}")


def in_parts(total: int, rng: random.Random) -> tuple[int, ...]:
    cuts = sorted(rng.randrange(total + 1) for _ in range(rng.randrange(4)))
    return tuple(b - a for a, b in zip((0, *cuts), (*cuts, total)))


def checked(family: Family, of: Account, credit: int, budget: int, alone: Answer, unprobed: Answer, both: Answer, test: Answer, some: Answer, parts: Answer) -> None:
    """All with the whole credit. `some` and `parts` have a smaller budget and the same credit."""
    for who, got in (("no probes", unprobed), ("with probes", both), ("the test alone", test), ("some probes", some), ("in parts", parts)):
        looked_at(family, of, got, who)
        spent = credit - got.end.left
        if spent != len(got.paid):
            fail(f"{family}, {who}: {spent} solves for {len(got.paid)} questions; {got}")
        if not got.end.known and got.end.probes < (budget if who in ("some probes", "in parts") else 0 if who == "no probes" else credit) and got.end.left and of.now is None:
            fail(f"{family}, {who}: of any four blocks three share nothing, but there is no number: {got}")
    if (alone.end.own, alone.end.left) != (unprobed.end.own, unprobed.end.left) or unprobed.end.probes:
        fail(f"{family}: without a budget it isn't the client alone: {alone}, {unprobed}")
    if both.paid[:len(unprobed.paid)] != unprobed.paid or some.paid[:len(unprobed.paid)] != unprobed.paid:
        fail(f"{family}: the client's questions don't come first: {unprobed}, {both}")
    if some.end.probes > budget or (some.end, some.paid) != (parts.end, parts.paid):
        fail(f"{family}: the parts matter: {some}, {parts}")


def compared(program: Program) -> list[str]:
    shown, rng = images(), random.Random(3500)
    of_three = list(shown)
    five = [(family_of(3, tuple(shown[of_three[i]] for i in chosen)), account([of_three[i] for i in chosen]), many) for chosen, many in families_of_five(of_three)]

    def as_bits(family: Family) -> list[int]:
        rows = {row: 1 << i for i, row in enumerate(product((0, 1), repeat=family.positions))}
        return [sum(rows[row] for row in b.tuples()) for b in family.blocks]
    others = [(f, account(as_bits(f)), 1) for f in small(random.Random(33))]
    lines = [f"compared: {len(five)} families of five blocks that stand for all {sum(m for _, _, m in five)} on three bits, and {len(others)} others with up to 6 blocks.",
             "Each with the client alone, with no probes, with probes, with a budget of 0 to 2 for them, with the same credit in parts, and the test alone. Each question that is paid tells something, and none is paid twice",
             "known: the families of which the number is known in the end. The last two columns: families of which the test alone knows the number, and the limits of the client alone meet",
             " | ".join(["", *COLUMNS])]
    for title, asked in (("five blocks on three bits", five), ("others", others)):
        credit = [everything(f) + 1 for f, _, _ in asked]
        budgets = [rng.randrange(3) for _ in asked]
        parts = [in_parts(c, rng) for c in credit]

        def ask(engine: str, budget: Sequence[int], given: Sequence[tuple[int, ...]]) -> list[Answer]:
            lines = side_by_side(program, [request(engine, f, b, p) for (f, _, _), b, p in zip(asked, budget, given, strict=True)])
            return [answer(line, len(p), engine in "CT") for line, p in zip(lines, given, strict=True)]
        whole = [(c,) for c in credit]
        none = [0] * len(asked)
        ways = [ask("o", none, whole), ask("C", none, whole), ask("C", credit, whole), ask("T", credit, whole), ask("C", budgets, whole), ask("C", budgets, parts)]
        table = Counter[str]()
        for (family, of, many), c, b, alone, unprobed, both, test, some, divided in zip(asked, credit, budgets, *ways, strict=True):
            checked(family, of, c, b, alone, unprobed, both, test, some, divided)
            own, all_test = c - alone.end.left, len(test.paid)
            meets = alone.end.own[0] == alone.end.own[1]
            for name, amount in zip(COLUMNS, (1, own, meets, unprobed.end.known, both.end.known, both.end.probes, both.end.probes > 0, both.end.known and test.end.known, len(both.paid) * (both.end.known and test.end.known), all_test * (both.end.known and test.end.known),
                                              meets and test.end.known and own < all_test, meets and test.end.known and all_test < own), strict=True):
                table[name] += many * amount
        lines.append(" | ".join([title, *(str(table[c]) for c in COLUMNS)]))
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones. The numbers are worked out by hand, not from rows.

ONE_PROBE: Final[tuple[tuple[Condition, ...], ...]] = ((fixed(0, 0),), (fixed(0, 1),), (fixed(1, 0),), (fixed(2, 0),), (related(False, 0, 1), related(True, 0, 2)))
OPEN_FOUR: Final[tuple[tuple[Condition, ...], ...]] = ((fixed(0, 0),), (fixed(1, 0),), (related(False, 0, 2),), (related(True, 0, 2),), (fixed(0, 0), related(False, 1, 2)))


def side_by_side_regions(open_ones: int, others: int) -> Load:
    """Four bits say in which region a tuple is, and three more what is there. In each region there are five blocks. In a region that is open, four of them share too much. In the others
    one probe is needed. The two families are among the shortest that the comparison found, and they show all eight tuples."""
    width = 7

    def region(k: int, says: tuple[tuple[Condition, ...], ...]) -> tuple[Block, ...]:
        where = tuple(fixed(3 + i, k >> i & 1) for i in range(4))
        return tuple(block(width, tuple(range(width)), (*where, *cs)) for cs in says)
    blocks = tuple(b for k in range(open_ones + others) for b in region(k, OPEN_FOUR if k < open_ones else ONE_PROBE))
    name = f"{others} regions, one probe for each" if open_ones == 0 else f"the same, and {open_ones} more in which four share too much"
    return load(name, family_of(width, blocks), (0,) * len(blocks), 8 * (open_ones + others))


def loads() -> Iterator[Load]:
    yield side_by_side_regions(0, 12)
    yield side_by_side_regions(1, 12)
    yield from earlier_loads()


@dataclass(frozen=True)
class Way:
    name: str
    engine: str
    budget: int | None      # None: enough for all


WAYS: Final = (Way("CA33F's client", "o", 0), Way("the client, no probes", "c", 0), Way("the client, then up to 8 probes", "c", 8), Way("the client, then probes", "c", None), Way("the test alone", "t", None))


def asked_of(item: Load, way: Way) -> str:
    """The credit is one more than all pairs and triples. A look after as many solves as there are further blocks"""
    enough = everything(item.family) + 1
    return request(way.engine, item.family, enough if way.budget is None else way.budget, (enough,), len(item.family.blocks) - 1)


def ending(item: Load, way: Way, line: str) -> tuple[str, str, int, int]:
    """The client's own limits, the limits with the verdict, the solves and the probes"""
    end = answer(line, 1, False).end
    if not end.own[0] <= end.low <= item.union <= end.high <= end.own[1]:
        fail(f"{item.name}, {way.name}: {line}; the number is {item.union}")
    return "-" if way.engine == "t" else f"{end.own[0]}-{end.own[1]}", f"{end.low}-{end.high}", everything(item.family) + 1 - end.left, end.probes


def verdict(program: Program, item: Load, way: Way) -> str:
    """What the test says of the ledger in the end. It is asked for in a further run that isn't counted."""
    if way.engine == "o":
        return "-"
    got = answer(program.ask([asked_of(item, way).replace(way.engine, way.engine.upper(), 1)], program.path.parent / "all.tix")[0], 1, True)
    if got.number not in (None, item.union):
        fail(f"{item.name}, {way.name}: the verdict is {got.number}; the number is {item.union}")
    return str(got.number) if got.number is not None else "four named" if got.named else "lacks some"


def counted(program: Program) -> list[str]:
    lines = ["what one request does. The credit is enough for all pairs and triples; pairs that share nothing are found by position first",
             "limits: the client's own; with the verdict: after CA35D's test on the ledger. solves: all that are paid, the probes too. cells: looked up in the ledger",
             "request | the number | way | limits | with the verdict | solves | probes | cells | the verdict on this ledger, not counted"]
    for item in loads():
        for way in WAYS:
            line, ticks = program.work(asked_of(item, way))
            lines.append(" | ".join(map(str, [item.name, item.union, way.name, *ending(item, way, line), program.functions(ticks, "CA30R.Ledger")["look"], verdict(program, item, way)])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for item in loads():
        for way in WAYS:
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
    for part in ("src", "clients", "ca35s"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca35s", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return new_program(root / "out" / "Main", root / "ca35s" / ".hpc")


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
