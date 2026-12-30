#!/usr/bin/env python3
"""Step CA35D: the exact number of a union from pairs and triples, if of any four blocks three share nothing. The verdicts are compared
with an account that lists the rows of each block, for every family of five of the 49 images that blocks have on three bits, and for others.
CA34H's test and CA33F's client run beside it, and what the program does is counted and timed (doc/reports/REPORT-CA35D.md). Run by hand;
the study's check covers agda/clients/CA35D and agda/test/refused/CA35D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35d/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35d/run.py record'         the same, but write agda/ca35d/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35d/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. Blocks, some of the families, and the reading of
counts and times are those of CA33R's and CA34H's run.py. Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from dataclasses import dataclass
from functools import reduce
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca35d" / "recorded.txt"
MALFORMED: Final = ("t", "t 0", "t 0 0 1 1 1 1 1", "t 0 0 2 1 1 1 1 0", "t 0 0 1 1 1 1 1 5 0", "l 0 1 1 1 1 1 0", "t 0 0 1 1 1 0 0 7", "q 0 0 1 1 1 0 0")

type Row = tuple[int, ...]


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


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


_client, _graphs = loaded("ca33r"), loaded("ca34h")

fixed: Callable[[int, int], Condition] = _client.Fixed
related: Callable[[bool, int, int], Condition] = _client.Related
block: Callable[[int, tuple[int, ...], tuple[Condition, ...]], Block] = _client.Block
family_of: Callable[[int, tuple[Block, ...]], Family] = _client.Family
load: Callable[[str, Family, tuple[int, ...], int], Load] = _client.Load
small: Callable[[random.Random], Iterator[Family]] = _client.small
client_loads: Callable[[], Iterator[Load]] = _client.loads
wheel: Callable[[int, int], Load] = _graphs.wheel
timed: Callable[..., Sample] = _client.timed
spread: Callable[[list[float]], str] = _client.spread
LIMIT: Final[float] = _client.LIMIT
HEAP: Final[str] = _client.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35d: {message}")


def everything(family: Family) -> int:
    """Enough for all pairs and triples"""
    return comb(len(family.blocks), 2) + comb(len(family.blocks), 3)


def request(engine: str, family: Family, period: int = 0, parts: tuple[int, ...] = ()) -> str:
    return " ".join([engine, *map(str, (period, len(parts), *parts, family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers())))])


# ---------------------------------------------------------------------------------------------------------------------
# What is printed

@dataclass(frozen=True)
class Known:
    number: int

    def __str__(self) -> str:
        return str(self.number)


@dataclass(frozen=True)
class Named:
    """The four blocks, by their names, and how many more such groups there are"""
    four: tuple[int, ...]
    more: int

    def __str__(self) -> str:
        return f"{self.more + 1} group{'s' * (self.more > 0)} of four"


@dataclass(frozen=True)
class Lacking:
    pairs: int
    triples: int

    def __str__(self) -> str:
        return f"lacks {self.pairs} pairs and {self.triples} triples"


type Verdict = Known | Named | Lacking


@dataclass(frozen=True)
class Twice:
    """This step's verdict, the answers that were given to what it lacks, and a verdict after them"""
    first: Verdict
    given: int
    last: Verdict


@dataclass(frozen=True)
class Client:
    """What CA33F's client knows and has paid, and then CA34H's verdict for its ledger and this step's"""
    low: int
    high: int
    paid: int
    before: Verdict
    now: Twice


def a_verdict(numbers: Iterator[int]) -> Verdict:
    match next(numbers):
        case 0:
            return Known(next(numbers))
        case 1:
            return Named(tuple(next(numbers) for _ in range(4)), next(numbers))
        case 2:
            return Lacking(next(numbers), next(numbers))
        case other:
            fail(f"no verdict: {other}")


def all_read[T](line: str, reader: Callable[[Iterator[int]], T]) -> T:
    numbers = iter([int(n) for n in line.split()])
    found = reader(numbers)
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return found


def twice(numbers: Iterator[int]) -> Twice:
    return Twice(a_verdict(numbers), next(numbers), a_verdict(numbers))


def client(numbers: Iterator[int]) -> Client:
    return Client(next(numbers), next(numbers), next(numbers), a_verdict(numbers), twice(numbers))


# ---------------------------------------------------------------------------------------------------------------------
# From rows

@dataclass(frozen=True)
class Account:
    """How many tuples there are, the most blocks that one tuple is in, and what four blocks CA34H's and this step's test must name if all is
    answered. A block's name counts from the newest one."""
    union: int
    deepest: int
    before: Named | None
    now: Named | None

    def kind(self) -> str:
        if self.before is None:
            return KINDS[0]
        return KINDS[1] if self.now is None else KINDS[2] if self.deepest <= 3 else KINDS[3]


KINDS: Final = ("of any four, two share nothing", "not so, but of any four, three share nothing", "neither, but no four share a tuple", "some four share a tuple")


def account(images: Sequence[int]) -> Account:
    """Each image is a set of tuples, one bit for each. The oldest block is the first one."""
    names = images[::-1]
    size = range(len(names))
    near = [[bool(a & b) for b in names] for a in names]
    fours = [f for f in combinations(size, 4) if all(near[a][b] for a, b in combinations(f, 2))]
    still = [f for f in fours if all(names[a] & names[b] & names[c] for a, b, c in combinations(f, 3))]

    def named(some: Sequence[tuple[int, ...]]) -> Named | None:
        """The first one, with the newest blocks, and how many more there are"""
        return Named(some[0][::-1], len(some) - 1) if some else None
    union = reduce(lambda a, b: a | b, names, 0)
    at_least = [0] * 4
    for image in names:
        at_least = [at_least[0] | image, *(at_least[k] | at_least[k - 1] & image for k in (1, 2, 3))]
    return Account(union.bit_count(), sum(bool(some) for some in at_least), named(fours), named(still))


def wanted(of: Account, named: Named | None) -> Verdict:
    return named or Known(of.union)


# ---------------------------------------------------------------------------------------------------------------------
# All images on three bits

type Image = int    # one bit for each of the eight tuples


def images() -> dict[Image, Block]:
    """Every image that isn't empty, with a block that has it"""
    rows = list(product((0, 1), repeat=3))
    conditions = [fixed(x, b) for x in range(3) for b in (0, 1)] + [related(d, x, y) for x, y in combinations(range(3), 2) for d in (False, True)]

    def image(says: tuple[Condition, ...]) -> Image:
        return sum(1 << i for i, row in enumerate(rows) if all(c.holds(row) for c in says))
    found = dict[Image, Block]()
    for many in range(4):
        for says in combinations(conditions, many):
            if (shown := image(says)) and shown not in found:
                found[shown] = block(3, (0, 1, 2), says)
    return found


def families_of_five(of: Sequence[Image]) -> Iterator[tuple[tuple[int, ...], int]]:
    """One family for all that differ by the order of the bits, by opposite bits or by the order of the blocks, and how many these are. It is
    the first of them, so its first blocks are the first of theirs too. That is used to find them."""
    rows = list(product((0, 1), repeat=3))
    turned = list[list[int]]()
    for order in permutations(range(3)):
        for opposite in product((0, 1), repeat=3):
            to = [rows.index(tuple(row[order[k]] ^ opposite[k] for k in range(3))) for row in rows]
            turned.append([of.index(sum(1 << to[i] for i in range(8) if image >> i & 1)) for image in of])

    def grown(family: tuple[int, ...]) -> Iterator[tuple[tuple[int, ...], int]]:
        same = 0
        for turn in turned:
            other = tuple(sorted(turn[i] for i in family))
            if other < family:
                return
            same += other == family
        if len(family) == 5:
            yield family, len(turned) // same
            return
        for i in range(family[-1] if family else 0, len(of)):
            yield from grown((*family, i))
    yield from grown(())


# ---------------------------------------------------------------------------------------------------------------------
# Compared

COLUMNS: Final = ("families", "CA34H", "this test", "the client's limits don't meet", "the client's solves", "all solves")
AFTER: Final = ("CA34H", "this test", "the limits meet", "this test, and they don't meet", "with further solves", "these further solves")


def side_by_side(program: Program, requests: list[str]) -> list[str]:
    """Four processes. Each writes its own counts, which nobody reads."""
    size = len(requests) // 4 + 1
    with ThreadPoolExecutor(4) as pool:
        return [line for lines in pool.map(lambda k: program.ask(requests[k * size:(k + 1) * size], program.path.parent / f"all{k}.tix"), range(4)) for line in lines]


def checked(family: Family, of: Account, before: Twice, now: Twice, clients: list[Client]) -> None:
    if (before.first, before.given) != (now.first, now.given) or before.last != wanted(of, of.before) or now.last != wanted(of, of.now):
        fail(f"{family}: {before}, {now}, and not {of}")
    for c in clients:
        if not c.low <= of.union <= c.high or isinstance(c.before, Known) and c.now.first != c.before or isinstance(c.now.first, Known) and c.now.first != Known(of.union) or type(c.now.last) is not type(now.last) or isinstance(c.now.last, Known) and c.now.last != now.last:
            fail(f"{family}: {c}, and not {of}")
        if isinstance(c.now.first, Named) and not isinstance(now.last, Named):
            fail(f"{family}: {c} names four, but {of}")


def compared(program: Program) -> list[str]:
    shown = images()
    of_three = list(shown)
    five = [(family_of(3, tuple(shown[of_three[i]] for i in chosen)), account([of_three[i] for i in chosen]), many) for chosen, many in families_of_five(of_three)]

    def as_bits(family: Family) -> list[int]:
        rows = {row: 1 << i for i, row in enumerate(product((0, 1), repeat=family.positions))}
        return [sum(rows[row] for row in b.tuples()) for b in family.blocks]
    others = [(f, account(as_bits(f)), 1) for f in small(random.Random(33))]
    lines = [f"{len(of_three)} images on three bits, none of them empty. All {sum(many for _, _, many in five)} families of five, by one of each {len(five)} that don't only differ by the order or the opposite of bits, or by order.",
             "The other families have up to 6 blocks. CA34H, this test: a number, both with an answer to each question that this test asks for. The client is CA33F's, with all solves that it wants.",
             "all solves: the pairs and triples that this test asks for, if no question was answered before",
             " | ".join(["", *COLUMNS])]
    later = ["The same tests for the ledger of a client that may take only a part of all solves. With further solves: this test has a number after them, and the client's limits didn't meet.", " | ".join(["", *AFTER])]
    for title, asked in (("five blocks on three bits", five), ("others", others)):
        texts = {e: [request(e, f) for f, _, _ in asked] for e in "ht"} | {str(k): [request("l", f, 0, (everything(f) // k,)) for f, _, _ in asked] for k in (1, 2, 4)}
        found = {e: side_by_side(program, t) for e, t in texts.items()}
        table, partly = Counter[tuple[str, str]](), Counter[tuple[str, str]]()
        for i, (family, of, many) in enumerate(asked):
            before, now = all_read(found["h"][i], twice), all_read(found["t"][i], twice)
            clients = {k: all_read(found[k][i], client) for k in "124"}
            checked(family, of, before, now, list(clients.values()))
            end, exact = clients["1"], isinstance(now.last, Known)
            for name, amount in zip(COLUMNS, (1, isinstance(before.last, Known), exact, end.low < end.high, end.paid, now.given), strict=True):
                table[of.kind(), name] += many * amount
            for k, c in clients.items():
                for name, amount in zip(AFTER, (isinstance(c.before, Known), isinstance(c.now.first, Known), c.low == c.high, isinstance(c.now.first, Known) and c.low < c.high, exact and c.low < c.high,
                                                c.now.given * (exact and c.low < c.high)), strict=True):
                    partly[k, name] += many * amount
        lines += [" | ".join([f"{title}, {kind}", *(str(table[kind, name]) for name in COLUMNS)]) for kind in KINDS]
        later += [" | ".join([f"{title}, 1/{k} of all solves", *(str(partly[k, name]) for name in AFTER)]) for k in "124"]
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, *later, f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones. The numbers are worked out by hand, not from rows.

def triangles(many: int, crossed: bool) -> Load:
    """Four bits say in which region a tuple is. In each region there are three blocks: x is 0, y is 0, and x and y differ. One block more says that a further bit is 1, or nothing."""
    width, free = 11, 5

    def of(*says: Condition) -> Block:
        return block(width, tuple(range(width)), says)
    blocks = tuple(of(*(fixed(k, region >> k & 1) for k in range(4)), c) for region in range(many) for c in (fixed(4, 0), fixed(5, 0), related(True, 4, 5)))
    inside = many * 3 * 2 ** free
    return load(f"{many} triangle{'s' * (many > 1)} and {'a block that crosses them' if crossed else 'a block that shows everything'}", family_of(width, (*blocks, of(*((fixed(6, 1),) if crossed else ())))), (0,) * (len(blocks) + 1),
                inside + 2 ** (width - 1) - inside // 2 if crossed else 2 ** width)


def no_three(many: int) -> Load:
    """Each two share something, but no three. For each round there are two bits, and each block says one of three things about them: x is 0, y is 0, or x and y differ. Three blocks share
    nothing if they say all three in some round. There are rounds until this is so for any three."""
    rng = random.Random(35)
    rounds = list[list[int]]()
    left = set(combinations(range(many), 3))
    while left:
        said = max(([rng.randrange(3) for _ in range(many)] for _ in range(20)), key=lambda s: sum(len({s[a], s[b], s[c]}) == 3 for a, b, c in left))
        rounds.append(said)
        left = {t for t in left if len({said[i] for i in t}) < 3}
    width = 2 * len(rounds)

    def says(k: int, what: int) -> Condition:
        return related(True, 2 * k, 2 * k + 1) if what == 2 else fixed(2 * k + what, 0)
    blocks = tuple(block(width, tuple(range(width)), tuple(says(k, said[i]) for k, said in enumerate(rounds))) for i in range(many))
    shared = sum(2 ** sum(said[a] == said[b] for said in rounds) for a, b in combinations(range(many), 2))
    return load(f"{many} blocks, each two share something and no three", family_of(width, blocks), (0,) * many, many * 2 ** len(rounds) - shared)


def in_a_row() -> Load:
    says = (fixed(0, 0), related(False, 0, 1), related(False, 1, 2), fixed(2, 1))
    return load("four in a row", family_of(3, tuple(block(3, (0, 1, 2), (c,)) for c in says)), (0,) * 4, 8)


def beside(planes: Load) -> Load:
    """One bit more: where it is 0 are the planes, and where it is 1 a triangle and a block that crosses it. These have 11 bits, so one of the 12 is free there."""
    other = triangles(1, True)

    def within(side: int, item: Load) -> tuple[Block, ...]:
        return tuple(block(13, tuple(range(13)), (*b.says, fixed(12, side))) for b in item.family.blocks)
    blocks = (*within(0, planes), *within(1, other))
    return load("these planes beside a triangle and a block that crosses it", family_of(13, blocks), (0,) * len(blocks), planes.union + 2 * other.union)


PLANES: Final = "14 + 13 + 13 planes"


def loads() -> Iterator[Load]:
    earlier = {item.name: item for item in client_loads()}
    yield earlier[PLANES]
    yield beside(earlier[PLANES])
    yield triangles(13, True)
    yield triangles(13, False)
    yield triangles(1, True)
    yield no_three(12)
    yield no_three(24)
    yield wheel(20, 4)
    yield earlier["40 blocks with two images"]
    yield earlier["odd sums"]
    yield in_a_row()


WAYS: Final = {"H": "CA34H, nothing solved", "T": "this test, nothing solved", "h": "CA34H, all solved", "t": "this test, all solved", "c": "CA33F's client", "l": "CA33F's client, then both tests"}


def asked_of(item: Load, engines: str) -> list[tuple[str, str]]:
    """For the client, enough for all pairs and triples. A look after as many solves as there are further blocks"""
    return [(e, request(e, item.family, len(item.family.blocks) - 1, (everything(item.family),))) for e in engines]


def ending(item: Load, engine: str, line: str) -> tuple[str, str, int]:
    """The limits, the verdicts and the solves"""
    limits, verdicts, paid = "-", list[Verdict](), 0
    match engine:
        case "H" | "T":
            verdicts = [all_read(line, a_verdict)]
        case "h" | "t":
            seen = all_read(line, twice)
            verdicts, paid = [seen.last], seen.given
        case "c":
            low, high, paid = all_read(line, lambda n: (next(n), next(n), next(n)))
            limits = f"{low}-{high}"
        case _:
            end = all_read(line, client)
            low, high, paid, verdicts = end.low, end.high, end.paid + end.now.given, [end.before, end.now.first, end.now.last]
            limits = f"{low}-{high}"
    if limits != "-" and not low <= item.union <= high or any(isinstance(v, Known) and v.number != item.union for v in verdicts):
        fail(f"{item.name}, {WAYS[engine]}: {line}; the number is {item.union}")
    return limits, "; ".join(map(str, verdicts)) or "-", paid


def counted(program: Program) -> list[str]:
    lines = ["what one request does. All pairs are tested by position first; the client may solve all pairs and triples",
             "cells: looked up in the ledger; triples: how often what is certain of a triple is asked for; fours: groups of four neighbours that were looked into. After the client: CA34H's verdict, this one, and this one after the",
             "solves that it lacks. These are paid too. Where CA34H names four, it doesn't read the triples. So their answers are given, but never worked out.",
             "request | the number | way | limits | verdict | paid | cells | triples | fours"]
    for item in loads():
        for engine, text in asked_of(item, "HThtcl"):
            answer, ticks = program.work(text)
            limits, verdict, paid = ending(item, engine, answer)
            ledger = program.functions(ticks, "CA30R.Ledger")
            lines.append(" | ".join(map(str, [item.name, item.union, WAYS[engine], limits, verdict, paid, ledger["look"], ledger["certain"], program.functions(ticks, "CA35D.Triples")["with'45'first"] if engine in "Ttl" else "-"])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for item in loads():
        for engine, text in asked_of(item, "HThtc"):
            answer = subprocess.run([str(program)], input=text, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            ending(item, engine, answer)
            plan.append((item.name, WAYS[engine], [text], [answer]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, way): [] for name, way, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 7 % len(plan)
            for name, way, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, way].append(sample)
                    table.writerow([turn, name, way, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, way, requests, want in plan:
        runs: Sequence[Sample] = taken[name, way]
        try:
            live = f"{timed(program, requests, want, '-G1', '-A64k', '-F0.1').live:.2f}"
        except subprocess.TimeoutExpired:
            live = f"stopped at {LIMIT:.0f} s"
        print(f"{name} | {way} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca35d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca35d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = _client.Program(root / "out" / "Main", root / "ca35d" / ".hpc")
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
