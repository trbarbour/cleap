#!/usr/bin/env python3
"""Step CA34S: CA33R's client, with a certificate that needs no classes: it ends with the number if of any four blocks two are apart.
Each answer is compared with an account that lists the rows of each block, after every number of solves, and with the clients of CA33F
and CA33R. What the program does is counted and timed (doc/reports/REPORT-CA34S.md). Run by hand; the study's check covers
agda/clients/CA34S and agda/test/refused/CA34S only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca34s/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34s/run.py record'         the same, but write agda/ca34s/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34s/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. Families, blocks and the reading of counts and times
are those of CA33R's run.py, and the graphs and wheels are those of CA34H's. Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from itertools import combinations, product
from math import comb
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca34s" / "recorded.txt"
MALFORMED: Final = ("s", "s 0", "s 0 0 1 1 1 1 1 0 0", "s 0 0 2 1 1 1 1 0 0 0", "s 0 0 1 1 1 1 1 5 0 0", "a 0 0 1 1 1 1 1 0 0 3", "s 0 0 1 1 1 1 1 0 0 0 7", "q 0 0 1 1 1 1 1 0 0 0")

type Row = tuple[int, ...]


# What this account uses of the earlier ones, with its types. They are loaded by their paths, so mypy can't see them there.

class Condition(Protocol):
    pass


class Block(Protocol):
    @property
    def says(self) -> tuple[Condition, ...]: ...
    def tuples(self) -> frozenset[Row]: ...


class Asked(Protocol):
    @property
    def parts(self) -> tuple[int, ...]: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...
    def everything(self) -> int: ...
    def text(self, asked: Asked, classes: tuple[int, ...]) -> str: ...


class Load(Protocol):
    @property
    def name(self) -> str: ...
    @property
    def family(self) -> Family: ...
    @property
    def classes(self) -> tuple[int, ...]: ...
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
block: Callable[[int, tuple[int, ...], tuple[Condition, ...]], Block] = _client.Block
family_of: Callable[[int, tuple[Block, ...]], Family] = _client.Family
asked: Callable[[str, bool, int, tuple[int, ...]], Asked] = _client.Asked
load: Callable[[str, Family, tuple[int, ...], int], Load] = _client.Load
small: Callable[[random.Random], Iterator[Family]] = _client.small
space: Callable[..., Family] = _client.space
client_loads: Callable[[], Iterator[Load]] = _client.loads
split: Callable[[int, random.Random], tuple[int, ...]] = _client.split
like: Callable[[int, frozenset[tuple[int, int]], int], Family] = _graphs.like
graphs: Callable[[random.Random, int], Iterator[tuple[int, frozenset[tuple[int, int]]]]] = _graphs.graphs
wheel: Callable[[int, int], Load] = _graphs.wheel
timed: Callable[..., Sample] = _client.timed
spread: Callable[[list[float]], str] = _client.spread
LIMIT: Final[float] = _client.LIMIT
HEAP: Final[str] = _client.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca34s: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What is printed

@dataclass(frozen=True)
class Counted:
    """The certificate has a number."""
    number: int

    def __str__(self) -> str:
        return str(self.number)


@dataclass(frozen=True)
class Refused:
    """The blocks that are named, by their names: two of one class, or four of which any two share something"""
    named: tuple[int, ...]

    def __str__(self) -> str:
        return f"refused, names {len(self.named)}"


@dataclass(frozen=True)
class Waits:
    needs: int
    what: str

    def __str__(self) -> str:
        return f"{self.needs} {self.what} to go"


type Certificate = Counted | Refused | Waits


@dataclass(frozen=True)
class Seen:
    """What is printed after each part"""
    low: int
    high: int
    paid: int
    left: int
    certificate: Certificate | None


WAYS: Final = {"c": "CA33F", "r": "classes given", "s": "no classes", "a": "no classes, made again", "v": "CA34H's whole verdict"}
CHOICES: Final = {False: "all earlier", True: "those that gain"}


def a_certificate(numbers: Iterator[int], engine: str) -> Certificate:
    match next(numbers):
        case 0:
            return Counted(next(numbers))
        case 1:
            return Refused(tuple(next(numbers) for _ in range(2 if engine == "r" else 4)))
        case 2:
            return Waits(next(numbers), "questions" if engine == "r" else "pairs")
        case 3 if engine != "r":
            return Waits(next(numbers), "triples")
        case other:
            fail(f"no certificate: {other}")


def seen_after(engine: str, ask: Asked, line: str) -> list[Seen]:
    numbers = iter([int(n) for n in line.split()])
    found = [Seen(next(numbers), next(numbers), next(numbers), next(numbers), a_certificate(numbers, engine) if engine in "rsa" else None) for _ in range(len(ask.parts) + 1)]
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return found


# ---------------------------------------------------------------------------------------------------------------------
# Compared

@dataclass(frozen=True)
class Account:
    """From the rows of each block. A block's name counts from the newest one."""
    family: Family
    title: str
    union: int
    images: tuple[frozenset[Row], ...]
    near: frozenset[tuple[int, int]]
    classes: tuple[int, ...] | None

    def groups(self, size: int) -> list[tuple[int, ...]]:
        """So many blocks of which any two share something, the newest first"""
        return [c for c in combinations(range(len(self.images)), size) if all(p in self.near for p in combinations(c, 2))]

    def refusal(self) -> Refused | None:
        """The four that are found first: their newest block is as old as possible. The other three are as new as possible."""
        fours = self.groups(4)
        return Refused(min(fours, key=lambda f: (-f[0], f[1:]))[::-1]) if fours else None


def account(family: Family, title: str) -> Account:
    images = tuple(b.tuples() for b in reversed(family.blocks))
    near = frozenset((a, b) for a, b in combinations(range(len(images)), 2) if images[a] & images[b])
    classes = next((c for c in product(range(3), repeat=len(images)) if all(c[a] != c[b] for a, b in near)), None)
    return Account(family, title, len(frozenset(row for image in images for row in image)), images, near, classes and classes[::-1])


def checked(of: Account, ask: Asked, new: list[Seen], old: list[Seen]) -> None:
    """After every number of solves"""
    refusal, triples = of.refusal(), len(of.groups(3))
    if any(not s.low <= of.union <= s.high or s.paid + s.left != k for k, s in enumerate(new)) or any(s.low > t.low or s.high < t.high for s, t in zip(new, new[1:])):
        fail(f"{of.family}: {new}, and the number is {of.union}")
    if any(s.low < t.low or s.high > t.high for s, t in zip(new, old, strict=True)):
        fail(f"{of.family}: behind CA33F's client: {new}, {old}")
    stage = 0
    for s in new:
        match s.certificate:
            case Waits(needs, "pairs") if stage == 0 and 0 < needs <= comb(len(of.images), 2):
                pass
            case Waits(needs, "triples") if stage <= 1 and 0 < needs <= triples and refusal is None:
                stage = 1
            case Counted(number) if number == of.union and s.low == s.high and refusal is None:
                stage = 2
            case Refused() as named if named == refusal:
                stage = 2
            case _:
                fail(f"{of.family}: {s} in {new}, and the number is {of.union}")
    end = new[-1]
    # One solve is left over. So the number is known, or there are four that share something.
    if not end.left or refusal is None and not (end.low == end.high == of.union):
        fail(f"{of.family}: {end}")


COLUMNS: Final = ("paid, CA33F", "paid", "fewer", "more", "ahead", "without, CA33F", "without", "refused")


def compared(program: Program) -> list[str]:
    rng = random.Random(343)
    accounts = [account(f, "CA33R's families") for f in small(random.Random(33))]
    accounts += [account(family_of((f := like(size, near, rng.randrange(3))).positions, f.blocks), "from graphs") for size, near in graphs(random.Random(341), 1500)]
    accounts += [account(f, "no three classes fit") for f in (a.family for a in list(accounts) if a.classes is None and a.refusal() is None)]

    def ask(requests: list[str]) -> list[str]:
        """Four processes side by side. Each writes its own counts, which nobody reads."""
        size = len(requests) // 4 + 1
        with ThreadPoolExecutor(4) as pool:
            return [line for lines in pool.map(lambda k: program.ask(requests[k * size:(k + 1) * size], program.path.parent / f"all{k}.tix"), range(4)) for line in lines]

    lines = [f"compared: {len(accounts)} families of up to 7 blocks, after every number of solves, with one more than there are pairs and triples. Those where no three classes fit, but the",
             "certificate has the number, are listed once more by themselves. paid: all solves together, of CA33F's client and with this certificate. The families with fewer and with more of them,",
             "those where this client is ahead at some allowance, those done without the number, CA33F's and with the certificate, and the certificates that are refused",
             " | ".join(["families", "looks", "way", "how many", *COLUMNS])]
    classes = Counter[str]()
    for period, gaining in product((0, 1), (False, True)):
        plan = [asked("s", gaining, period, (1,) * (a.family.everything() + 1)) for a in accounts]
        given = [a.classes or tuple(rng.randrange(3) for _ in a.images) for a in accounts]

        def every(engine: str) -> list[list[Seen]]:
            asks = [asked(engine, gaining, period, p.parts) for p in plan]
            return [seen_after(engine, p, line) for p, line in zip(asks, ask([a.family.text(p, c) for a, p, c in zip(accounts, asks, given, strict=True)]), strict=True)]
        old, new, again, with_classes, whole = (every(e) for e in "csarv")
        parts = [asked("s", gaining, period, split(rng.randrange(a.family.everything() + 2), rng)) for a in accounts]
        other = ask([a.family.text(p, c) for a, p, c in zip(accounts, parts, given, strict=True)])
        amounts = Counter[tuple[str, str]]()
        for i, a in enumerate(accounts):
            checked(a, plan[i], new[i], old[i])
            if again[i] != new[i]:
                fail(f"{a.family}: made again after each solve it is {again[i]}, and not {new[i]}")
            if seen_after("s", parts[i], other[i])[-1] != new[i][sum(parts[i].parts)]:
                fail(f"{a.family}: the parts {parts[i].parts} matter")
            if any(s.low < t.low or s.high > t.high for s, t in zip(new[i], whole[i], strict=True)):
                fail(f"{a.family}: behind the client with the whole verdict: {new[i]}, {whole[i]}")
            end, was, there = new[i][-1], old[i][-1], with_classes[i][-1]
            if isinstance(end.certificate, Refused) and (end.low, end.high, end.paid) != (was.low, was.high, was.paid) and not a.classes:
                fail(f"{a.family}: refused, and not like CA33F's client: {end}, {was}")
            if a.classes is not None and (isinstance(end.certificate, Refused) or isinstance(there.certificate, Refused) or there.low < there.high):
                fail(f"{a.family}, {a.classes}: {end}, {there}")
            for name, amount in {"paid, CA33F": was.paid, "paid": end.paid, "fewer": end.paid < was.paid, "more": end.paid > was.paid,
                                 "ahead": any(s.low > t.low or s.high < t.high for s, t in zip(new[i], old[i], strict=True)),
                                 "without, CA33F": was.low < was.high, "without": end.low < end.high, "refused": isinstance(end.certificate, Refused)}.items():
                amounts[a.title, name] += amount
            if a.classes is not None:
                classes["families"] += 1
                classes["paid, classes given"] += there.paid
                classes["paid, no classes"] += end.paid
                classes["fewer without them"] += end.paid < there.paid
                classes["more without them"] += end.paid > there.paid
        for title, many in Counter(a.title for a in accounts).items():
            lines.append(" | ".join([title, "after each solve" if period else "between the rounds", CHOICES[gaining], str(many), *(str(amounts[title, k]) for k in COLUMNS)]))
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, "against CA33R's client with classes that fit, over all four settings: " + ", ".join(f"{k}: {v}" for k, v in classes.items()),
            "made again after each solve, the certificate is always the same", f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones. The numbers are worked out by hand, not from rows.

def crossed(first: bool) -> Load:
    """CA33R's planes, and one block more that shares something with planes in all three directions. It has the points whose first number is odd, 9 of which
    lie in no plane. It is the oldest block, or the newest one."""
    planes = space(14, 13, 13)
    extra = block(12, tuple(range(12)), (fixed(0, 1),))
    kinds = (*([0] * 14), *([1] * 13), *([2] * 13))
    return load(f"the planes and {'an older' if first else 'a newer'} block that crosses them", family_of(12, (extra, *planes.blocks) if first else (*planes.blocks, extra)), (0, *kinds) if first else (*kinds, 0), 4096 - 2 * 3 * 3 + 9)


def beside() -> Load:
    """One bit more: where it is 0 are the planes, and where it is 1 a wheel of five blocks and a hub. So no three classes fit, and no four blocks share something in pairs."""
    planes, ring = space(14, 13, 13), wheel(3, 8)

    def within(side: int, family: Family) -> tuple[Block, ...]:
        return tuple(block(13, tuple(range(13)), (*b.says, fixed(12, side))) for b in family.blocks)
    return load("the planes beside a wheel of 5 blocks and a hub", family_of(13, (*within(0, planes), *within(1, ring.family))), (*([0] * 14), *([1] * 13), *([2] * 13), *ring.classes), 4096 - 2 * 3 * 3 + ring.union)


PLANES: Final = "14 + 13 + 13 planes"


def loads() -> Iterator[Load]:
    for item in (wheel(20, 4), wheel(3, 4)):
        yield load(item.name, family_of(item.family.positions, item.family.blocks), item.classes, item.union)
    earlier = list(client_loads())
    yield from (item for item in earlier if item.name == PLANES)
    yield beside()
    yield crossed(False)
    yield crossed(True)
    yield from (item for item in earlier if item.name not in (PLANES, "the same, one plane in a wrong class", "20 rows and 20 columns"))


def asked_of(item: Load) -> list[tuple[str, int, Asked]]:
    """With enough for all pairs and triples. A look after as many solves as there are further blocks. For the planes also with one less than they need"""
    one = len(item.family.blocks) - 1
    allowed = (2898, item.family.everything()) if item.name == PLANES else (item.family.everything(),)
    return [(engine, a, asked(engine, True, one, (a,))) for a in allowed for engine in "crsav"]


def ending(item: Load, engine: str, ask: Asked, line: str) -> Seen:
    """What is known in the end"""
    end = seen_after(engine, ask, line)[-1]
    if not end.low <= item.union <= end.high or isinstance(end.certificate, Counted) and (end.certificate.number != item.union or end.low != end.high):
        fail(f"{item.name}, {WAYS[engine]}: {line}; the number is {item.union}")
    return end


def counted(program: Program) -> list[str]:
    lines = ["what one request does. All pairs are tested by position first; the upper limit first, a look after as many solves as there are further blocks",
             "paid: pairs and triples; cells: looked up in the ledger; passed: what the certificate went through, with the blocks that it surveyed",
             "request | the number | way | allowed | limits | certificate | paid | cells | passed"]
    for item in loads():
        for engine, allowed, ask in asked_of(item):
            answer, ticks = program.work(item.family.text(ask, item.classes))
            end = ending(item, engine, ask, answer)
            own = program.functions(ticks, "CA34S.Certificate")
            passed = program.functions(ticks, "CA33R.Certificate")["take"] if engine == "r" else own["compared"] + own["add"]
            lines.append(" | ".join(map(str, [item.name, item.union, WAYS[engine], allowed, f"{end.low}-{end.high}", end.certificate or "-", end.paid, program.functions(ticks, "CA30R.Ledger")["look"], passed if engine in "rsa" else "-"])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "- | -", [], [])]
    for item in loads():
        for engine, allowed, ask in asked_of(item):
            if engine == "a":
                continue    # It is there to be compared and counted.
            request = item.family.text(ask, item.classes)
            answer = subprocess.run([str(program)], input=request, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            ending(item, engine, ask, answer)
            plan.append((item.name, f"{WAYS[engine]} | {allowed}", [request], [answer]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, way): [] for name, way, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way and allowance", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 7 % len(plan)
            for name, way, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, way].append(sample)
                    table.writerow([turn, name, way, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | way | allowed | elapsed ms: median (range) | allocated MB | live MB")
    for name, way, requests, want in plan:
        runs: Sequence[Sample] = taken[name, way]
        try:
            live = f"{timed(program, requests, want, '-G1', '-A64k', '-F0.1').live:.2f}"
        except subprocess.TimeoutExpired:
            live = f"stopped at {LIMIT:.0f} s"
        print(f"{name} | {way} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca34s"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca34s", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = _client.Program(root / "out" / "Main", root / "ca34s" / ".hpc")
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
