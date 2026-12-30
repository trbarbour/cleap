#!/usr/bin/env python3
"""Step CA35H: CA34S's certificate, which is carried along from solve to solve, against CA34H's verdict, made afresh from the same ledger.
At every checkpoint both are compared with an account in Python that has its own ledger, from the rows of each block, and works both out by itself.
It counts where the two say the same, and where they name something else. What a look at each of them costs is counted and timed
(doc/reports/REPORT-CA35H.md). Run by hand; the study's check covers agda/clients/CA35H and agda/test/refused/CA35H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35h/run.py check'          compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35h/run.py record'         the same, but write agda/ca35h/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35h/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. Families, blocks and the reading of counts and times
are those of CA33R's run.py, and the graphs and the larger families are those of CA34S's. Needs `agda` of the study's pin on the PATH, and
works on a copy.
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
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from itertools import combinations, product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca35h" / "recorded.txt"
MALFORMED: Final = ("h", "h 0", "h 0 0 0 1 1 1 1 1 0", "h 0 0 0 2 1 1 1 1 0 0", "h 0 0 0 1 1 1 1 1 5 0", "k 0 0 0 1 1 1 1 1 0 0 7", "q 0 0 0 1 1 1 1 1 0 0", "f 0 0")

type Row = tuple[int, ...]
type Names = tuple[int, ...]      # of members; the newest one is 0, and the oldest one of a question or of four comes first


# What this account uses of the earlier ones, with its types. They are loaded by their paths, so mypy can't see them there.

class Block(Protocol):
    def tuples(self) -> frozenset[Row]: ...
    def numbers(self) -> list[int]: ...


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


_client, _carried = loaded("ca33r"), loaded("ca34s")

family_of: Callable[[int, tuple[Block, ...]], Family] = _client.Family
small: Callable[[random.Random], Iterator[Family]] = _client.small
like: Callable[[int, frozenset[tuple[int, int]], int], Family] = _carried.like
graphs: Callable[[random.Random, int], Iterator[tuple[int, frozenset[tuple[int, int]]]]] = _carried.graphs
carried_loads: Callable[[], Iterator[Load]] = _carried.loads
timed: Callable[..., Sample] = _client.timed
spread: Callable[[list[float]], str] = _client.spread
LIMIT: Final[float] = _client.LIMIT
HEAP: Final[str] = _client.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35h: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# What is said

@dataclass(frozen=True)
class Number:
    value: int


@dataclass(frozen=True)
class Together:
    named: Names


@dataclass(frozen=True)
class Asks:
    question: Names      # two or three


type Said = Number | Together | Asks


@dataclass(frozen=True)
class Verdict:
    """Everything that a verdict has: a number, or all fours, or else all questions that are open"""
    says: tuple[Said, ...]


def text(engine: str, gaining: bool, period: int, tested: bool, parts: tuple[int, ...], family: Family) -> str:
    return " ".join([engine, *map(str, [int(gaining), period, int(tested), len(parts), *parts, family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers())])])


class Reader:
    def __init__(self, line: str) -> None:
        self.numbers = iter([int(n) for n in line.split()])

    def one(self) -> int:
        return next(self.numbers)

    def names(self, amount: int) -> Names:
        return tuple(self.one() for _ in range(amount))

    def question(self) -> Names:
        return self.names(self.one())

    def said(self) -> Said:
        match self.one():
            case 0:
                return Number(self.one())
            case 1:
                return Together(self.names(4))
            case 2 | 3 as amount:
                return Asks(self.names(amount))
            case other:
                fail(f"nothing is said by {other}")

    def verdict(self) -> Verdict:
        match self.one():
            case 0:
                return Verdict((Number(self.one()),))
            case 1:
                return Verdict(tuple(Together(self.names(4)) for _ in range(self.one())))
            case 2:
                return Verdict(tuple(Asks(self.question()) for _ in range(self.one())))
            case other:
                fail(f"no verdict: {other}")

    def end(self) -> None:
        if list(self.numbers):
            fail("more is printed than was asked for")


# ---------------------------------------------------------------------------------------------------------------------
# The account: a ledger from the rows, and both answers from it

@dataclass
class Ledger:
    images: tuple[frozenset[Row], ...]
    low: dict[Names, int] = field(init=False)
    high: dict[Names, int] = field(init=False)
    solved: set[Names] = field(init=False, default_factory=set)

    def __post_init__(self) -> None:
        self.low = {p: 0 for p in combinations(range(len(self.images)), 2)}
        self.high = {(a, b): min(len(self.images[a]), len(self.images[b])) for a, b in self.low}

    def shared(self, names: Names) -> int:
        return len(frozenset.intersection(*(self.images[a] for a in names)))

    def solve(self, names: Names) -> None:
        key = tuple(sorted(names))
        if len(key) == 2:
            self.low[key] = self.high[key] = self.shared(key)
        else:
            self.solved.add(key)

    def open(self, key: Names) -> bool:
        """Of a sorted key. A triple may also be settled by its pairs: two of them lie in one member, and what doesn't fit there side by side is shared."""
        if len(key) == 2:
            return self.low[key] < self.high[key]
        a, b, c = key
        squeezed = (self.low[a, b] + self.low[b, c] - len(self.images[b]), self.low[a, b] + self.low[a, c] - len(self.images[a]), self.low[a, c] + self.low[b, c] - len(self.images[c]))
        return key not in self.solved and max(0, *squeezed) < min(self.high[a, b], self.high[b, c], self.high[a, c])

    def crowds(self, size: int, of: range) -> list[Names]:
        """So many members of which no two are known to be apart, sorted"""
        return [c for c in combinations(of, size) if all(self.high[p] for p in combinations(c, 2))]

    def formula(self) -> int:
        everyone = range(len(self.images))
        return sum(map(len, self.images)) + sum(map(self.shared, self.crowds(3, everyone))) - sum(map(self.shared, self.crowds(2, everyone)))

    def afresh(self) -> Verdict:
        everyone = range(len(self.images))
        if fours := self.crowds(4, everyone):
            return Verdict(tuple(Together(f[::-1]) for f in fours))
        wanted = [q for size in (2, 3) for q in self.crowds(size, everyone) if self.open(q)]
        return Verdict(tuple(Asks(q[::-1]) for q in wanted) or (Number(self.formula()),))

    def walked(self) -> Said:
        """From the oldest member on: all its pairs with older ones, the newest of these first, and then a look for four"""
        size = len(self.images)
        for i in reversed(range(size)):
            for m in range(i + 1, size):
                if self.open((i, m)):
                    return Asks((m, i))
            if fours := [f for f in self.crowds(4, range(i, size)) if f[0] == i]:
                return Together(fours[0][::-1])
        for q in self.crowds(3, range(size)):
            if self.open(q):
                return Asks(q[::-1])
        return Number(self.formula())


def kind(said: Said) -> str:
    match said:
        case Number():
            return "a number"
        case Together():
            return "four members"
        case Asks(question):
            return "a pair" if len(question) == 2 else "a triple"


def related(kept: Said, fresh: Verdict) -> bool:
    """What is proved: the relation `Agree`"""
    match kept:
        case Number() | Together():
            return kept in fresh.says and (kept == fresh.says[0] or isinstance(kept, Together))
        case Asks(question) if len(question) == 3:
            return kept == fresh.says[0]
        case Asks():
            return isinstance(fresh.says[0], Together) or kept in fresh.says


# ---------------------------------------------------------------------------------------------------------------------
# Compared

@dataclass
class Tally:
    looks: int = 0
    same: int = 0
    ends: int = 0
    smallest: tuple[int, int] | None = None


def compared(program: Program) -> list[str]:
    rng = random.Random(3580)
    families = [("CA33R's families", f) for f in small(random.Random(33))][::3]
    families += [("from graphs", like(size, near, rng.randrange(3))) for size, near in graphs(random.Random(341), 700)]

    def ask(requests: list[str]) -> list[str]:
        """Four processes side by side. Each writes its own counts, which nobody reads."""
        size = len(requests) // 4 + 1
        with ThreadPoolExecutor(4) as pool:
            return [line for lines in pool.map(lambda k: program.ask(requests[k * size:(k + 1) * size], program.path.parent / f"all{k}.tix"), range(4)) for line in lines]

    tallies: dict[tuple[str, str], Tally] = {}
    amounts = Counter[str]()
    for period, tested in product((0, 1), (False, True)):
        plans = [(1,) * (f.everything() + 1) for _, f in families]
        gaining = [rng.random() < .5 for _ in families]
        answers = ask([text("h", g, period, tested, p, f) for (_, f), p, g in zip(families, plans, gaining, strict=True)])
        firsts = {e: ask([text(e, g, period, tested, p, f) for (_, f), p, g in zip(families, plans, gaining, strict=True)]) for e in "kf"}
        # The same solves in fewer parts, some of them empty
        parts = [tuple(rng.randrange(6) for _ in range(rng.randrange(1, 7))) for _ in families]
        in_parts = ask([text("k", g, period, tested, p, f) for (_, f), p, g in zip(families, parts, gaining, strict=True)])
        for at, (_, family) in enumerate(families):
            reader = Reader(answers[at])
            looks = [(reader.said(), reader.verdict()) for _ in range(len(plans[at]) + 1)]
            empty, paid = ([reader.question() for _ in range(reader.one())] for _ in range(2))
            reader.end()
            for engine, printed in firsts.items():
                r = Reader(printed[at])
                if [r.said() for _ in looks] != [kept if engine == "k" else fresh.says[0] for kept, fresh in looks]:
                    fail(f"{family}: {engine} says something else")
                r.end()
            ledger = Ledger(tuple(b.tuples() for b in reversed(family.blocks)))
            if (empty and not tested) or any(ledger.shared(q) for q in empty):
                fail(f"{family}: {empty} aren't empty")
            for q in empty:
                ledger.solve(q)
            known = set(empty)
            want = ledger.walked(), ledger.afresh()
            for k, (kept, fresh) in enumerate(looks):
                if 0 < k <= len(paid):
                    ledger.solve(paid[k - 1])
                    want = ledger.walked(), ledger.afresh()
                if (kept, fresh) != want:
                    fail(f"{family}, {period}, {tested}: after {k} solves {kept} and {fresh}, and the account says {want}")
                if not related(kept, fresh):
                    fail(f"{family}: {kept} and {fresh} aren't related")
                if k > len(paid):
                    continue
                tally = tallies.setdefault((kind(kept), kind(fresh.says[0])), Tally())
                tally.looks += 1
                tally.same += kept == fresh.says[0]
                tally.ends += k == len(paid)
                if kept != fresh.says[0]:
                    this = len(family.blocks), k
                    tally.smallest = min(tally.smallest or this, this)
            r, done = Reader(in_parts[at]), 0
            for add in (0, *parts[at]):
                done += add
                if r.said() != looks[min(done, len(looks) - 1)][0]:
                    fail(f"{family}: the parts {parts[at]} matter")
            late = [q for q in paid if len(q) == 2 and not ledger.shared(q)]
            amounts["requests"] += 1
            amounts["with an empty pair that was known before the first solve"] += bool(known)
            amounts["with an empty pair that a solve found"] += bool(late)
            amounts["with an empty pair as the last pair of all"] += bool(late) and [q for q in paid if len(q) == 2][-1] == late[-1] and len(ledger.low) == len(known) + sum(len(q) == 2 for q in paid)
            amounts["with four that share something in pairs"] += any(all(ledger.shared(p) for p in combinations(c, 2)) for c in combinations(range(len(family.blocks)), 4))
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(amounts.values()):
        fail(f"the cases are too weak: {amounts}")
    return [f"compared: {len(families)} families of up to 7 blocks, after every solve, with a look at the limits after each solve or between the rounds, with and without a test of all pairs in front",
            *(f"  {name}: {n}" for name, n in amounts.items()),
            "what the certificate says that was carried along | what the verdict says first | looks | the same in full | other names | after the last solve | the smallest case with other names: blocks, solves",
            *(" | ".join(map(str, [*pair, t.looks, t.same, t.looks - t.same, t.ends, "-" if t.smallest is None else f"{t.smallest[0]}, {t.smallest[1]}"])) for pair, t in sorted(tallies.items())),
            "all other pairs of kinds: none", f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones, as in CA34S. All pairs are tested by position first, and a look at the limits comes after as many solves as there are further blocks.

WAYS: Final = {"k": "carried along", "f": "made afresh"}
LOOKS: Final = (1, 10, 100)
NAMED: Final = ("a wheel of 39 blocks and a hub", "14 + 13 + 13 planes", "the planes beside a wheel of 5 blocks and a hub", "the planes and a newer block that crosses them", "the planes and an older block that crosses them")
SOLVES: Final = 3200      # more than any of them needs


@dataclass(frozen=True)
class Run:
    load: Load
    engine: str
    looks: int

    def request(self) -> str:
        return text(self.engine, True, len(self.load.family.blocks) - 1, True, (SOLVES // self.looks,) * self.looks, self.load.family)

    def said(self, answer: str) -> list[Said]:
        reader = Reader(answer)
        found = [reader.said() for _ in range(self.looks + 1)]
        reader.end()
        return found


def runs() -> Iterator[Run]:
    for item in carried_loads():
        if item.name in NAMED:
            for looks in LOOKS:
                for engine in WAYS:
                    yield Run(item, engine, looks)


def agreed(run: Run, found: list[Said], other: list[Said]) -> None:
    """The first one was carried along, the second one made afresh."""
    for kept, fresh in zip(found, other, strict=True):
        both = isinstance(kept, Number), isinstance(fresh, Number)
        if both[0] != both[1] or kept != fresh and (both[0] or isinstance(kept, Asks) and len(kept.question) == 3 or isinstance(kept, Together) and not isinstance(fresh, Together)):
            fail(f"{run.load.name}: {kept} and {fresh}")
        if isinstance(kept, Number) and kept.value != run.load.union:
            fail(f"{run.load.name}: {kept}, and the number is {run.load.union}")


def counted(program: Program) -> list[str]:
    lines = [f"what one request does with {SOLVES} solves in so many parts, and a look at the start and behind each part",
             "passed: steps of the certificate, with the blocks that it surveyed; neighbours: tests whether two blocks are apart; cells: looked up in the ledger",
             "request | looks | way | at the end | the same first word | passed | neighbours | cells"]
    earlier: list[Said] = []
    for run in runs():
        answer, ticks = program.work(run.request())
        found = run.said(answer)
        if run.engine == "k":
            earlier = found
        else:
            agreed(run, earlier, found)
        own = program.functions(ticks, "CA34S.Certificate")
        same = "-" if run.engine == "k" else f"{sum(a == b for a, b in zip(earlier, found, strict=True))} of {len(found)}"
        lines.append(" | ".join(map(str, [run.load.name, run.looks, WAYS[run.engine], kind(found[-1]), same, own["compared"] + own["add"], program.functions(ticks, "CA34H.Cliques")["apart"], program.functions(ticks, "CA30R.Ledger")["look"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "- | -", [], [])]
    earlier: list[Said] = []
    for run in runs():
        request = run.request()
        answer = subprocess.run([str(program)], input=request, capture_output=True, text=True, timeout=LIMIT, check=True).stdout.strip()
        found = run.said(answer)
        if run.engine == "k":
            earlier = found
        else:
            agreed(run, earlier, found)
        plan.append((run.load.name, f"{run.looks} | {WAYS[run.engine]}", [request], [answer]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, way): [] for name, way, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "looks and way", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 7 % len(plan)
            for name, way, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, way].append(sample)
                    table.writerow([turn, name, way, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading, solving and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | looks | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, way, requests, want in plan:
        samples = taken[name, way]
        live = timed(program, requests, want, "-G1", "-A64k", "-F0.1").live
        print(f"{name} | {way} | {spread([s.elapsed for s in samples])} | {statistics.median(s.allocated for s in samples):.2f} | {live:.2f}")


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca35h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca35h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = _client.Program(root / "out" / "Main", root / "ca35h" / ".hpc")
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
