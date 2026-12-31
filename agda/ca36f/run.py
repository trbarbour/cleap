#!/usr/bin/env python3
"""Step CA36F: fourth intersections in groups, compiled (doc/reports/REPORT-CA36F.md). Run by hand; the study's check covers agda/clients/CA36F and
agda/test/refused/CA36F.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36f/run.py check'                 the replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36f/run.py record'                the same, but write agda/ca36f/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36f/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine

The requests are explained in agda/clients/CA36F/Program.agda. Here a block is named by its place, the oldest one is 0. The account counts what four blocks
share without a solver: from the rows, or for large ones from classes of names. It also forms the groups by itself.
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
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca36f" / "recorded.txt"
WAYS: Final = {"F": "each a fresh join", "P": "by the oldest three", "p": "the same, no groups of one", "Q": "by frequency", "q": "the same by frequency, no groups of one"}
SIZES: Final = {"P": "A", "p": "a", "Q": "B", "q": "b"}      # the letters that only print the sizes of the groups
Four = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36f: {message}")


class Condition(Protocol):
    def numbers(self) -> list[int]: ...


class Block(Protocol):
    @property
    def names(self) -> int: ...
    @property
    def selected(self) -> tuple[int, ...]: ...
    @property
    def says(self) -> tuple[Condition, ...]: ...
    def tuples(self) -> frozenset[tuple[int, ...]]: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...
    def text(self, *asked: int | str) -> str: ...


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
_union: Final = landed("ca35f")
fixed: Final[Callable[[int, int], Condition]] = _union.fixed
related: Final[Callable[[bool, int, int], Condition]] = _union.related
new_block: Final[Callable[[int, tuple[int, ...], tuple[Condition, ...]], Block]] = _union.new_block
new_family: Final[Callable[[int, tuple[Block, ...]], Family]] = _union.new_family
small: Final[Callable[[random.Random], Iterator[Family]]] = _union.small
new_program: Final[Callable[[Path, Path], Program]] = _union.new_program
timed: Final[Callable[..., Sample]] = _union.timed
spread: Final[Callable[[list[float]], str]] = _union.spread


# ---------------------------------------------------------------------------------------------------------------------
# The account

def shared(blocks: Sequence[Block]) -> int:
    """How many tuples all of them show. Each name gets a class and a side, and two sides of one class that must agree but don't mean none. Class 0 is fixed."""
    parent: list[tuple[int, int]] = [(0, 0)]

    def root(x: int) -> tuple[int, int]:
        side = 0
        while parent[x][0] != x:
            x, turned = parent[x]
            side ^= turned
        return x, side

    def tie(x: int, y: int, turned: int) -> bool:
        (a, s), (b, t) = root(x), root(y)
        if a == b:
            return s ^ t == turned
        parent[max(a, b)] = min(a, b), s ^ t ^ turned
        return True
    places = list[list[int]]()
    for b in blocks:
        first = len(parent)
        parent.extend((first + x, 0) for x in range(b.names))
        for c in b.says:
            ns = c.numbers()
            if not (tie(first + ns[1], 0, ns[0]) if ns[0] < 2 else tie(first + ns[1], first + ns[2], ns[0] - 2)):
                return 0
        places.append([first + x for x in b.selected])
    if not all(tie(x, y, 0) for one, other in zip(places, places[1:]) for x, y in zip(one, other, strict=True)):
        return 0
    return 1 << len({root(x)[0] for x in places[0]} - {0})


def by_rows(blocks: Sequence[Block]) -> int:
    return len(frozenset.intersection(*(b.tuples() for b in blocks)))


def plan(way: str, asked: Sequence[Four]) -> dict[Four, list[Four]]:
    """The groups by their three blocks. The first of the ways to write a request that comes most often"""
    tidy = [tuple(sorted(f)) for f in asked]
    often: Counter[Four] = Counter(three for f in tidy for three in combinations(f, 3))
    groups: dict[Four, list[Four]] = {}
    for f in tidy:
        groups.setdefault(f[:3] if way in "Pp" else max(combinations(f, 3), key=lambda three: often[three]), []).append(f)
    return {three: some for three, some in groups.items() if way in "PQ" or len(some) > 1}


@dataclass(frozen=True)
class Load:
    name: str
    family: Family
    asked: tuple[Four, ...]

    def text(self, way: str) -> str:
        last = len(self.family.blocks) - 1
        return self.family.text(way, len(self.asked), *(last - m for f in self.asked for m in f))

    def replies(self, count: Callable[[Sequence[Block]], int]) -> str:
        known: dict[Four, int] = {}
        for f in self.asked:
            if tuple(sorted(f)) not in known:
                known[tuple(sorted(f))] = count([self.family.blocks[m] for m in f])
        return " ".join(str(known[tuple(sorted(f))]) for f in self.asked)

    def solves(self, way: str) -> tuple[int, int, int]:
        """Triples that are solved, blocks that are joined with one, and fresh joins"""
        if way == "F":
            return 0, 0, len(self.asked)
        groups = plan(way, self.asked)
        done = {f for some in groups.values() for f in some}
        return len(groups), len(done), sum(tuple(sorted(f)) not in done for f in self.asked)


# ---------------------------------------------------------------------------------------------------------------------
# The replies

def random_loads() -> Iterator[Load]:
    draw = random.Random(36)
    blocks = [f for f in small(random.Random(6)) if f.positions]
    by_width: dict[int, list[Block]] = {}
    for f in blocks:
        by_width.setdefault(f.positions, []).extend(f.blocks)
    for k in range(4000):
        width = draw.choice(sorted(by_width))
        many = draw.randrange(4, 9)
        family = new_family(width, tuple(draw.choice(by_width[width]) for _ in range(many)))
        fours = [tuple(draw.sample(range(many), 4)) for _ in range(draw.randrange(0, 13))]
        yield Load(f"random {k}", family, tuple(fours + draw.sample(fours, len(fours) // 3)))


def compared(program: Program) -> list[str]:
    loads = list(random_loads())
    lines = [item.text(way) for item in loads for way in (*WAYS, *SIZES.values())]
    size = len(lines) // 8 + 1
    with ThreadPoolExecutor(4) as pool:
        parts = pool.map(lambda k: program.ask(lines[k * size:(k + 1) * size], program.path.parent / f"part{k}.tix"), range(8))
        replies = [reply for part in parts for reply in part]
    each = len(WAYS) + len(SIZES)
    grouped = Counter[str]()
    for i, item in enumerate(loads):
        got = dict(zip((*WAYS, *SIZES.values()), replies[i * each:(i + 1) * each], strict=True))
        want = item.replies(by_rows)
        if want != item.replies(shared) or any(got[way] != want for way in WAYS):
            fail(f"{item.text('F')}: {got}, expected {want}")
        for way, letter in SIZES.items():
            if sorted(got[letter].split()) != sorted(str(len(some)) for some in plan(way, item.asked).values()):
                fail(f"{item.text(letter)}: groups of {got[letter]}, expected {plan(way, item.asked)}")
            grouped[way] += len(plan(way, item.asked))
    requests = [f for item in loads for f in item.asked]
    lines = [f"compared: {len(loads)} families of 4 to 8 blocks, also with hidden names, and {len(requests)} requests in any order of members, a quarter of them asked again. Each way gives the numbers from the rows, in the order of the requests",
             "groups, as the account forms them: " + ", ".join(f"{WAYS[way]} {n}" for way, n in grouped.items())]
    wrong = ["", "F", "F 1 0 1 2", "F 1 0 1 2 9 0 4 1 0 1 0 1 0 1 0", "Z 0 0 0", "F 0 0 0 1"]
    if refused := [reply for reply in program.ask([*wrong[1:], "F 0 0 0"], program.path.parent / "wrong.tix") if reply not in ("not a request", "")]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, f"refused: {len(wrong) - 1} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones

FREE: Final = 60


def shown_all(*says: tuple[Condition, ...]) -> Family:
    return new_family(3 + FREE, tuple(new_block(3 + FREE, tuple(range(3 + FREE)), s) for s in says))


PLANES: Final = ((related(False, 1, 0),), (related(False, 2, 1),), (fixed(1, 1),))


def others(many: int) -> tuple[tuple[Condition, ...], ...]:
    """Each says that two of the other bits are equal."""
    return tuple((related(False, 3 + k, 4 + k),) for k in range(many))


def hidden(chains: Sequence[int]) -> Family:
    """Blocks that show three bits, each the end of a chain of so many hidden names. At the end they say nothing, or that a bit is 1."""
    def one(k: int, length: int) -> Block:
        last = 3 * (length - 1)
        return new_block(3 * length, (0, 1, 2), (*(related(False, n, n + 3) for n in range(last)), *([fixed(last + k % 3, 1)] if k % 4 == 3 else [])))
    return new_family(3, tuple(one(k, length) for k, length in enumerate(chains)))


def loads() -> Iterator[Load]:
    oldest = tuple((0, 1, 2, 3 + k) for k in range(16))
    yield Load("16 with the oldest three in common", shown_all(*PLANES, *others(16)), oldest)
    yield Load("16 with the newest three in common", shown_all(*others(16), *PLANES), tuple((k, 16, 17, 18) for k in range(16)))
    yield Load("the first 16, each three times", shown_all(*PLANES, *others(16)), oldest * 3)
    yield Load("one request", shown_all(*PLANES, *others(1)), ((0, 1, 2, 3),))
    yield Load("8 without a common block", shown_all(*others(32)), tuple(tuple(range(4 * k, 4 * k + 4)) for k in range(8)))
    yield Load("8 without a common block, long hidden names", hidden([40] * 32), tuple(tuple(range(4 * k, 4 * k + 4)) for k in range(8)))
    yield Load("all 70 fours of 8 blocks", shown_all(*PLANES, *others(5)), tuple(combinations(range(8), 4)))
    yield Load("16 with three long hidden blocks in common", hidden([40] * 3 + [2] * 16), oldest)
    yield Load("16 long hidden blocks, three short ones in common", hidden([2] * 3 + [40] * 16), oldest)
    yield Load("16 with an empty triple in common", shown_all((related(False, 2, 1),), (related(False, 1, 0),), (related(True, 2, 0),), *others(16)), oldest)


def counted(program: Program) -> list[str]:
    lines = ["what one line of requests does. triples: solved and kept; joined: blocks restricted to a triple; fresh: joins of all four. These three are also the account's.",
             "conditions: how many the solver takes in; meet: steps along names in CA13H's store", "requests | way | triples | joined | fresh | conditions | meet"]
    for item in loads():
        want = item.replies(shared)
        for way, title in WAYS.items():
            reply, ticks = program.work(item.text(way))
            if reply != want:
                fail(f"{item.name}, {title}: {reply}, expected {want}")
            solved = program.functions(ticks, "CA35F.Solved")
            here = solved["solve'45'block"], solved["restricted"], program.functions(ticks, "CA36F.Batch")["fresh"]
            triples, joined, fresh = item.solves(way)
            if here[0] != triples or here[2] != fresh or here[1] not in (joined, 0):
                fail(f"{item.name}, {title}: {here}, expected {(triples, joined, fresh)}")
            store = program.functions(ticks, "CA13H.Store")
            lines.append(" | ".join(map(str, [item.name, title, *here, store["tell"], store["meet"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

REPEATED: Final = 5


def measured(program: Path, rounds: int, raw: Path) -> None:
    jobs: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])] + [(item.name, title, [item.text(way)] * REPEATED, [item.replies(shared)] * REPEATED) for item in loads() for way, title in WAYS.items()]
    taken: dict[tuple[str, str], list[Sample]] = {(name, title): [] for name, title, _, _ in jobs}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "requests", "way", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):                   # the first one is a warm-up
            for name, title, lines, want in random.Random(turn).sample(jobs, len(jobs)):
                sample = timed(program, lines, want)
                if turn:
                    taken[name, title].append(sample)
                    table.writerow([turn, name, title, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"a whole process, reading and printing included, for the same line {REPEATED} times; one warm-up, then {rounds} rounds in mixed order; none was stopped")
    print("live: the most that a collection saw in one more run with -G1 -A64k")
    print("requests | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, title, lines, want in jobs:
        runs = taken[name, title]
        print(f"{name} | {title} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {timed(program, lines, want, '-G1', '-A64k').live:.2f}")


def build(root: Path, *flags: str) -> Program:
    for part in ("src", "clients", "ca36f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *flags, "Main.agda"], cwd=root / "ca36f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return new_program(root / "out" / "Main", root / "ca36f" / ".hpc")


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
            print("ca36f: ok")
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name)).path, int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
