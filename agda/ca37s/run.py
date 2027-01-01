#!/usr/bin/env python3
"""Step CA37S: a queue for each region, kept across a split, and limits that are published. The program answers each request twice: CA37D's client reads all regions from
the ledger each time, and this step's client has its queues, at several paces. All lines must be the same. CA37D's account from the rows of the blocks judges them: whose turn it is,
what was paid for whom, and every number. What is published must be the cut of all readings until then. What the two do is counted and timed, and how much a caller knows who looks seldom is
compared (doc/reports/REPORT-CA37S.md). Run by hand; the study's check covers agda/clients/CA37S and agda/test/refused/CA37S only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37s/run.py check'          answers, what is known at which looks, and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37s/run.py record'         the same, but write agda/ca37s/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37s/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`). The program that is timed is built apart, without it. The families, the account from rows and the tools are those of CA37D's run.py and of
the steps that it loads. Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca37s" / "recorded.txt"
# One block with one name and no condition is `1 0 0`, after `1 1` for one position and one block.
MALFORMED: Final = ("f", "f 0", "f 0 0 1", "s 1 0 1 1 1 1 0 0", "a 1 0 1 1 1 1 0 0 1", "b 0 0 1 1 1 1 0 0 1 5 5", "x 1 0 1 1 1 1 0 0 1 5", "f 1 0 1 1 1 1 1 0 1 5")

type Row = tuple[int, ...]
type Members = tuple[int, ...]


# What this account uses of the earlier ones, with its types. They are loaded by their paths, so mypy can't see them there.

class Block(Protocol):
    def numbers(self) -> list[int]: ...


class Family(Protocol):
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


class Seen(Protocol):
    """A look: what it read (`own`), what is published, the probes, and what is left"""
    @property
    def own(self) -> tuple[int, int]: ...
    @property
    def low(self) -> int: ...
    @property
    def high(self) -> int: ...
    @property
    def width(self) -> int: ...
    @property
    def probes(self) -> int: ...
    @property
    def left(self) -> int: ...


class Answer(Protocol):
    @property
    def seen(self) -> tuple[Seen, ...]: ...
    @property
    def regions(self) -> tuple[object, ...]: ...
    @property
    def paid(self) -> tuple[Members, ...]: ...
    @property
    def end(self) -> Seen: ...


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


_turns = loaded("ca37d")
_regions = sys.modules["ca36d_run"]

small: Final[Callable[[random.Random], Iterator[Family]]] = _regions.small
images: Final[Callable[[], dict[int, Block]]] = _regions.images
families_of_five: Final[Callable[[Sequence[int]], Iterator[tuple[tuple[int, ...], int]]]] = _regions.families_of_five
two_sides: Final[Callable[[int, random.Random], Iterator[Family]]] = _regions.two_sides
family_of: Final[Callable[[int, tuple[Block, ...]], Family]] = _regions.family_of
everything: Final[Callable[[Family], int]] = _regions.everything
side_by_side: Final[Callable[[Program, list[str]], list[str]]] = _regions.side_by_side
earlier_loads: Final[Callable[[], Iterator[Load]]] = _regions.earlier_loads
request: Final[Callable[..., str]] = _regions.request
new_program: Final[Callable[[Path, Path], Program]] = _regions.new_program
timed: Final[Callable[..., Sample]] = _regions.timed
spread: Final[Callable[[list[float]], str]] = _regions.spread
# CA37D's printed lines are of the same form. Its own limits are what a look read, and those by region are what is published.
answer: Final[Callable[[str, int, bool], Answer]] = _turns.answer
looked_at: Final[Callable[[Family, Answer, str], tuple[bool, bool]]] = _turns.looked_at
region_loads: Final[Callable[[], Iterator[Load]]] = _turns.region_loads
LIMIT: Final[float] = _regions.LIMIT
HEAP: Final[str] = _regions.HEAP


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37s: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# Compared

FRESH: Final = 0                        # CA37D's client
NEVER: Final = 1                        # queues that are worked out when somebody looks


def each_of(solves: int) -> int:
    """The queues are brought up to date after so many solves"""
    return solves + 2


WHO: Final = {FRESH: "read anew", NEVER: "queues, never ahead", 2: "queues, after the solves 1, 3, 7, 15 and so on", each_of(1): "queues, after each solve", each_of(16): "queues, after each 16 solves"}
QUEUES: Final = tuple(who for who in WHO if who != FRESH)
SAYS: Final = {"F": "in rotation", "S": "the smallest region first", "A": "the regions alone, in rotation", "B": "the regions alone, the smallest first"}
LOOKS: Final = {"each": 1, "fourth": 4, "last": 0}      # after so many solves, or only in the end
COLUMNS: Final = ("families", "two regions or more", "a split between two probes", "a reading got wider", "less is known with a look after each fourth solve", "less is known with one in the end",
                  "how far apart together: after each", "each fourth", "one in the end")


def every(solves: int, credit: int) -> tuple[int, ...]:
    """The credit in parts of so many solves, and the rest"""
    return (*(min(solves, credit - k) for k in range(0, credit, solves)),) if solves else (credit,)


def published_right(family: Family, got: Answer, engine: str) -> bool:
    """What is published is the cut of what the looks have read. The answer says if some reading was wider than what was published before."""
    low, high, wider = *got.seen[0].own, False
    for seen in got.seen:
        wider |= seen.own[0] < low or high < seen.own[1]
        low, high = max(low, seen.own[0]), min(high, seen.own[1])
        if (seen.low, seen.high) != (low, high):
            fail(f"{[b.numbers() for b in family.blocks]}, {engine}: {low} to {high} was read until then; {seen}")
    return wider


def compared(program: Program) -> list[str]:
    shown, rng = images(), random.Random(3719)
    of_three = list(shown)
    five = [(family_of(3, tuple(shown[of_three[i]] for i in chosen)), many) for chosen, many in list(families_of_five(of_three))[::10]]
    kinds = [("five blocks on three bits", five), ("others", [(f, 1) for f in small(random.Random(33))]), ("two sides", [(f, 1) for f in two_sides(1500, rng)])]
    lines = [f"compared: {len(five)} families of five blocks that stand for all {sum(m for _, m in five)} on three bits, {len(kinds[1][1])} others with up to 6 blocks, and {len(kinds[2][1])} with two sides of 2 to 5 blocks.",
             "Each with a credit and a budget that are cut at random, or with the whole credit and enough probes; looks after each solve, after each fourth one, and only in the end.",
             f"Each of these is answered by CA37D's client and by the queues, in turn {', '.join(WHO[w].removeprefix('queues, ') for w in QUEUES)}. Each pair of lines is the same.",
             " | ".join(["", "credit", "probes", *COLUMNS])]
    for title, asked in kinds:
        enough = [everything(f) + 1 for f, _ in asked]
        for how, credit, budget in (("whole", enough, enough), ("cut", [rng.randrange(c) for c in enough], [rng.randrange(1, 9) for _ in asked])):
            for engine in SAYS:
                given = {look: [every(solves, c) for c in credit] for look, solves in LOOKS.items()}

                def text(at: int, who: int, look: str) -> str:
                    return request(f"{engine} {who}", asked[at][0], budget[at], given[look][at], 0)
                by_look = dict[str, list[Answer]]()
                for look, parts in given.items():
                    fresh = side_by_side(program, [text(i, FRESH, look) for i in range(len(asked))])
                    queues = side_by_side(program, [text(i, QUEUES[i % len(QUEUES)], look) for i in range(len(asked))])
                    for (family, _), one, other in zip(asked, fresh, queues, strict=True):
                        if one != other:
                            fail(f"{[b.numbers() for b in family.blocks]}, {engine}, {look}: {one} is read anew, and the queues say {other}")
                    by_look[look] = [answer(line, len(p) + 1, True) for line, p in zip(queues, parts, strict=True)]
                table = Counter[str]()
                for (family, many), each, fourth, last in zip(asked, *by_look.values(), strict=True):
                    split = [looked_at(family, got, engine)[0] for got in (each, fourth, last)][0]
                    wider = [published_right(family, got, engine) for got in (each, fourth, last)][0]
                    if len({(got.end.own, got.end.probes, got.regions, got.paid) for got in (each, fourth, last)}) != 1:
                        fail(f"{family}: the looks matter: {each}, {fourth}, {last}")
                    widths = each.end.width, fourth.end.width, last.end.width
                    if not widths[0] <= widths[1] <= widths[2]:
                        fail(f"{family}: more looks, and less is known: {widths}")
                    for name, amount in zip(COLUMNS, (1, len(each.regions) > 1, split, wider, widths[1] > widths[0], widths[2] > widths[0], *widths), strict=True):
                        table[name] += many * amount
                lines.append(" | ".join([title, how, SAYS[engine], *(str(table[c]) for c in COLUMNS)]))
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones

@dataclass(frozen=True)
class Way:
    engine: str
    looks: int          # after so many solves, or 0: only in the end
    who: int

    @property
    def name(self) -> str:
        return f"{SAYS[self.engine.upper()]}, {f'a look after each {self.looks} solves' if self.looks > 1 else 'a look after each solve' if self.looks else 'one look in the end'}, {WHO[self.who]}"


WAYS: Final = tuple(Way(engine, looks, who) for engine in "fa" for looks, whos in ((0, tuple(w for w in WHO if w != 2)), (16, (FRESH, NEVER)), (1, (FRESH, NEVER))) for who in whos)
LARGE: Final = (0, 3, 5)                # of CA37D's: one probe for each region, one to three and a blocked region, and the last one, where a pair splits a region


def large() -> Iterator[Load]:
    yield from (item for i, item in enumerate(region_loads()) if i in LARGE)


def cases() -> Iterator[tuple[Load, Way]]:
    """And one large region. There the regions aren't asked alone."""
    for item in large():
        yield from ((item, way) for way in WAYS)
    planes = next(earlier_loads())
    yield from ((planes, way) for way in WAYS if way.engine == "f" and not way.looks)


def asked_of(item: Load, way: Way) -> str:
    """Credit and budget are one more than all pairs and triples. The client looks at its own limits after as many solves as there are further blocks."""
    enough = everything(item.family) + 1
    return request(f"{way.engine} {way.who}", item.family, enough, every(way.looks, used(item, way.engine)), len(item.family.blocks) - 1)


_used = dict[tuple[str, str], int]()
_asks = list[Callable[[str], str]]()    # the program that is asked how many solves a request takes


def used(item: Load, engine: str) -> int:
    """All solves that the client pays, and one more. So there are no looks at a client that is done."""
    if (item.name, engine) not in _used:
        enough = everything(item.family) + 1
        line = _asks[-1](request(f"{engine} {NEVER}", item.family, enough, (enough,), len(item.family.blocks) - 1))
        _used[item.name, engine] = enough + 1 - answer(line, 2, False).end.left
    return _used[item.name, engine]


def ending(item: Load, way: Way, line: str) -> tuple[str, int, int]:
    """The published limits, the looks and the probes"""
    parts = every(way.looks, used(item, way.engine))
    end = answer(line, len(parts) + 1, False).end
    if not end.low <= item.union <= end.high:
        fail(f"{item.name}, {way.name}: {line}; the number is {item.union}")
    return f"{end.low}-{end.high}", len(parts) + 1, end.probes


STEP: Final = 16


def known(program: Program) -> list[str]:
    """What a caller knows after each 16th solve, if they looked each time, seldom, or never before"""
    lines = [f"what a caller knows after each {STEP} solves, if they looked after each solve, at these marks only, or never before. The client asks itself, looks at its own limits between its rounds only, and the probes follow in rotation",
             "request | looks after each solve | of these, a reading that says less than was published before | marks | of these, less is known with looks at the marks | and without any look before | by at most"]
    for item in region_loads():
        enough = everything(item.family) + 1
        line = program.ask([request(f"f {NEVER}", item.family, enough, (enough,))], program.path.parent / "one.tix")[0]
        points = range(STEP, enough + 1 - answer(line, 2, False).end.left + STEP, STEP)
        texts = [request(f"F {NEVER}", item.family, enough, every(size, points[-1])) for size in (1, STEP)]
        each, some = (answer(line, n + 1, True) for line, n in zip(side_by_side(program, texts), (points[-1], len(points)), strict=True))
        less = [(seen.width - each.seen[p].width, seen.own[1] - seen.own[0] - each.seen[p].width) for p, seen in zip(points, some.seen[1:], strict=True)]
        lines.append(" | ".join(map(str, [item.name, len(each.seen), sum(s.own != (s.low, s.high) for s in each.seen), len(points), sum(a > 0 for a, _ in less), sum(b > 0 for _, b in less), max(b for _, b in less)])))
    return lines


def counted(program: Program) -> list[str]:
    lines = ["what one request does. Credit and budget are enough for all pairs and triples; pairs that share nothing are found by position first",
             "regions read: a region's ledger, limits and next question from the whole ledger. cells: looked up in a ledger. renamed: thirds that are copied into the ledger of a region. settled: how often the queues were brought up to date ahead",
             "request | the number | way | published | looks | probes | queues made | next questions looked for | cells | renamed | settled"]
    for item, way in cases():
        line, ticks = program.work(asked_of(item, way))
        # Agda writes QQ for a first Q.
        queues, client = program.functions(ticks, "CA37S.QQueues"), program.functions(ticks, "CA37S.Client")
        lines.append(" | ".join(map(str, [item.name, item.union, way.name, *ending(item, way, line), queues["new'45'queue"], queues["next'45'at"], program.functions(ticks, "CA30R.Ledger")["look"],
                                          program.functions(ticks, "CA36D.Regions")["renamed"], client["queues'45'done"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

def measured(program: Path, rounds: int, raw: Path) -> None:
    _asks.append(lambda text: subprocess.run([str(program)], input=text, capture_output=True, text=True, timeout=LIMIT).stdout.strip())
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for item, way in cases():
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
    for part in ("src", "clients", "ca37s"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca37s", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    program = new_program(root / "out" / "Main", root / "ca37s" / ".hpc")
    _asks.append(lambda text: program.ask([text], program.path.parent / "one.tix")[0])
    return program


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = build(Path(name), "-fhpc")
                report = "\n".join([*compared(program), *known(program), *counted(program)]) + "\n"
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
