#!/usr/bin/env python3
"""Step CA33D: the exact number of a union from pairs and triples, if the blocks fall into three classes of blocks that are apart.
Each verdict is compared with an account that lists the rows of each block, and what the program does is counted and timed
(doc/reports/REPORT-CA33D.md). Run by hand; the study's check covers agda/clients/CA33D and agda/test/refused/CA33D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33d/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33d/run.py record'         the same, but write agda/ca33d/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33d/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`): each process writes down how often each function was entered. The program that is timed is
built apart, without it. The Agda sources and the code that Agda generates are not changed. Needs `agda` of the study's pin on the
PATH, and works on a copy.
"""
import csv
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from ast import literal_eval
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from itertools import combinations, product
from math import comb
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca33d" / "recorded.txt"
MALFORMED: Final = ("v", "v 0", "v 0 1 1 1 1 1 0 0", "v 0 2 1 1 1 1 0 0 0", "v 0 1 1 1 1 1 5 0 0", "v 0 1 1 1 1 1 0 0 3", "v 0 1 1 1 1 1 0 0 0 7", "q 0 1 1 1 1 1 0 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca33d: {message}")


type Row = tuple[int, ...]


@dataclass(frozen=True)
class Fixed:
    """The name has this bit. A name is counted from the newest one, which is 0."""
    name: int
    bit: int

    def numbers(self) -> list[int]:
        return [self.bit, self.name]

    def holds(self, row: Row) -> bool:
        return row[self.name] == self.bit


@dataclass(frozen=True)
class Related:
    """The two names have the same bit, or different ones."""
    differ: bool
    left: int
    right: int

    def numbers(self) -> list[int]:
        return [2 + self.differ, self.left, self.right]

    def holds(self, row: Row) -> bool:
        return (row[self.left] != row[self.right]) == self.differ


@dataclass(frozen=True)
class Block:
    names: int
    selected: tuple[int, ...]
    says: tuple[Fixed | Related, ...]

    def numbers(self) -> list[int]:
        return [self.names, *self.selected, len(self.says), *(n for c in self.says for n in c.numbers())]

    def tuples(self) -> frozenset[Row]:
        """From all rows of the block"""
        return frozenset(tuple(row[x] for x in self.selected) for row in product((0, 1), repeat=self.names) if all(c.holds(row) for c in self.says))


@dataclass(frozen=True)
class Family:
    """The blocks in order"""
    positions: int
    blocks: tuple[Block, ...]

    def __post_init__(self) -> None:
        if any(len(b.selected) != self.positions for b in self.blocks):
            raise ValueError("the blocks aren't aligned")

    def everything(self) -> int:
        """Enough for all pairs and triples"""
        return comb(len(self.blocks), 2) + comb(len(self.blocks), 3)

    def text(self, asked: "Asked", classes: tuple[int, ...]) -> str:
        if len(classes) != len(self.blocks):
            raise ValueError("a class for each block")
        numbers = [asked.period, len(asked.parts), *asked.parts, self.positions, len(self.blocks), *(n for b in self.blocks for n in b.numbers()), *classes]
        return " ".join([asked.engine, *map(str, numbers)])

    def named(self) -> tuple[Block, ...]:
        """A block's name counts from the newest one."""
        return tuple(reversed(self.blocks))


@dataclass(frozen=True)
class Asked:
    engine: str
    period: int
    parts: tuple[int, ...]

    def title(self) -> str:
        return WAYS[self.engine] if self.engine == "m" else f"{WAYS[self.engine]} | {sum(self.parts)}"


WAYS: Final = {"g": "CA32R", "v": "CA32R, verdict in the end", "e": "CA32R, verdict each time", "m": "what is lacking, all at once | -"}


def small(rng: random.Random) -> Iterator[Family]:
    # All triples of the blocks of two names with at most one condition that show the older name
    conditions: list[Fixed | Related] = [Fixed(x, b) for x in range(2) for b in range(2)]
    conditions += [Related(d, x, y) for x in range(2) for y in range(2) for d in (False, True)]
    ones = [Block(2, (1,), ()), *(Block(2, (1,), (c,)) for c in conditions)]
    for a, b, c in product(ones, repeat=3):
        yield Family(1, (a, b, c))

    def block(positions: int) -> Block:
        names = rng.randrange(1, 5)

        def condition() -> Fixed | Related:
            x, y = rng.randrange(names), rng.randrange(names)
            return Fixed(x, rng.randrange(2)) if rng.random() < .5 else Related(rng.random() < .5, x, y)

        return Block(names, tuple(rng.randrange(names) for _ in range(positions)), tuple(condition() for _ in range(rng.randrange(5))))

    for _ in range(3000):
        positions, size = rng.randrange(5), rng.randrange(7)
        yield Family(positions, tuple(block(positions) for _ in range(size)))

    # Large images over the same names, so that many triples share something. All names are shown.
    def said(width: int) -> Fixed | Related:
        x, y = rng.sample(range(width), 2)
        return Fixed(x, rng.randrange(2)) if rng.random() < .5 else Related(rng.random() < .5, x, y)

    for _ in range(3000):
        width, size = rng.randrange(3, 6), rng.randrange(4, 7)
        yield Family(width, tuple(Block(width, tuple(range(width)), tuple(said(width) for _ in range(rng.randrange(1, 4)))) for _ in range(size)))


# ---------------------------------------------------------------------------------------------------------------------
# The program, and what one run of it does

@dataclass(frozen=True)
class Program:
    path: Path
    mixes: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]:
        counts.unlink(missing_ok=True)
        done = subprocess.run([str(self.path)], input="\n".join(requests), capture_output=True, text=True, timeout=600,
                              env={**os.environ, "HPCTIXFILE": str(counts)}, cwd=self.path.parent)
        if done.returncode != 0:
            fail(f"the program stopped: {done.stderr}")
        answers = done.stdout.splitlines()
        if len(answers) != len(requests):
            fail(f"{len(requests)} requests, {len(answers)} lines")
        return answers

    def functions(self, counts: str, module: str) -> dict[str, int]:
        """How often each function of the generated module was entered."""
        name = f"MAlonzo.Code.{module}"
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.mixes / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        entered = Counter[str]()
        for box, n in zip(boxes, ticks[2].split(","), strict=True):
            if found := re.fullmatch(r'''TopLevelBox \["(?:du|d)_([\w']+?)_\d+"\]''', box):
                entered[found[1]] += int(n)
        return entered

    def work(self, request: str) -> tuple[str, str]:
        counts = self.path.parent / "one.tix"
        answer = self.ask([request], counts)[0]
        return answer, counts.read_text()


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca33d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca33d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca33d" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Known:
    """The verdict is a number."""
    number: int

    def __str__(self) -> str:
        return str(self.number)


@dataclass(frozen=True)
class Together:
    """Two blocks of one class that aren't known to be apart, and how many more there are"""
    earlier: int
    later: int
    more: int

    def __str__(self) -> str:
        return f"{self.more + 1} pairs in one class"


@dataclass(frozen=True)
class Lacking:
    pairs: int
    triples: int

    def __str__(self) -> str:
        return f"lacks {self.pairs} pairs and {self.triples} triples"


type Verdict = Known | Together | Lacking


@dataclass(frozen=True)
class Seen:
    """What is printed after each part"""
    low: int
    high: int
    paid: int
    left: int
    verdict: Verdict | None


def a_verdict(numbers: Iterator[int]) -> Verdict:
    match next(numbers):
        case 0:
            return Known(next(numbers))
        case 1:
            return Together(next(numbers), next(numbers), next(numbers))
        case 2:
            return Lacking(next(numbers), next(numbers))
        case other:
            fail(f"no verdict: {other}")


def seen_after(asked: Asked, line: str) -> list[Seen]:
    numbers = iter([int(n) for n in line.split()])
    found = list[Seen]()
    for part in range(len(asked.parts) + 1):
        limits = [next(numbers) for _ in range(4)]
        with_verdict = asked.engine == "e" or asked.engine == "v" and part == len(asked.parts)
        found.append(Seen(limits[0], limits[1], limits[2], limits[3], a_verdict(numbers) if with_verdict else None))
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return found


@dataclass(frozen=True)
class Completed:
    """The verdict without a solve, how many answers were given, and the verdict with them"""
    before: Verdict
    given: int
    after: Verdict


def completed(line: str) -> Completed:
    numbers = iter([int(n) for n in line.split()])
    found = Completed(a_verdict(numbers), next(numbers), a_verdict(numbers))
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return found


def fixed(block: Block) -> tuple[int | None, ...]:
    """The bit that the first condition of the form "is 0" or "is 1" gives to the name at each position"""
    return tuple(next((c.bit for c in block.says if isinstance(c, Fixed) and c.name == x), None) for x in block.selected)


def by_position(family: Family) -> frozenset[tuple[int, int]]:
    marks = [fixed(b) for b in family.named()]
    return frozenset((a, b) for a, b in combinations(range(len(marks)), 2) if any({p, q} == {0, 1} for p, q in zip(marks[a], marks[b], strict=True)))


def first_fit(family: Family) -> tuple[int, ...] | None:
    """Each block goes to the first class in which it is apart by position from all that are there."""
    marks = [fixed(b) for b in family.blocks]
    classes = list[int]()
    for i, mark in enumerate(marks):
        free = [c for c in range(3) if all(any({p, q} == {0, 1} for p, q in zip(mark, marks[k], strict=True)) for k in range(i) if classes[k] == c)]
        if not free:
            return None
        classes.append(free[0])
    return tuple(classes)


def expected(family: Family, classes: tuple[int, ...]) -> Verdict:
    """The verdict without a solve: a pair is known to be empty if it is apart by position or one of the two is empty. Names count from the newest."""
    apart, sizes, named = by_position(family), [len(b.tuples()) for b in family.named()], classes[::-1]
    empty = {(a, b) for a, b in combinations(range(len(sizes)), 2) if (a, b) in apart or 0 in (sizes[a], sizes[b])}
    within = [(b, a) for a, b in combinations(range(len(sizes)), 2) if named[a] == named[b] and (a, b) not in empty]
    if within:
        return Together(*within[0], len(within) - 1)
    pairs = [p for p in combinations(range(len(sizes)), 2) if named[p[0]] != named[p[1]] and p not in empty]
    triples = [t for t in combinations(range(len(sizes)), 3) if len({named[i] for i in t}) == 3 and not any(p in empty for p in combinations(t, 2))]
    return Lacking(len(pairs), len(triples)) if pairs or triples else Known(sum(sizes))


def compared(program: Program) -> list[str]:
    rng = random.Random(34)
    asked = list[tuple[Family, tuple[int, ...], str]]()
    for family in small(random.Random(33)):
        if fit := first_fit(family):
            asked.append((family, fit, "classes that fit"))
        asked.append((family, tuple(rng.randrange(3) for _ in family.blocks), "random classes"))
    every = program.path.parent / "all.tix"
    amounts = Counter[str]()
    client = [(f, c, w, Asked("e", 0, (1,) * f.everything())) for f, c, w in asked]
    lines = program.ask([f.text(Asked("m", 0, ()), c) for f, c, _ in asked], every)
    each = program.ask([f.text(a, c) for f, c, _, a in client], every)
    for (family, classes, title, ask), line, steps_line in zip(client, lines, each, strict=True):
        images = [b.tuples() for b in family.named()]
        shown = Counter(row for image in images for row in image)
        union, named = len(shown), classes[::-1]
        sharing = [(b, a) for a, b in combinations(range(len(images)), 2) if named[a] == named[b] and images[a] & images[b]]
        found, first = completed(line), expected(family, classes)
        want = 0 if not isinstance(first, Lacking) else first.pairs + first.triples
        if found.before != first or found.given != want or found.after != (first if isinstance(first, Together) else Known(union)):
            fail(f"{family}, {classes}: {found}, and not {first}, then the number {union}")
        steps = seen_after(ask, steps_line)
        for step in steps:
            match step.verdict:
                case Known(number) if number == union and not sharing:
                    pass
                case Lacking() if not sharing:
                    pass
                case Together(a, b, more) if named[a] == named[b] and more + 1 >= len(sharing):
                    pass
                case _:
                    fail(f"{family}, {classes}: {step}, and the number is {union}")
        end = steps[-1]
        amounts[f"{title}: families"] += 1
        amounts[f"{title}: the verdict is a number without a solve"] += isinstance(first, Known)
        amounts[f"{title}: it is a number with the answers that it lacks"] += isinstance(first, Lacking)
        amounts[f"{title}: refused, two of a class aren't apart by position"] += isinstance(first, Together)
        amounts[f"{title}: of these, no two of a class share anything"] += isinstance(first, Together) and not sharing
        amounts[f"{title}: after CA32R's client the verdict is a number"] += isinstance(end.verdict, Known)
        amounts[f"{title}: of these, the client's own limits don't meet"] += isinstance(end.verdict, Known) and end.low < end.high
        amounts[f"{title}: the client's limits meet, and the verdict is no number"] += end.low == end.high and not isinstance(end.verdict, Known)
        amounts[f"{title}: a number, then none after more solves"] += any(isinstance(s.verdict, Known) and not isinstance(t.verdict, Known) for s, t in zip(steps, steps[1:]))
        amounts[f"{title}: refused after all solves, though no tuple is in four blocks"] += isinstance(end.verdict, Together) and max(shown.values(), default=0) <= 3
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return ["compared: families of up to 6 blocks, without a solve, with the answers that are lacking, and after every number of solves of CA32R's client",
            *(f"{name}: {amount}" for name, amount in amounts.items()), f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    """The number is worked out by hand, not from rows."""
    name: str
    family: Family
    classes: tuple[int, ...]
    union: int


def steps(size: int) -> tuple[int, list[Block]]:
    """The older names count in unary, block i shows the counts i and i + 1, and the 4 newer names are free. So neighbours share one count."""
    width = size + 4
    return width, [Block(width, tuple(range(width)), tuple(Fixed(4 + k, int(k < i)) for k in range(size) if k != i)) for i in range(size)]


def path(size: int) -> Family:
    width, blocks = steps(size)
    return Family(width, tuple(blocks))


def two(size: int) -> Family:
    """The same, but one more name is shown, and is 0 in the even blocks and 1 in the odd ones. So there are two images."""
    return Family(9, tuple(Block(17, tuple(range(8, 17)), (Fixed(16, i % 2), *(Related(bool(i >> x & 1), x, x + 8) for x in range(8)))) for i in range(size)))


def alone(size: int) -> Family:
    """Of 10 bits, each block says that one of them is 1. So each two blocks share a half of each."""
    return Family(10, tuple(Block(10, tuple(range(10)), (Fixed(i, 1),)) for i in range(size)))


def plane(directions: int, bits: int, direction: int, number: int) -> Block:
    """Each direction has a coordinate of so many bits. This block shows all points with one number there."""
    width = directions * bits
    return Block(width, tuple(range(width)), tuple(Fixed(direction * bits + k, number >> k & 1) for k in range(bits)))


def cells(rows: int, columns: int) -> Family:
    """A table of 64 by 64. Some blocks show a row each, and then the others a column each."""
    return Family(12, (*(plane(2, 6, 1, i) for i in range(rows)), *(plane(2, 6, 0, i) for i in range(columns))))


def space(*numbers: int) -> Family:
    """16 by 16 by 16 points. Some blocks show a plane each, in three directions."""
    return Family(12, tuple(plane(3, 4, direction, i) for direction, number in enumerate(numbers) for i in range(number)))


def sums(odd: bool, free: int) -> Family:
    """The two families of CA31D.Controls, with some more names that are shown and that nothing is said of"""
    width = 3 + free
    return Family(width, tuple(Block(width, tuple(range(width)), (says,)) for says in (Fixed(2, 1), Related(True, 2, 1), Related(True, 1, 0), Fixed(0, int(not odd)))))


def loads() -> Iterator[Load]:
    space_of = (*([0] * 14), *([1] * 13), *([2] * 13))
    yield Load("14 + 13 + 13 planes", space(14, 13, 13), space_of, 4096 - 2 * 3 * 3)
    yield Load("the same, one plane in a wrong class", space(14, 13, 13), (*space_of[:-1], 1), 4096 - 2 * 3 * 3)
    yield Load("20 rows and 20 columns", cells(20, 20), (0,) * 20 + (1,) * 20, 4096 - 44 ** 2)
    yield Load("40 blocks in a path", path(40), (0, 1) * 20, 16 * 41)
    yield Load("40 blocks with two images", two(40), (0, 1) * 20, 512)
    yield Load("10 blocks with one bit each", alone(10), (0, 1, 2) * 3 + (0,), 2 ** 10 - 1)
    yield Load("even sums", sums(False, 0), (0, 1, 2, 0), 7)
    yield Load("odd sums", sums(True, 0), (0, 1, 2, 0), 8)


def asked_of(item: Load) -> list[Asked]:
    """With as many solves as there are pairs, and with enough for all triples too. A look after as many solves as there are further blocks"""
    one = len(item.family.blocks) - 1
    return [*(Asked(engine, one, (allowed,)) for allowed in (comb(one + 1, 2), item.family.everything()) for engine in "gv"), Asked("m", one, ())]


def ending(item: Load, asked: Asked, line: str) -> tuple[str, Verdict | None, int]:
    """The limits in the end, the verdict, and the solves"""
    verdict: Verdict | None
    if asked.engine == "m":
        whole = completed(line)
        limits, verdict, paid = "-", whole.after, whole.given
    else:
        end = seen_after(asked, line)[-1]
        limits, verdict, paid = f"{end.low}-{end.high}", end.verdict, end.paid
        if not end.low <= item.union <= end.high:
            fail(f"{item.name}, {asked.title()}: {line}; the number is {item.union}")
    if isinstance(verdict, Known) and verdict.number != item.union:
        fail(f"{item.name}, {asked.title()}: {line}; the number is {item.union}")
    return limits, verdict, paid


def counted(program: Program) -> list[str]:
    lines = ["what one request does. All pairs are tested by position first; the upper limit first, a look after as many solves as there are further blocks",
             "paid: pairs and triples; needed: what the verdict lacks before the first solve; extra: paid, and not needed; cells: looked up in the ledger; low: how often what is certain of a triple is asked for",
             "request | the number | way | allowed | limits | verdict | paid | needed | extra | cells | low"]
    for item in loads():
        start = completed(program.work(item.family.text(Asked("m", 0, ()), item.classes))[0]).before
        needed = start.pairs + start.triples if isinstance(start, Lacking) else None
        for asked in asked_of(item):
            answer, ticks = program.work(item.family.text(asked, item.classes))
            limits, verdict, paid = ending(item, asked, answer)
            now = needed if isinstance(verdict, Known) else needed - verdict.pairs - verdict.triples if needed is not None and isinstance(verdict, Lacking) else None
            ledger = program.functions(ticks, "CA30R.Ledger")
            lines.append(" | ".join(map(str, [item.name, item.union, asked.title(), limits, verdict or "-", paid, "-" if needed is None else needed, "-" if now is None else paid - now,
                                              ledger["look"], ledger["certain"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

LIMIT: Final = 60.0
HEAP: Final = "2g"


@dataclass(frozen=True)
class Sample:
    elapsed: float
    allocated: float
    live: float


def timed(program: Path, requests: list[str], want: list[str], *options: str) -> Sample:
    with tempfile.TemporaryDirectory() as name:
        numbers = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{HEAP}", f"-t{numbers}", "--machine-readable", *options, "-RTS"], input="\n".join(requests),
                              capture_output=True, text=True, timeout=LIMIT)
        if done.returncode != 0 or done.stdout.splitlines() != want:
            fail(f"{requests[0]}: the timed program stopped or prints something else: {done.stderr}")
        table: dict[str, str] = dict(literal_eval("\n".join(numbers.read_text().splitlines()[1:])))
    return Sample(1000 * float(table["total_wall_seconds"]), int(table["bytes allocated"]) / 1e6, int(table["max_bytes_used"]) / 1e6)


def spread(values: list[float]) -> str:
    return f"{statistics.median(values):.2f} ({min(values):.2f}-{max(values):.2f})"


def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "- | -", [], [])]
    for item in loads():
        for asked in asked_of(item):
            request = item.family.text(asked, item.classes)
            answer = subprocess.run([str(program)], input=request, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            ending(item, asked, answer)
            plan.append((item.name, asked.title(), [request], [answer]))
    taken: dict[tuple[str, str], list[Sample]] = {(name, engine): [] for name, engine, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way and allowance", "requests", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 5 % len(plan)
            for name, engine, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, engine].append(sample)
                    table.writerow([turn, name, engine, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none of them stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | way | allowed | requests | elapsed ms: median (range) | allocated MB | live MB")
    for name, engine, requests, want in plan:
        runs = taken[name, engine]
        try:
            live = f"{timed(program, requests, want, '-G1', '-A64k', '-F0.1').live:.2f}"
        except subprocess.TimeoutExpired:
            live = f"stopped at {LIMIT:.0f} s"
        print(f"{name} | {engine} | {len(requests)} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live}")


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
