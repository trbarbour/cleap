#!/usr/bin/env python3
"""Step CA33R: CA33F's client with a certificate beside it, which stops it as soon as it has the number.
The client is compared with CA33F's and with an account that lists the rows of each block, and what the program does is counted
and timed (doc/reports/REPORT-CA33R.md). Run by hand; the study's check covers agda/clients/CA33R and agda/test/refused/CA33R only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33r/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33r/run.py record'         the same, but write agda/ca33r/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33r/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from collections.abc import Iterator, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import combinations, product
from math import comb
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca33r" / "recorded.txt"
MALFORMED: Final = ("s", "s 0", "s 0 0 1 1 1 1 1 0 0", "s 0 0 2 1 1 1 1 0 0 0", "s 0 0 1 1 1 1 1 5 0 0", "s 0 0 1 1 1 1 1 0 0 3", "s 0 0 1 1 1 1 1 0 0 0 7", "q 0 0 1 1 1 1 1 0 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca33r: {message}")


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
        numbers = [int(asked.gaining), asked.period, len(asked.parts), *asked.parts, self.positions, len(self.blocks), *(n for b in self.blocks for n in b.numbers()), *classes]
        return " ".join([asked.engine, *map(str, numbers)])

    def named(self) -> tuple[Block, ...]:
        """A block's name counts from the newest one."""
        return tuple(reversed(self.blocks))


@dataclass(frozen=True)
class Asked:
    engine: str
    gaining: bool
    period: int
    parts: tuple[int, ...]

    def title(self) -> str:
        return f"{CHOICES[self.gaining]}, {WAYS[self.engine]} | {sum(self.parts)}"


WAYS: Final = {"c": "CA33F", "s": "with the certificate", "v": "the whole verdict each time"}
CHOICES: Final = {False: "all earlier", True: "those that gain"}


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
    for part in ("src", "clients", "ca33r"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca33r", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca33r" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Counted:
    """The certificate has a number."""
    number: int

    def __str__(self) -> str:
        return str(self.number)


@dataclass(frozen=True)
class Refused:
    """These two blocks of one class aren't apart."""
    earlier: int
    later: int

    def __str__(self) -> str:
        return "refused"


@dataclass(frozen=True)
class Waits:
    needs: int

    def __str__(self) -> str:
        return f"{self.needs} to go"


type Certificate = Counted | Refused | Waits


@dataclass(frozen=True)
class Seen:
    """What is printed after each part"""
    low: int
    high: int
    paid: int
    left: int
    certificate: Certificate | None


def a_certificate(numbers: Iterator[int]) -> Certificate:
    match next(numbers):
        case 0:
            return Counted(next(numbers))
        case 1:
            return Refused(next(numbers), next(numbers))
        case 2:
            return Waits(next(numbers))
        case other:
            fail(f"no certificate: {other}")


def seen_after(asked: Asked, line: str) -> list[Seen]:
    numbers = iter([int(n) for n in line.split()])
    found = [Seen(next(numbers), next(numbers), next(numbers), next(numbers), a_certificate(numbers) if asked.engine == "s" else None) for _ in range(len(asked.parts) + 1)]
    if list(numbers):
        fail(f"more than was asked for: {line}")
    return found


def apart(images: list[frozenset[Row]], classes: tuple[int, ...]) -> bool:
    return not any(classes[a] == classes[b] and images[a] & images[b] for a, b in combinations(range(len(images)), 2))


def split(total: int, rng: random.Random) -> tuple[int, ...]:
    """The same solves in other parts, some of them empty"""
    cuts = sorted(rng.randrange(total + 1) for _ in range(4))
    return tuple(b - a for a, b in zip([0, *cuts], [*cuts, total]))


def compared(program: Program) -> list[str]:
    rng = random.Random(34)
    families = list(small(random.Random(33)))
    images = [[b.tuples() for b in f.blocks] for f in families]
    right = [next((c for c in product(range(3), repeat=len(f.blocks)) if apart(i, c)), None) for f, i in zip(families, images, strict=True)]
    wrong = [tuple(rng.randrange(3) for _ in f.blocks) for f in families]
    sides: dict[str, Sequence[tuple[int, ...] | None]] = {"right classes": right, "random classes": wrong}

    def ask(requests: list[str]) -> list[str]:
        """Four processes side by side. Each writes its own counts, which nobody reads."""
        size = len(requests) // 4 + 1
        with ThreadPoolExecutor(4) as pool:
            return [line for lines in pool.map(lambda k: program.ask(requests[k * size:(k + 1) * size], program.path.parent / f"all{k}.tix"), range(4)) for line in lines]

    lines = [f"compared: {len(families)} families of up to 6 blocks, after every number of solves, with one more than there are pairs and triples",
             "paid: all solves together, of CA33F's client and with the certificate. The families with fewer and with more of them, those where the certificate is ahead at some allowance,",
             "those where it stopped the client before its own limits met, those done without the number, CA33F's and with the certificate, and the certificates that are refused",
             "classes | looks | way | families | paid, CA33F | paid | fewer | more | ahead | stopped | without, CA33F | without | refused"]
    for side, classes in sides.items():
        with_classes = [(f, i, c) for f, i, c in zip(families, images, classes, strict=True) if c is not None]
        for period, gaining in product((0, 1), (False, True)):
            ones = [(1,) * (f.everything() + 1) for f, _, _ in with_classes]
            before = ask([f.text(Asked("c", gaining, period, o), c) for (f, _, c), o in zip(with_classes, ones, strict=True)])
            after = ask([f.text(Asked("s", gaining, period, o), c) for (f, _, c), o in zip(with_classes, ones, strict=True)])
            parts = [split(rng.randrange(f.everything() + 2), rng) for f, _, _ in with_classes]
            other = ask([f.text(Asked("s", gaining, period, p), c) for (f, _, c), p in zip(with_classes, parts, strict=True)])
            amounts = Counter[str]()
            for ((family, shown, c), o, p), (b_line, s_line, p_line) in zip(zip(with_classes, ones, parts, strict=True), zip(before, after, other, strict=True), strict=True):
                union, named, by_name = len(frozenset(row for image in shown for row in image)), c[::-1], shown[::-1]
                old, new = seen_after(Asked("c", gaining, period, o), b_line), seen_after(Asked("s", gaining, period, o), s_line)
                if any(not s.low <= union <= s.high or s.paid + s.left != k for k, s in enumerate(new)) or any(s.low > t.low or s.high < t.high for s, t in zip(new, new[1:])):
                    fail(f"{family}, {c}: {new}, and the number is {union}")
                if any(s.low < t.low or s.high > t.high for s, t in zip(new, old, strict=True)):
                    fail(f"{family}, {c}: behind CA33F's client: {new}, {old}")
                if seen_after(Asked("s", gaining, period, p), p_line)[-1] != new[sum(p)]:
                    fail(f"{family}, {c}: the parts {p} matter")
                for s in new:
                    match s.certificate:
                        case Counted(number) if number == union and s.low == s.high:
                            pass
                        case Refused(x, y) if x != y and named[x] == named[y] and by_name[x] & by_name[y]:
                            pass
                        case Waits():
                            pass
                        case _:
                            fail(f"{family}, {c}: {s}, and the number is {union}")
                end, was = new[-1], old[-1]
                # One solve is left over. So the number is known, or the classes are wrong.
                if end.low < end.high and not isinstance(end.certificate, Refused) or not end.left:
                    fail(f"{family}, {c}: {end}")
                if isinstance(end.certificate, Refused) and (end.low, end.high, end.paid) != (was.low, was.high, was.paid):
                    fail(f"{family}, {c}: refused, and not like CA33F's client: {end}, {was}")
                amounts["paid, CA33F"] += was.paid
                amounts["paid"] += end.paid
                amounts["fewer"] += end.paid < was.paid
                amounts["more"] += end.paid > was.paid
                amounts["ahead"] += any(s.low > t.low or s.high < t.high for s, t in zip(new, old, strict=True))
                amounts["stopped"] += isinstance(end.certificate, Counted) and old[end.paid].low < old[end.paid].high
                amounts["without, CA33F"] += was.low < was.high
                amounts["without"] += end.low < end.high
                amounts["refused"] += isinstance(end.certificate, Refused)
            lines.append(" | ".join([side, "after each solve" if period else "between the rounds", CHOICES[gaining], str(len(with_classes)), *(str(amounts[k]) for k in lines[3].split(" | ")[4:])]))
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, f"refused: {len(MALFORMED)} malformed requests"]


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


def lines_of(bits: int, turns: int) -> Family:
    """A square with so many bits on each side. The blocks show its rows, its columns, and then for each turn all lines on which y is x with its bits turned round, xor a number."""
    width = 2 * bits
    turned = [Block(width, tuple(range(width)), tuple(Related(bool(number >> k & 1), bits + k, (k + turn) % bits) for k in range(bits))) for turn in range(turns) for number in range(1 << bits)]
    return Family(width, (*(plane(2, bits, direction, i) for direction in (1, 0) for i in range(1 << bits)), *turned))


def loads() -> Iterator[Load]:
    space_of = (*([0] * 14), *([1] * 13), *([2] * 13))
    yield Load("14 + 13 + 13 planes", space(14, 13, 13), space_of, 4096 - 2 * 3 * 3)
    yield Load("the same, one plane in a wrong class", space(14, 13, 13), (*space_of[:-1], 1), 4096 - 2 * 3 * 3)
    yield Load("40 lines in five directions", lines_of(3, 3), tuple(min(i // 8, 2) for i in range(40)), 64)
    yield Load("20 rows and 20 columns", cells(20, 20), (0,) * 20 + (1,) * 20, 4096 - 44 ** 2)
    yield Load("40 blocks in a path", path(40), (0, 1) * 20, 16 * 41)
    yield Load("40 blocks with two images", two(40), (0, 1) * 20, 512)
    yield Load("10 blocks with one bit each", alone(10), (0, 1, 2) * 3 + (0,), 2 ** 10 - 1)
    yield Load("odd sums", sums(True, 0), (0, 1, 2, 0), 8)


def asked_of(item: Load) -> list[Asked]:
    """With enough for all pairs and triples. A look after as many solves as there are further blocks. For the planes also with as many solves as pairs, and with one less than they need"""
    one = len(item.family.blocks) - 1
    allowed = (comb(one + 1, 2), 2898, item.family.everything()) if item.name == "14 + 13 + 13 planes" else (item.family.everything(),)
    return [Asked(engine, True, one, (a,)) for a in allowed for engine in "csv"]


def ending(item: Load, asked: Asked, line: str) -> Seen:
    """What is known in the end"""
    end = seen_after(asked, line)[-1]
    if not end.low <= item.union <= end.high or isinstance(end.certificate, Counted) and (end.certificate.number != item.union or end.low != end.high):
        fail(f"{item.name}, {asked.title()}: {line}; the number is {item.union}")
    return end


def counted(program: Program) -> list[str]:
    lines = ["what one request does. All pairs are tested by position first; the upper limit first, a look after as many solves as there are further blocks",
             "paid: pairs and triples; cells: looked up in the ledger; low: how often what is certain of a triple is asked for; passed: questions that the certificate went through",
             "request | the number | way | allowed | limits | certificate | paid | cells | low | passed"]
    for item in loads():
        for asked in asked_of(item):
            answer, ticks = program.work(item.family.text(asked, item.classes))
            end = ending(item, asked, answer)
            ledger = program.functions(ticks, "CA30R.Ledger")
            lines.append(" | ".join(map(str, [item.name, item.union, asked.title(), f"{end.low}-{end.high}", end.certificate or "-", end.paid, ledger["look"], ledger["certain"],
                                              program.functions(ticks, "CA33R.Certificate")["take"]])))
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
