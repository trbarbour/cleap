#!/usr/bin/env python3
"""Step CA37F: a cheap look for five blocks that share a tuple, compiled (doc/reports/REPORT-CA37F.md). Run by hand; the study's check covers
agda/clients/CA37F and agda/test/refused/CA37F.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37f/run.py check'                 the replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37f/run.py record'                the same, but write agda/ca37f/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37f/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine

The requests are explained in agda/clients/CA37F/Program.agda. The families are CA36R's. The account has only the rows that each block shows, as bits of a
number. It tries each anchor with each choice of the others, where the program takes the largest. The newest block is 0.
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
from functools import cached_property, reduce
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from math import comb
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca37f" / "recorded.txt"
HELD_OUT: Final = 3000
type Members = tuple[int, ...]
type Turn = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37f: {message}")


class Block(Protocol):
    def tuples(self) -> frozenset[tuple[int, ...]]: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...


class Of(Protocol):
    @property
    def family(self) -> Family: ...


class Reply(Protocol):
    @property
    def low(self) -> int: ...
    @property
    def high(self) -> int: ...
    @property
    def stand(self) -> str: ...
    @property
    def left(self) -> int: ...
    @property
    def paid(self) -> tuple[Members, ...]: ...
    @property
    def fours(self) -> tuple[tuple[Members, int], ...]: ...
    @property
    def known(self) -> bool: ...


class Program(Protocol):
    path: Path
    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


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
_count: Final = landed("ca36r")
PLENTY: Final[int] = _count.PLENTY
held_out: Final[Callable[[random.Random, int], Iterator[Of]]] = _count.held_out
families_of_five: Final[Callable[[Sequence[int]], Iterator[tuple[tuple[int, ...], int]]]] = _count.families_of_five
family_of: Final[Callable[[int, tuple[Block, ...]], Family]] = _count.family_of
new_family: Final[Callable[[int, tuple[Block, ...]], Family]] = _count.new_family
new_block: Final[Callable[..., Block]] = _count.new_block
fixed: Final[Callable[[int, int], object]] = _count.fixed
images: Final[Callable[[], dict[int, Block]]] = _count.images
request: Final[Callable[[str, Family, object], str]] = _count.request
as_asked: Final[Callable[..., object]] = _count.as_asked
read: Final[Callable[[str], Reply]] = _count.reply
asked_all: Final[Callable[[Program, Sequence[str]], list[str]]] = _count.asked_all
new_program: Final[Callable[[Path, Path], Program]] = _count.new_program
timed: Final[Callable[..., Sample]] = _count.timed
spread: Final[Callable[[list[float]], str]] = _count.spread
earlier_loads: Final[Callable[[], Iterator[Load]]] = _count.loads
NO_FOURS: Final = as_asked(((PLENTY, 0),))
ALL_FOURS: Final = as_asked(((PLENTY, PLENTY),))


# ---------------------------------------------------------------------------------------------------------------------
# The account and the replies

@dataclass(frozen=True)
class Rows:
    masks: tuple[int, ...]

    def shared(self, members: Members) -> int:
        return reduce(lambda a, b: a & b, (self.masks[m] for m in members)).bit_count()

    @cached_property
    def common(self) -> int:
        """The most that five of them share"""
        return max((self.shared(f) for f in combinations(range(len(self.masks)), 5)), default=0)

    @cached_property
    def misleading(self) -> bool:
        """No row is in five blocks, but some five have a row in each four."""
        return not self.common and any(all(map(self.shared, combinations(f, 4))) for f in combinations(range(len(self.masks)), 5))

    @cached_property
    def union(self) -> int:
        return reduce(lambda a, b: a | b, self.masks).bit_count()

    @cached_property
    def excess(self) -> dict[int, int]:
        """The largest one for anchors of 1, 2 and 3. Not above 0 if the inequality says nothing"""
        everyone = range(len(self.masks))
        return {r: max(sum(self.shared((*ps, b)) for b in bs) - (4 - r) * self.shared(ps) for ps in combinations(everyone, r) for bs in combinations([m for m in everyone if m not in ps], 5 - r))
                for r in (1, 2, 3)}


def rows_of(family: Family) -> Rows:
    rows = list(product((0, 1), repeat=family.positions))
    shown = [b.tuples() for b in family.blocks[::-1]]
    return Rows(tuple(sum(1 << i for i, row in enumerate(rows) if row in some) for some in shown))


@dataclass(frozen=True)
class Look:
    count: Reply
    shares: int                 # 0: no five was found
    five: Members


def looked(line: str) -> Look:
    words = line.split()
    # The last part is 0, or 1 and six numbers. What stands before it tells its own length.
    for many in (7, 1):
        if len(words) > many and words[-many] == str(many // 7):
            try:
                count = read(" ".join(words[:-many]))
            except (StopIteration, RuntimeError, SystemExit):
                continue
            return Look(count, int(words[-6]) if many == 7 else 0, tuple(map(int, words[-5:])) if many == 7 else ())
    fail(f"this can't be read: {line}")


def right(rows: Rows, got: Look, what: str) -> None:
    """Whatever is known: the limits are safe, and the five share as many as is said."""
    if not got.count.low <= rows.union <= got.count.high:
        fail(f"{what}: {rows}, {got}, and the number is {rows.union}")
    if got.shares and (len(set(got.five)) != 5 or rows.shared(got.five) < got.shares):
        fail(f"{what}: {rows}, {got}, and they share {rows.shared(got.five)}")


# ---------------------------------------------------------------------------------------------------------------------
# Compared

def left_open(program: Program) -> list[tuple[Family, int]]:
    """CA36R's selection: families of five on three bits that the client leaves open with all its probes"""
    shown = images()
    of_three = list(shown)
    standing = [(family_of(3, tuple(shown[of_three[i]] for i in chosen)), many) for chosen, many in families_of_five(of_three)]
    lines = in_parts(program, [request("O", f, as_asked((), PLENTY)) for f, _ in standing])
    return [(f, many) for (f, many), line in zip(standing, lines, strict=True) if not looked(line).count.known]


def in_parts(program: Program, lines: list[str]) -> list[str]:
    return asked_all(program, lines)


def reads(program: Program, lines: list[str]) -> tuple[int, int]:
    """How many anchors were tried, and how many numbers of further members were read"""
    size = len(lines) // 8 + 1

    def part(k: int) -> dict[str, int]:
        counts = program.path.parent / f"reads{k}.tix"
        program.ask(lines[k * size:(k + 1) * size], counts)
        return program.functions(counts.read_text(), "CA37F.Anchor")
    with ThreadPoolExecutor(4) as pool:
        parts = list(pool.map(part, [k for k in range(8) if lines[k * size:(k + 1) * size]]))
    return sum(p["at'45'most'45'of"] for p in parts), sum(p["at'45'least'45'of"] for p in parts)


def anchors(program: Program, title: str, families: list[tuple[Family, Rows, int]]) -> list[str]:
    """The three sizes of an anchor, for those that aren't settled before a four is paid"""
    before = [looked(line) for line in in_parts(program, [request("N", f, NO_FOURS) for f, _, _ in families])]
    after = [looked(line) for line in in_parts(program, [request("N", f, ALL_FOURS) for f, _, _ in families])]
    open_ones = [(f, rows, many, b, a) for (f, rows, many), b, a in zip(families, before, after, strict=True) if b.count.stand == "fours"]
    if any(not b.count.known and b.count.stand != "fours" for b in before):
        fail("pairs or triples are lacking")
    everything = sum(m for *_, m, _, _ in open_ones)
    fours = sum(m * len(a.count.fours) for _, _, m, _, a in open_ones)
    lines = ["", f"{title}: {len(families)} families, which stand for {sum(m for _, _, m in families)}. Not settled when all pairs and triples that are needed are known: {everything}. Then {fours} fours are paid for them",
             f"of these {sum(m for _, rows, m, _, _ in open_ones if rows.common)} have a row in five blocks, and {sum(m for _, rows, m, _, _ in open_ones if rows.misleading)} have five that mislead and no such row",
             "anchors | found, stopping at the first | anchors tried | numbers read | found, looking at all | anchors tried | numbers read | fours not needed | a larger number than the first"]
    for r, first, widest in ((1, "1", "U"), (2, "2", "V"), (3, "3", "W")):
        asked = ALL_FOURS if r == 3 else NO_FOURS           # for three, the fours are paid before the look
        said = {w: [looked(line) for line in in_parts(program, [request(w, f, asked) for f, *_ in open_ones])] for w in (first, widest)}
        plain = [(f, m) for f, _, m, _, _ in open_ones]
        found = [0, 0]
        spared = larger = 0
        for (f, rows, many, b, a), one, all_ in zip(open_ones, said[first], said[widest], strict=True):
            for got in (one, all_):
                right(rows, got, f"anchors of {r}")
            if all_.shares != max(0, rows.excess[r]) or bool(one.shares) != bool(all_.shares) or one.shares > all_.shares:
                fail(f"anchors of {r}: {rows}, {one}, {all_}, and the largest is {rows.excess[r]}")
            found = [found[0] + many * bool(one.shares), found[1] + many * bool(all_.shares)]
            spared += many * len(a.count.fours) * bool(one.shares) * (r < 3)
            larger += many * (all_.shares > one.shares)
        # The reads are those of the families asked, not weighted.
        tried = {w: reads(program, [request(w, f, asked) for f, _ in plain]) for w in (first, widest)}
        lines.append(" | ".join(map(str, (r, found[0], *tried[first], found[1], *tried[widest], spared if r < 3 else "-", larger))))
    return lines + stopping(program, open_ones)


def stopping(program: Program, open_ones: list[tuple[Family, Rows, int, Look, Look]]) -> list[str]:
    """CA36R's turn with the look before the fours"""
    lines = ["the turn with a look | five found, no four paid | fours paid | number known | mean width where it stopped | the same with all fours | not wider with all fours | the most that is lost"]
    for way, title in (("-", "none"), ("T", "one member, then two"), ("Q", "two members")):
        got = [after for *_, after in open_ones] if way == "-" else [looked(line) for line in in_parts(program, [request(way, f, ALL_FOURS) for f, *_ in open_ones])]
        table = Counter[str]()
        lost = 0
        for (f, rows, many, before, after), g in zip(open_ones, got, strict=True):
            right(rows, g, title)
            same = before if g.shares else after            # it paid none or all
            if g.count != same.count or g.shares and after.count.known:
                fail(f"{title}: {rows}, {g}, and without the look {same}")
            table["fours"] += many * len(g.count.fours)
            table["known"] += many * g.count.known
            if g.shares:
                width, with_all = g.count.high - g.count.low, after.count.high - after.count.low
                table["stopped"] += many
                table["width"] += many * width
                table["with all"] += many * with_all
                table["same"] += many * (width == with_all)
                lost = max(lost, width - with_all)
        stopped = table["stopped"]
        lines.append(" | ".join(map(str, (title, stopped, table["fours"], table["known"], *((f"{table['width'] / stopped:.2f}", f"{table['with all'] / stopped:.2f}", table["same"], lost) if stopped else ("-",) * 4)))))
    return lines


def with_little(program: Program, families: list[tuple[Family, Rows, int]]) -> str:
    """Small budgets, so that much isn't known. Then a look may find less, never something false."""
    draw = random.Random(3700)
    plans = [(f, rows, w, as_asked(tuple((draw.randrange(12), draw.randrange(4)) for _ in range(draw.randrange(1, 4))))) for f, rows, _ in families for w in "UVWTQ"]
    found = Counter[str]()
    for (_, rows, w, _), line in zip(plans, in_parts(program, [request(w, f, asked) for f, _, w, asked in plans]), strict=True):
        got = looked(line)
        right(rows, got, f"{w}, small budgets")
        if w in "UVW" and got.shares > max(0, rows.excess["UVW".index(w) + 1]):
            fail(f"{w}: {got}, and the largest is {rows.excess}")
        found[w] += bool(got.shares)
    return f"small budgets: {len(plans)} replies. A five was found in {', '.join(f'{n} for {w}' for w, n in sorted(found.items()))}. No reply claims too much"


def compared(program: Program) -> list[str]:
    of_five = [(f, rows_of(f), many) for f, many in left_open(program)]
    held = [(of.family, rows_of(of.family), 1) for of in held_out(random.Random(3600), HELD_OUT)]
    known = [rows for _, rows, _ in held]
    ways = {r: {i for i, rows in enumerate(known) if rows.excess[r] > 0} for r in (1, 2, 3)}
    genuine = {i for i, rows in enumerate(known) if rows.common}
    if any(not ways[r] <= genuine for r in ways):
        fail("the inequality is wrong")
    lines = ["a look for five blocks that share a tuple. The account tries each anchor with each choice of the others. The program's largest number is the account's, for each family and each size",
             f"all numbers known, no client before it, {len(held)} held-out families: {len(genuine)} have a row in five blocks. Found with one block {len(ways[1])}, with two {len(ways[2])}, with three {len(ways[3])}",
             f"found with one and not with two: {len(ways[1] - ways[2])}; with two and not with three: {len(ways[2] - ways[3])}; with none: {len(genuine - ways[1] - ways[2] - ways[3])}"]
    for title, families in (("five blocks on three bits, left open by the client", of_five), ("held out", held)):
        lines += anchors(program, title, families)
    wrong = ["T", "T 0", "T 0 0 0 0", "V 0 0 0 1 5 1 1 1 0 0", "Z 0 0 0 0 1 1 1 0 0"]
    if refused := [r for r in program.ask(wrong, program.path.parent / "wrong.tix") if r != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, "", with_little(program, held[:600]), f"refused: {len(wrong)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger ones

@dataclass(frozen=True)
class Item:
    name: str
    families: tuple[Family, ...]


def planes_again(bits: int, many: int) -> Family:
    """Each says that one of a few bits is 0, so some blocks are the same."""
    return new_family(bits, tuple(new_block(bits, tuple(range(bits)), (fixed(x % bits, 0),)) for x in range(many)))


def loads() -> Iterator[Item]:
    for item in earlier_loads():
        yield Item(item.name, (item.family,))
    yield Item("9 blocks of 4 kinds that all share something", (planes_again(4, 9),))
    yield Item("12 blocks of 6 kinds that all share something", (planes_again(6, 12),))


WAYS: Final = (("no fours", "N", NO_FOURS), ("no fours, and all anchors of one", "U", NO_FOURS), ("no fours, and all anchors of two", "V", NO_FOURS), ("all fours", "N", ALL_FOURS), ("a look with one, then two", "T", ALL_FOURS), ("a look with two", "Q", ALL_FOURS))


def counted(program: Program) -> list[str]:
    lines = ["one request each. found: how many tuples five blocks share at least. read: numbers of further members",
             "request | blocks | way | limits | found | fours paid | anchors tried | read"]
    for item in loads():
        for title, letter, asked in WAYS:
            line, ticks = program.work(request(letter, item.families[0], asked))
            got, entered = looked(line), program.functions(ticks, "CA37F.Anchor")
            limits = str(got.count.low) if got.count.known else f"{got.count.low}-{got.count.high}"
            lines.append(" | ".join(map(str, (item.name, len(item.families[0].blocks), title, limits, got.shares or "-", len(got.count.fours), entered["at'45'most'45'of"], entered["at'45'least'45'of"]))))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

REPEATED: Final = 5


def measured(program: Program, rounds: int, raw: Path) -> None:
    held = [of.family for of in held_out(random.Random(3600), HELD_OUT)]
    first = [looked(line) for line in in_parts(program, [request("N", f, NO_FOURS) for f in held])]
    open_ones = [f for f, got in zip(held, first, strict=True) if got.count.stand == "fours"]
    items = [*(Item(item.name, item.families * REPEATED) for item in loads()), Item(f"the first 200 of {len(open_ones)} open held-out families, once", tuple(open_ones[:200]))]
    jobs: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for item in items:
        for title, letter, asked in WAYS:
            texts = [request(letter, f, asked) for f in item.families]
            jobs.append((item.name, title, texts, program.ask(texts, program.path.parent / "none.tix")))
    taken: dict[tuple[str, str], list[Sample]] = {(name, title): [] for name, title, _, _ in jobs}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):                   # the first one is a warm-up
            for name, title, lines, want in random.Random(turn).sample(jobs, len(jobs)):
                sample = timed(program.path, lines, want)
                if turn:
                    taken[name, title].append(sample)
                    table.writerow([turn, name, title, f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"a whole process, reading and printing included, for the same request {REPEATED} times or for 200 families; one warm-up, then {rounds} rounds in mixed order; none was stopped")
    print("live: the most that a collection saw in one more run with -G1 -A64k")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, title, lines, want in jobs:
        runs = taken[name, title]
        print(f"{name} | {title} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {timed(program.path, lines, want, '-G1', '-A64k').live:.2f}")


def build(root: Path, *flags: str) -> Program:
    for part in ("src", "clients", "ca37f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *flags, "Main.agda"], cwd=root / "ca37f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return new_program(root / "out" / "Main", root / "ca37f" / ".hpc")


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
            print("ca37f: ok")
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name)), int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
