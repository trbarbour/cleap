#!/usr/bin/env python3
"""Step CA38F: all certificates of CA37F's anchors, compiled (doc/reports/REPORT-CA38F.md). Run by hand; the study's check covers agda/clients/CA38F and
agda/test/refused/CA38F.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38f/run.py check'                 the books and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38f/run.py record'                the same, but write agda/ca38f/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38f/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine

The requests are explained in agda/clients/CA38F/Program.agda. The families are CA36R's. The account counts rows: for each five and each two of its blocks
it takes the three triples with these two, less twice the pair. It makes no list of anchors and no stream. The newest block is 0.
"""
import csv
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterator, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca38f" / "recorded.txt"
HELD_OUT: Final = 3000
ALL: Final = 1_000_000
type Five = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38f: {message}")


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[object, ...]: ...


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


class Rows(Protocol):
    masks: tuple[int, ...]
    def shared(self, members: Five) -> int: ...
    @property
    def common(self) -> int: ...


class Program(Protocol):
    path: Path
    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


class Sample(Protocol):
    elapsed: float
    allocated: float
    live: float


class Load(Protocol):
    name: str
    families: tuple[Family, ...]


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
_count: Final = landed("ca36r")
_look: Final = landed("ca37f")
held_out: Final[Callable[[random.Random, int], Iterator[Of]]] = _count.held_out
request: Final[Callable[[str, Family, object], str]] = _count.request
as_asked: Final[Callable[..., object]] = _count.as_asked
read: Final[Callable[[str], Reply]] = _count.reply
asked_all: Final[Callable[[Program, Sequence[str]], list[str]]] = _count.asked_all
new_program: Final[Callable[[Path, Path], Program]] = _count.new_program
timed: Final[Callable[..., Sample]] = _count.timed
spread: Final[Callable[[list[float]], str]] = _count.spread
rows_of: Final[Callable[[Family], Rows]] = _look.rows_of
loads: Final[Callable[[], Iterator[Load]]] = _look.loads
NO_FOURS: Final[object] = _look.NO_FOURS


# ---------------------------------------------------------------------------------------------------------------------
# The account and the replies

@dataclass(frozen=True)
class Account:
    book: Mapping[Five, int]        # the greatest excess of each five, if it is positive
    largest: int                    # anchors with a positive excess
    groups: int                     # anchors with three others whose excess is positive


def account(rows: Rows) -> Account:
    book = dict[Five, int]()
    anchors = set[Five]()
    groups = 0
    for five in combinations(range(len(rows.masks)), 5):
        for two in combinations(five, 2):
            excess = sum(rows.shared((*two, c)) for c in five if c not in two) - 2 * rows.shared(two)
            if excess > 0:
                book[five] = max(excess, book.get(five, 0))
                anchors.add(two)
                groups += 1
    if wrong := [f for f, e in book.items() if e != rows.shared(f)]:
        fail(f"{rows}: the excess of {wrong} isn't what they share")
    return Account(book, len(anchors), groups)


@dataclass(frozen=True)
class Answer:
    count: Reply
    book: tuple[tuple[Five, int], ...]

    @property
    def most(self) -> int:
        return max((e for _, e in self.book), default=0)


def line_of(way: str, budget: int, family: Family, asked: object = NO_FOURS) -> str:
    letter, rest = request(way, family, asked).split(" ", 1)
    return f"{letter} {budget} {rest}"


def answer(line: str, rows: Rows | None) -> Answer:
    """What is said, and the checks that hold whatever is known: each five once, in order, and no more than it shares, if the rows are given"""
    words = line.split()
    # Each entry has six numbers, and the number of entries is before them.
    for many in range(len(words) // 6 + 1):
        at = len(words) - 6 * many - 1
        if at > 0 and words[at] == str(many):
            try:
                count = read(" ".join(words[:at]))
            except (StopIteration, RuntimeError, SystemExit):
                continue
            parts = [tuple(map(int, words[i:i + 6])) for i in range(at + 1, len(words), 6)]
            got = Answer(count, tuple((p[1:], p[0]) for p in parts))
            if any(len(set(f)) != 5 or tuple(sorted(f)) != f or not 0 < e or rows and e > rows.shared(f) for f, e in got.book) or len({f for f, _ in got.book}) != len(got.book):
                fail(f"{rows}: {line}")
            return got
    fail(f"this can't be read: {line}")


def work(program: Program, lines: Sequence[str]) -> tuple[int, int, int]:
    """Anchors read, numbers of further members read, and groups of five judged"""
    size = len(lines) // 8 + 1

    def part(k: int) -> dict[str, int]:
        counts = program.path.parent / f"reads{k}.tix"
        program.ask(list(lines[k * size:(k + 1) * size]), counts)
        return program.functions(counts.read_text(), "CA37F.Anchor")
    with ThreadPoolExecutor(4) as pool:
        parts = list(pool.map(part, [k for k in range(8) if lines[k * size:(k + 1) * size]]))
    return sum(p["at'45'most'45'of"] for p in parts), sum(p["at'45'least'45'of"] for p in parts), sum(p["judged'45'by"] for p in parts)


# ---------------------------------------------------------------------------------------------------------------------
# Compared

BUDGETS: Final = (1, 4, 16, 64, ALL)


def compared(program: Program) -> list[str]:
    held = [(of.family, rows_of(of.family)) for of in held_out(random.Random(3600), HELD_OUT)]
    before = [answer(line, rows) for line, (_, rows) in zip(asked_all(program, [line_of("N", 0, f) for f, _ in held]), held, strict=True)]
    families = [of for of, b in zip(held, before, strict=True) if b.count.stand == "fours"]
    accounts = [account(rows) for _, rows in families]

    def asked(way: str, budget: int = 0) -> list[Answer]:
        return [answer(line, rows) for line, (_, rows) in zip(asked_all(program, [line_of(way, budget, f) for f, _ in families]), families, strict=True)]

    first, widest = asked("F"), asked("M")
    lengths = [int(line.split()[-1]) for line in asked_all(program, [line_of("L", 0, f) for f, _ in families])]
    fives = sum(sum(rows.shared(f) > 0 for f in combinations(range(len(rows.masks)), 5)) for _, rows in families)
    lines = [f"{len(families)} held-out families that aren't settled by pairs and triples. {sum(rows.common > 0 for _, rows in families)} have a row in five blocks. {fives} fives share a row",
             f"the account finds {sum(len(a.book) for a in accounts)} of these fives in {sum(bool(a.book) for a in accounts)} families, each with exactly the number that it shares. {sum(a.groups for a in accounts)} times an anchor shows one",
             "the whole book is the account's, for each family. Anchors of two are used",
             "", "way | families with a five | fives | greatest numbers, added up | anchors read | further members read | fives judged"]

    def row(title: str, way: str, budget: int, got: Sequence[Answer]) -> str:
        return " | ".join(map(str, (title, sum(bool(g.book) for g in got), sum(len(g.book) for g in got), sum(g.most for g in got), *work(program, [line_of(way, budget, f) for f, _ in families]))))
    lines += [row("CA37F, the first", "F", 0, first), row("CA37F, the largest", "M", 0, widest)]
    last: Sequence[Answer] = [Answer(f.count, ()) for f in first]
    for budget in BUDGETS:
        got = asked("S", budget)
        for g, old, one, most, a, length in zip(got, last, first, widest, accounts, lengths, strict=True):
            if length != a.largest + a.groups:
                fail(f"the stream has {length} certificates, and {a} are expected")
            if not len(old.book) <= len(g.book) <= budget or any(dict(g.book).get(f, 0) < e for f, e in old.book):
                fail(f"{budget} certificates: {g}, and before {old}")
            if budget == 1 and g.book != one.book or budget >= a.largest and g.most != most.most or any(a.book.get(f, 0) < e for f, e in g.book):
                fail(f"{budget} certificates: {g}, CA37F {one} and {most}, the account {a}")
            if budget == ALL and dict(g.book) != a.book:
                fail(f"the whole book is {g}, and the account's {a}")
        lines.append(row("all certificates" if budget == ALL else f"{budget} certificate{'s' * (budget > 1)}", "S", budget, got))
        last = got
    lines.append(row("all, for anchors of one and two", "T", ALL, both := asked("T", ALL)))
    if any(dict(b.book) != dict(g.book) for b, g in zip(both, last, strict=True)):
        fail("anchors of one find something that anchors of two don't")
    lines.append(f"certificates in a stream: {sum(lengths)}, at most {max(lengths)}; entries in a book at most {max(len(g.book) for g in last)}")
    return [*lines, "", with_little(program, held[:600]), malformed(program)]


def with_little(program: Program, families: Sequence[tuple[Family, Rows]]) -> str:
    """Small budgets for pairs and triples. Then a book may have less, never something false. `answer` checks that."""
    draw = random.Random(3800)
    plans = [(f, rows, way, b, as_asked(tuple((draw.randrange(12), draw.randrange(4)) for _ in range(draw.randrange(1, 4))))) for f, rows in families for way in "ST" for b in (3, ALL)]
    got = [answer(line, rows) for (_, rows, *_), line in zip(plans, asked_all(program, [line_of(way, b, f, asked) for f, _, way, b, asked in plans]), strict=True)]
    smaller = sum(e < rows.shared(f) for g, (_, rows, *_) in zip(got, plans, strict=True) for f, e in g.book)
    return f"small budgets for pairs and triples: {len(plans)} books, {sum(bool(g.book) for g in got)} of them not empty, with {sum(len(g.book) for g in got)} entries. None claims too much, {smaller} claim less than is shared"


def malformed(program: Program) -> str:
    wrong = ["S", "S 1", "S 1 0", "Z 1 0 0 0 0 1 1 1 0 0", "S x"]
    if refused := [r for r in program.ask(wrong, program.path.parent / "wrong.tix") if r != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return f"refused: {len(wrong)} malformed requests"


WAYS: Final = (("no look", "N", 0), ("CA37F, the first", "F", 0), ("CA37F, the largest", "M", 0), ("16 certificates", "S", 16), ("all certificates", "S", ALL))


def counted(program: Program) -> list[str]:
    lines = ["one request each", "request | blocks | way | entries | greatest | anchors read | further members read | fives judged"]
    for item in loads():
        # The others have too many blocks or hidden names for the account.
        family, rows = item.families[0], rows_of(item.families[0]) if item.name.endswith("all share something") else None
        for title, way, budget in WAYS:
            asked = [line_of(way, budget, family)]
            got = answer(program.ask(asked, program.path.parent / "one.tix")[0], rows)
            if rows and (way, budget) == ("S", ALL) and dict(got.book) != account(rows).book:
                fail(f"{item.name}: {got}")
            lines.append(" | ".join(map(str, (item.name, len(family.blocks), title, len(got.book), got.most or "-", *work(program, asked)))))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

REPEATED: Final = 5


def measured(program: Program, rounds: int, raw: Path) -> None:
    held = [(of.family, rows_of(of.family)) for of in held_out(random.Random(3600), HELD_OUT)]
    first = [answer(line, rows) for line, (_, rows) in zip(asked_all(program, [line_of("N", 0, f) for f, _ in held]), held, strict=True)]
    open_ones = [f for (f, _), got in zip(held, first, strict=True) if got.count.stand == "fours"]
    items = [(f"the first 200 of {len(open_ones)} open held-out families, once", tuple(open_ones[:200])), *((item.name, (item.families[0],) * REPEATED) for item in loads())]
    jobs: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for name, families in items:
        for title, way, budget in WAYS:
            texts = [line_of(way, budget, f) for f in families]
            jobs.append((name, title, texts, program.ask(texts, program.path.parent / "none.tix")))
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
    for part in ("src", "clients", "ca38f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *flags, "Main.agda"], cwd=root / "ca38f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return new_program(root / "out" / "Main", root / "ca38f" / ".hpc")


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
            print("ca38f: ok")
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name)), int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
