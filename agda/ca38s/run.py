#!/usr/bin/env python3
"""Step CA38S: CA37R's client with all the evidence about one pivot, compiled (doc/reports/REPORT-CA38S.md). Run by hand; the study's check covers
agda/clients/CA38S and agda/test/refused/CA38S.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38s/run.py check'                 the replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38s/run.py record'                the same, but write agda/ca38s/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38s/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine

The requests are explained in agda/clients/CA38S/Program.agda. The families are CA36R's held-out ones, family 311 among them, and dense ones made here. CA37R's
account checks each reply with direct counting, solve by solve. The evidence is compared with a count of rows, which knows no stream and no book. The newest
block is 0.
"""
import csv
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator, Mapping, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca38s" / "recorded.txt"
HELD_OUT: Final = 3000
DENSE: Final = 400
ENOUGH: Final = 1_000_000
type Members = tuple[int, ...]
type Turn = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38s: {message}")


class Family(Protocol): ...


class Asked(Protocol): ...


class Account(Protocol):
    family: Family
    everyone: range
    shared: Callable[[Members], int]
    union: int


class Reply(Protocol):
    low: int
    high: int
    stand: str
    before: tuple[Members, ...]
    paid: tuple[Members, ...]
    fours: tuple[tuple[Members, int], ...]


@dataclass(frozen=True)
class Told(Protocol):
    low: int
    high: int
    direct: bool
    found: int
    paid: int
    empty: int
    regions: tuple[object, ...]
    count: Reply
    @property
    def known(self) -> bool: ...


class Program(Protocol):
    path: Path
    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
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
_join: Final = landed("ca37r")
new_account: Final[Callable[[Family, bool], Account]] = _join.new_account
held_out: Final[Callable[[random.Random, int], Iterator[Account]]] = _join.held_out
new_family: Final[Callable[[int, tuple[object, ...]], Family]] = _join.new_family
new_block: Final[Callable[[int, Members, tuple[object, ...]], object]] = _join.new_block
fixed: Final[Callable[[int, int], object]] = _join.fixed
related: Final[Callable[[bool, int, int], object]] = _join.related
as_asked: Final[Callable[..., Asked]] = _join.as_asked
asked_before: Final[Callable[[str, Family, int, Asked], str]] = _join.request
told: Final[Callable[[Account, str], Told]] = _join.told
right: Final[Callable[[Account, Asked, Told, str], None]] = _join.right
followed: Final[Callable[[Told, Sequence[int]], tuple[Told, list[Members]]]] = _join.followed
least_sum: Final[Callable[[Account, Told], int]] = _join.least_sum
asked_all: Final[Callable[[Program, Sequence[str]], list[str]]] = _join.asked_all
new_program: Final[Callable[[Path, Path], Program]] = _join.new_program
timed: Final[Callable[..., Sample]] = _join.timed
spread: Final[Callable[[list[float]], str]] = _join.spread
loads: Final[Callable[[], Iterator[tuple[str, Family]]]] = _join.loads
ALL: Final[Turn] = _join.ALL
NO_FOURS: Final[Turn] = _join.NO_FOURS


# ---------------------------------------------------------------------------------------------------------------------
# What is asked and what is printed

def request(way: str, evidence: int, direct: int, of: Account, turns: Sequence[Turn]) -> str:
    # CA37R's request begins with a letter.
    return f"{way} {evidence} {asked_before('R', of.family, direct, as_asked(tuple(turns)))[2:]}"


@dataclass(frozen=True)
class Answer:
    seen: int           # certificates that were looked at
    entries: int        # different fives in the book
    best: int           # the best pivot's total
    gathering: bool
    rest: Told


def answer(of: Account, line: str) -> Answer:
    words = line.split()
    seen, entries, best = map(int, words[:3])
    gathering = words[5] == "2"
    got = told(of, " ".join([*words[3:5], "0" if gathering else words[5], *words[6:]]))
    if bool(entries) != bool(best) or entries > seen or gathering and not entries:
        fail(f"this makes no sense: {line}")
    return Answer(seen, entries, best, gathering, got)


# ---------------------------------------------------------------------------------------------------------------------
# The evidence by rows

def evidence(of: Account) -> Mapping[Members, int]:
    """Each five with a positive bound from some two of its blocks"""
    found = dict[Members, int]()
    for five in combinations(of.everyone, 5):
        bound = max(sum(of.shared(tuple(sorted((a, b, c)))) for c in five if c not in (a, b)) - 2 * of.shared((a, b)) for a, b in combinations(five, 2))
        if bound > 0:
            found[five] = bound
    return found


def best_pivot(of: Account, found: Mapping[Members, int]) -> int:
    return max(sum(e for five, e in found.items() if i in five) for i in of.everyone)


def checked(of: Account, way: str, evidence_budget: int, got: Answer, start: Told, found: Mapping[Members, int]) -> None:
    """The book and the limits before direct counting"""
    def wrong(why: str) -> NoReturn:
        fail(f"{way}, {evidence_budget}: {why}; {got}; {request('S', evidence_budget, 0, of, (ALL,))}")
    if found and evidence_budget:
        if got.seen != evidence_budget or got.entries > len(found) or got.best > best_pivot(of, found):
            wrong("the book has too much")
        if evidence_budget == ENOUGH and (got.entries, got.best) != (len(found), best_pivot(of, found)):
            wrong(f"the whole book has {len(found)} fives, and the best pivot {best_pivot(of, found)}")
        if start.count.fours:
            wrong("a four is paid")
        if start.low < least_sum(of, replace(start, found=got.best)):
            wrong("the evidence isn't in the lower limit")
    elif got.entries:
        wrong("there is no evidence")


# ---------------------------------------------------------------------------------------------------------------------
# Compared

@dataclass(frozen=True)
class Way:
    name: str
    letter: str
    evidence: int
    turn: Turn


OURS: Final = tuple(Way(f"{'all' if b == ENOUGH else b or 'no'} certificate{'s' * (b != 1)}", "S", b, ALL) for b in (0, 1, 4, 16, 64, ENOUGH))
WAYS: Final = (Way("CA37R, the first five", "R", 0, ALL), *OURS, Way("no fours, no evidence, region by region", "C", 0, NO_FOURS), Way("direct counting alone", "D", 0, NO_FOURS))
BUDGETS: Final = (0, 40, ENOUGH)
COLUMNS: Final = ("number known without direct solves", "mean width then", "known with 40", "pairs and triples", "fours", "direct solves", "all solves")


def open_ones(program: Program, families: Sequence[Account]) -> list[Account]:
    """Those for which pairs and triples aren't enough"""
    replies = asked_all(program, [request("C", 0, 0, of, (NO_FOURS,)) for of in families])
    return [of for of, line in zip(families, replies, strict=True) if told(of, line).count.stand == "fours"]


def compared_ways(program: Program, title: str, families: list[Account]) -> list[str]:
    plans = [(way, d) for way in WAYS for d in BUDGETS]
    got = iter(asked_all(program, [request(way.letter, way.evidence, d, of, (way.turn,)) for of in families for way, d in plans]))
    tables = {way: Counter[str]() for way in WAYS}
    books = {way: Counter[str]() for way in OURS}
    against_fours = {way: Counter[str]() for way in OURS[1:]}
    with_five = 0
    for of in families:
        found = evidence(of)
        with_five += bool(found)
        said = dict[tuple[Way, int], Told]()
        for way, d in plans:
            line = next(got)
            if way.letter == "S":
                ours = answer(of, line)
                start = ours.rest if d == 0 else said[way, 0]
                checked(of, way.name, way.evidence, ours, start, found)
                if ours.gathering != (d == 0 and ours.entries > 0):
                    fail(f"{way.name}: it is gathering or not: {line}")
                if d == 0:
                    books[way].update({"entries": ours.entries, "best": ours.best, "stopped": ours.entries > 0})
                said[way, d] = ours.rest
            else:
                said[way, d] = told(of, line)
        for way in WAYS:
            for d in BUDGETS:
                right(of, as_asked((way.turn,)), said[way, d], way.name)
            end, table = said[way, ENOUGH], tables[way]
            # Direct counting, solve by solve: its regions begin with the limits that a budget of 0 leaves, which S doesn't show while it gathers.
            if said[way, 0].direct:
                want, solved = followed(said[way, 0], (ENOUGH,))
                if end != want or len(set(solved)) != len(solved):
                    fail(f"{way.name}: {request(way.letter, way.evidence, ENOUGH, of, (way.turn,))}: {end}, and the model says {want}")
            if not end.known or end.low != of.union:
                fail(f"{way.name}: {request(way.letter, way.evidence, ENOUGH, of, (way.turn,))}: the number is {of.union}: {end}")
            paid = len(end.count.before) + len(end.count.paid)
            table.update(dict(zip(COLUMNS, (said[way, 0].known, said[way, 0].high - said[way, 0].low, said[way, 40].known, paid, len(end.count.fours), end.paid, paid + len(end.count.fours) + end.paid), strict=True)))
        if said[OURS[1], ENOUGH] != replace(said[WAYS[0], ENOUGH], found=0):
            fail(f"one certificate isn't CA37R's first five: {said[OURS[1], ENOUGH]}, {said[WAYS[0], ENOUGH]}")
        for way in OURS[1:]:
            width, by_fours = (said[w, 0].high - said[w, 0].low for w in (way, OURS[0]))
            against_fours[way].update({"wider": width > by_fours, "narrower": width < by_fours})
        for less, more in zip(OURS[1:], OURS[2:], strict=False):
            if not said[less, 0].low <= said[more, 0].low or said[less, 0].high != said[more, 0].high:
                fail(f"more evidence, and a lower limit: {said[less, 0]}, {said[more, 0]}")
    lines = ["", f"{title}: {len(families)} families in which only fours are lacking. {with_five} have a five with a positive bound", " | ".join(("way", *COLUMNS))]
    lines += [" | ".join([way.name, *(f"{tables[way][c] / len(families):.2f}" if c.startswith("mean") else str(tables[way][c]) for c in COLUMNS)]) for way in WAYS]
    lines.append("limits before direct counting, against those with all fours: " + "; ".join(f"{way.name} {n['wider']} wider, {n['narrower']} narrower" for way, n in against_fours.items()))
    return [*lines, "different fives, and the best pivots' totals: " + "; ".join(f"{way.name} {books[way]['entries']}, {books[way]['best']}" for way in OURS[1:])]


def in_turns(program: Program, families: Sequence[Account]) -> list[str]:
    """The same evidence in several turns. Only the last turn counts directly, so the others only gather."""
    draw = random.Random(3811)
    seen = Counter[str]()
    plans = [(of, draw.randrange(1, 12), draw.randrange(2, 6)) for of in families if evidence(of)]
    got = iter(asked_all(program, [r for of, b, many in plans for r in (request("G", b, 0, of, (ALL,) * many), request("S", b * many, 0, of, (ALL,)), request("G", b, ENOUGH, of, (ALL,) * many), request("S", b * many, ENOUGH, of, (ALL,)))]))
    for of, b, many in plans:
        parts, one, parts_end, one_end = (answer(of, next(got)) for _ in range(4))
        if parts != one or parts_end != one_end:
            fail(f"{request('G', b, 0, of, (ALL,) * many)}: {parts}, and in one turn {one}")
        seen["gathered in several turns as in one"] += 1
    little = [(of, draw.randrange(4), draw.randrange(9), tuple((draw.randrange(12), draw.randrange(4)) for _ in range(draw.randrange(2, 9)))) for of in families]
    got = iter(asked_all(program, [request("S", e, d, of, turns[:k]) for of, e, d, turns in little for k in (len(turns) - 1, len(turns))]))
    for of, e, d, turns in little:
        before, after = answer(of, next(got)), answer(of, next(got))
        right(of, as_asked(turns), after.rest, "small budgets")
        if not before.rest.low <= after.rest.low <= after.rest.high <= before.rest.high or after.entries < before.entries or after.rest.paid > before.rest.paid + d or after.best > best_pivot(of, evidence(of) or {(0,): 0}):
            fail(f"{request('S', e, d, of, turns)}: first {before}, and then {after}")
        if before.rest.direct and (after.rest.count != before.rest.count or after.entries != before.entries):
            fail(f"{request('S', e, d, of, turns)}: the sum or the evidence goes on: {before}, {after}")
        seen["small budgets, the last turn goes on with the sum"] += not before.entries and not before.rest.direct and not after.rest.direct and before != after
        seen["small budgets, the last turn gathers more"] += before.gathering and after.seen > before.seen
        seen["small budgets, the last turn counts directly"] += after.rest.paid > before.rest.paid
    if len(seen) != 4 or not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    return ["", *(f"{name}: {n}" for name, n in seen.items())]


def dense(draw: random.Random, many: int) -> Iterator[Account]:
    """9 to 12 blocks on 5 or 6 bits. Each says only one or two things, most of them that a bit is 0, so many rows are in many blocks."""
    for _ in range(many):
        width = draw.choice((5, 6))

        def says() -> object:
            return fixed(draw.randrange(width), 0) if draw.random() < .7 else related(draw.random() < .8, *draw.sample(range(width), 2))
        blocks = tuple(new_block(width, tuple(range(width)), tuple(says() for _ in range(draw.choice((1, 2, 2))))) for _ in range(draw.randrange(9, 13)))
        yield new_account(new_family(width, blocks), False)


def work(program: Program, families: Sequence[Account]) -> list[str]:
    """What the whole program does inside, with enough budget for the number"""
    lines = ["", f"inner work for these {len(families)} dense and held-out families together: joins of two blocks, conditions that the solver takes in, numbers read by the scan, notes in the book", "way | joins | conditions | read | notes"]
    for way in WAYS:
        texts = [request(way.letter, way.evidence, ENOUGH, of, (way.turn,)) for of in families]
        size = len(texts) // 8 + 1

        def part(k: int, texts: list[str] = texts, size: int = size) -> tuple[int, ...]:
            counts = program.path.parent / f"work{k}.tix"
            program.ask(texts[k * size:(k + 1) * size], counts)
            ticks = counts.read_text()
            return tuple(program.functions(ticks, module)[name] for module, name in (("CA27F.Union", "joint"), ("CA13H.Store", "tell"), ("CA37F.Anchor", "at'45'least'45'of"), ("CA38E.Evidence", "note")))
        with ThreadPoolExecutor(4) as pool:
            parts = list(pool.map(part, [k for k in range(8) if texts[k * size:(k + 1) * size]]))
        lines.append(" | ".join([way.name, *(str(sum(p[i] for p in parts)) for i in range(4))]))
    return lines


def one_each(program: Program) -> list[str]:
    lines = ["", "one request each, with enough for direct counting", "request | blocks | the number | way | entries | best pivot | limits before direct counting | fours | direct solves"]
    for name, family in loads():
        of = new_account(family, False)
        for way in (WAYS[0], OURS[3], OURS[5]):
            start, end = program.ask([request(way.letter, way.evidence, d, of, (way.turn,)) for d in (0, ENOUGH)], program.path.parent / "one.tix")
            ours = answer(of, start) if way.letter == "S" else None
            before, after = (ours.rest, answer(of, end).rest) if ours else (told(of, start), told(of, end))
            right(of, as_asked((way.turn,)), after, name)
            if not after.known:
                fail(f"{name}, {way.name}: the number isn't known: {after}")
            lines.append(" | ".join(map(str, (name, len(of.everyone), of.union, way.name, ours.entries if ours else "-", ours.best if ours else before.found, f"{before.low} to {before.high}", len(after.count.fours), after.paid))))
    return lines


def populations(program: Program) -> tuple[list[Account], list[Account]]:
    return open_ones(program, list(held_out(random.Random(3600), HELD_OUT))), open_ones(program, list(dense(random.Random(3838), DENSE)))


def report(plain: Program, counting: Callable[[], Program]) -> str:
    held, thick = populations(plain)
    lines = ["after CA35S's client without probes, and with all pairs and triples that are needed. mean width: of the limits, highest less lowest"]
    lines += compared_ways(plain, f"held out, of {HELD_OUT}", held)
    lines += compared_ways(plain, f"dense, of {DENSE}", thick)
    lines += in_turns(plain, [*held[:400], *thick[:100]])
    lines += one_each(plain)
    wrong = ["S", "S 5", "S 5 5", "S 5 5 0 0 0 0", "Z 5 5 0 0 0 0 1 1 1 0 0", "S 5 5 0 0 0 0 1 1 1 0 0 7"]
    if refused := [r for r in plain.ask(wrong, plain.path.parent / "wrong.tix") if r != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    lines += ["", f"refused: {len(wrong)} malformed requests", *work(counting(), [*thick[:100], *held[:200]])]
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------------------------------------------------
# Times

REPEATED: Final = 5


def measured(program: Program, rounds: int, raw: Path) -> None:
    held, thick = populations(program)
    some = {"9 blocks that all share something", "family 311", "12 rings", "the ordinary limits meet: 24 blocks in 16 regions"}
    items: list[tuple[str, list[Account]]] = [(f"the first 200 of {len(held)} open held-out families, once", held[:200]), (f"the first 100 of {len(thick)} open dense families, once", thick[:100])]
    items += [(name, [new_account(family, False)] * REPEATED) for name, family in loads() if name in some]
    jobs: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for name, families in items:
        for way in (WAYS[0], OURS[0], OURS[3], OURS[5], *WAYS[-2:]):
            texts = [request(way.letter, way.evidence, ENOUGH, of, (way.turn,)) for of in families]
            lines = program.ask(texts, program.path.parent / "none.tix")
            for of, line in zip(families, lines, strict=True):
                got = answer(of, line).rest if way.letter == "S" else told(of, line)
                if not got.low == of.union == got.high:
                    fail(f"{name}, {way.name}: {got}, and the number is {of.union}")
            jobs.append((name, way.name, texts, lines))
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
    print(f"a whole process, reading and printing included, for the same request {REPEATED} times or for many families; one warm-up, then {rounds} rounds in mixed order; none was stopped")
    print("live: the most that a collection saw in one more run with -G1 -A64k")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, title, lines, want in jobs:
        runs = taken[name, title]
        print(f"{name} | {title} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {timed(program.path, lines, want, '-G1', '-A64k').live:.2f}")


def build(root: Path, name: str, *flags: str) -> Program:
    """More than one program may come from the same sources. Then they are checked once."""
    if not (root / "src").exists():
        for part in ("src", "clients", "ca38s"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *flags, "Main.agda"], cwd=root / "ca38s", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return new_program(root / name / "Main", root / "ca38s" / ".hpc")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            # The program that counts its calls is slow, so a plain one is compared.
            with tempfile.TemporaryDirectory() as name, ThreadPoolExecutor(1) as pool:
                root = Path(name)
                plain = build(root, "plain")
                counting = pool.submit(build, root, "counting", "--ghc-flag=-fhpc")
                text = report(plain, counting.result)
            if command == "record":
                RECORDED.write_text(text)
            elif text != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says: {text}")
            print("ca38s: ok")
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name), "plain"), int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
