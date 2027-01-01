#!/usr/bin/env python3
"""Step CA37R: the last part of a count with fewer futile fours and a direct count, compiled (doc/reports/REPORT-CA37R.md). Run by hand; the study's check
covers agda/clients/CA37R and agda/test/refused/CA37R.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37r/run.py check'                 the replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37r/run.py record'                the same, but write agda/ca37r/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37r/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine

The requests are explained in agda/clients/CA37R/Program.agda. The families are CA36R's, and the account knows the rows that each block shows. Direct counting
is followed by CA37G's model, one for each region, which says for each solve of which blocks it is. Only the limits at the beginning of a region are taken
from the reply, and the account checks them. The newest block is 0.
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
RECORDED: Final = HERE / "ca37r" / "recorded.txt"
HELD_OUT: Final = 3000
type Members = tuple[int, ...]
type Turn = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37r: {message}")


class Block(Protocol):
    def numbers(self) -> list[int]: ...


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[Block, ...]: ...


class Account(Protocol):
    family: Family
    everyone: range
    shared: Callable[[Members], int]
    union: int
    def candidate(self, members: Members) -> bool: ...


class Asked(Protocol): ...


class Reply(Protocol):
    low: int
    high: int
    stand: str                  # settled, five, threes, fours or client
    before: tuple[Members, ...]
    paid: tuple[Members, ...]
    fours: tuple[tuple[Members, int], ...]


class Model(Protocol):
    low: int
    high: int
    paid: list[Members]
    empty: int
    def turn(self, budget: int) -> None: ...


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
_walk, _count = landed("ca37g"), landed("ca36r")
new_model: Final[Callable[["Region"], Model]] = _walk.Model
new_account: Final[Callable[[Family, bool], Account]] = _count.Account
looked_at: Final[Callable[[Account, Asked, Reply, str, None], None]] = _count.looked_at
held_out: Final[Callable[[random.Random, int], Iterator[Account]]] = _count.held_out
families_of_five: Final[Callable[[Sequence[int]], Iterator[tuple[tuple[int, ...], int]]]] = _count.families_of_five
family_of: Final[Callable[[int, tuple[Block, ...]], Family]] = _count.family_of
new_family: Final[Callable[[int, tuple[Block, ...]], Family]] = _count.new_family
new_block: Final[Callable[[int, Members, tuple[object, ...]], Block]] = _count.new_block
fixed: Final[Callable[[int, int], object]] = _count.fixed
related: Final[Callable[[bool, int, int], object]] = _count.related
planes: Final[Callable[[int], Family]] = _count.planes
images: Final[Callable[[], dict[int, Block]]] = _count.images
as_asked: Final[Callable[..., Asked]] = _count.as_asked
asked_as: Final[Callable[[str, Family, Asked], str]] = _count.request
read: Final[Callable[[str], Reply]] = _count.reply
asked_all: Final[Callable[[Program, Sequence[str]], list[str]]] = _count.asked_all
new_program: Final[Callable[[Path, Path], Program]] = _count.new_program
timed: Final[Callable[..., Sample]] = _count.timed
spread: Final[Callable[[list[float]], str]] = _count.spread
earlier_loads: Final[Callable[[], Iterator[Load]]] = _count.loads
PLENTY: Final[int] = _count.PLENTY
ALL: Final[Turn] = (PLENTY, PLENTY)
NO_FOURS: Final[Turn] = (PLENTY, 0)


# ---------------------------------------------------------------------------------------------------------------------
# What is asked, and what is printed

def request(way: str, family: Family, direct: int, asked: Asked) -> str:
    return f"{way} {direct} {asked_as(way, family, asked)[2:]}"


@dataclass(frozen=True)
class Region:
    """Also what CA37G's model asks of an account"""
    of: Account
    everyone: Members
    open: bool
    low: int
    high: int
    paid: int
    empty: int

    def shared(self, members: Members) -> int:
        return self.of.shared(tuple(sorted(members)))


@dataclass(frozen=True)
class Told:
    low: int
    high: int
    direct: bool                # was the rest counted directly?
    found: int                  # how many tuples five share at least, or 0
    paid: int
    empty: int
    regions: tuple[Region, ...]
    count: Reply                # the sum

    @property
    def known(self) -> bool:
        return self.low == self.high


def told(of: Account, line: str) -> Told:
    words = iter([int(n) for n in line.split()])

    def some(many: int) -> tuple[int, ...]:
        return tuple(next(words) for _ in range(many))
    low, high, direct, found, many, opened, paid, empty = some(8)
    regions = []
    for _ in range(many):
        everyone = some(next(words))
        state, *numbers = some(5)
        regions.append(Region(of, everyone, bool(state), *numbers))
    if sum(r.open for r in regions) != opened or sum(r.paid for r in regions) != paid or sum(r.empty for r in regions) != empty:
        fail(f"the regions don't add up: {line}")
    return Told(low, high, bool(direct), found, paid, empty, tuple(regions), read(" ".join(map(str, words))))


# ---------------------------------------------------------------------------------------------------------------------
# The account

def least_sum(of: Account, got: Told) -> int:
    """What the sum gives if no four is known: for a candidate it takes the smallest of its four triples. And then what five share"""
    ones, twos, threes = (sum(of.shared(m) for m in combinations(of.everyone, k)) for k in (1, 2, 3))
    fours = sum(min(of.shared(t) for t in combinations(m, 3)) for m in combinations(of.everyone, 4))
    return ones - twos + threes - fours + got.found


def right(of: Account, asked: Asked, got: Told, what: str) -> None:
    """Whatever the budgets were"""
    def wrong(why: str) -> NoReturn:
        fail(f"{what}: {why}; {got}; the number is {of.union}; {asked_as('F', of.family, asked)}")
    if not got.low <= of.union <= got.high:
        wrong("the limits are wrong")
    if got.count.stand != "client":
        looked_at(of, asked, got.count, what, None)
        if not got.count.low <= got.low <= got.high <= got.count.high:
            wrong("the limits are wider than those of the sum")
    if got.found:
        # Some five different blocks share as many.
        if max(of.shared(m) for m in combinations(of.everyone, 5)) < got.found:
            wrong("no five share so many")
    if got.direct:
        if sorted(m for r in got.regions for m in r.everyone) != list(of.everyone):
            wrong("the regions aren't all blocks")
        if any(of.shared((min(a, b), max(a, b))) for r, s in combinations(got.regions, 2) for a in r.everyone for b in s.everyone):
            wrong("two regions share something")
        for r in got.regions:
            if not r.low <= union_of(of, r.everyone) <= r.high or not r.open and r.low != r.high:
                wrong(f"the limits of {r.everyone} are wrong")
    elif got.regions:
        wrong("there are regions without a direct count")


def union_of(of: Account, members: Members) -> int:
    """By the choices that share something, one member after the other"""
    def rest(chosen: Members, left: Members) -> int:
        total = 0
        for k, m in enumerate(left):
            with_it = tuple(sorted((*chosen, m)))
            if number := of.shared(with_it):
                total += number - rest(with_it, left[k + 1:])
        return total
    return rest((), members)


def followed(start: Told, budgets: Sequence[int]) -> tuple[Told, list[Members]]:
    """What the same request gives with these direct budgets, one a turn, if `start` is its reply with none. And the blocks of each solve"""
    models = [new_model(r) if r.open else None for r in start.regions]
    for r, m in zip(start.regions, models, strict=True):
        if m:
            m.low, m.high = r.low, r.high
    low, high = start.low, start.high
    for budget in budgets:
        if low < high:
            for m in models:
                if m:
                    before = len(m.paid)
                    m.turn(budget)
                    budget -= len(m.paid) - before
            low = max(low, sum(m.low if m else r.low for r, m in zip(start.regions, models, strict=True)))
            high = min(high, sum(m.high if m else r.high for r, m in zip(start.regions, models, strict=True)))
    regions = tuple(Region(r.of, r.everyone, True, m.low, m.high, len(m.paid), m.empty) if m else r for r, m in zip(start.regions, models, strict=True))
    solved = [s for m in models if m for s in m.paid]
    return Told(low, high, start.direct, start.found, sum(r.paid for r in regions), sum(r.empty for r in regions), regions, start.count), solved


# ---------------------------------------------------------------------------------------------------------------------
# Compared

@dataclass(frozen=True)
class Way:
    name: str
    letter: str
    turn: Turn


SUM: Final = "the sum with fours (CA36R)"
WAYS: Final = (Way("all fours, then all blocks together", "W", ALL), Way("all fours, then region by region", "C", ALL), Way("no fours, all blocks together", "W", NO_FOURS),
               Way("no fours, region by region", "C", NO_FOURS), Way("no sum, region by region", "B", NO_FOURS), Way("no sum, all blocks together", "D", NO_FOURS), Way("this client without the excess", "P", ALL), Way("this client", "R", ALL))
SMALL: Final = (5, 10, 20, 40)
ENOUGH: Final = 10 ** 6
COLUMNS: Final = ("number known", "mean width", "fours", "direct solves", "that find nothing", "fours and direct")


def row(counts: Counter[str]) -> str:
    return " | ".join(f"{counts[c] / counts['families']:.2f}" if c == "mean width" else str(counts[c]) for c in COLUMNS)


def add(counts: Counter[str], many: int, low: int, high: int, fours: int, direct: int, empty: int) -> None:
    for name, amount in zip(("families", *COLUMNS), (1, low == high, high - low, fours, direct, empty, fours + direct), strict=True):
        counts[name] += many * amount


def open_ones(program: Program, families: list[tuple[Account, int]]) -> list[tuple[Account, int]]:
    """Those that aren't settled when all pairs and triples that are needed are known"""
    asked = as_asked((NO_FOURS,))
    replies = [told(of, line) for (of, _), line in zip(families, asked_all(program, [request("C", of.family, 0, asked) for of, _ in families]), strict=True)]
    if any(got.count.stand not in ("settled", "fours") for got in replies):
        fail("pairs or triples are lacking")
    return [item for item, got in zip(families, replies, strict=True) if got.count.stand == "fours"]


def compared_ways(program: Program, title: str, families: list[tuple[Account, int]]) -> list[str]:
    asked = {way: as_asked((way.turn,)) for way in WAYS}
    plans = [(way, d) for way in WAYS for d in (0, *SMALL, ENOUGH)]
    got = iter(asked_all(program, [request(way.letter, of.family, d, asked[way]) for of, _ in families for way, d in plans]))
    tables = {plan: Counter[str]() for plan in plans}
    sums, regions, again = Counter[str](), Counter[str](), Counter[str]()
    for of, many in families:
        said = {plan: told(of, next(got)) for plan in plans}
        for way in WAYS:
            start = said[way, 0]
            right(of, asked[way], start, way.name)
            if start.paid or start.direct != (way.letter in "WCBD" or bool(start.found) or start.count.stand == "five"):
                fail(f"{way.name}: {request(way.letter, of.family, 0, asked[way])}: {start}")
            if start.found and (way.letter not in "RP" or start.count.fours or way.letter == "R" and start.low < least_sum(of, start)):
                fail(f"{way.name}: {request(way.letter, of.family, 0, asked[way])}: {start}, and the sum gives {least_sum(of, start)}")
            for d in (*SMALL, ENOUGH):
                want, solved = followed(start, (d,))
                if said[way, d] != want:
                    fail(f"{request(way.letter, of.family, d, asked[way])}: {said[way, d]}, and the model says {want}")
                if want.low > of.union or want.high < of.union or d == ENOUGH and start.direct and not want.known or want.paid > sum(2 ** len(r.everyone) - len(r.everyone) - 1 for r in start.regions if r.open):
                    fail(f"{request(way.letter, of.family, d, asked[way])}: {want}, and the number is {of.union}")
                if len(set(solved)) != len(solved):
                    fail(f"{request(way.letter, of.family, d, asked[way])}: a choice is counted twice")
                if way.letter == "R" and d == ENOUGH:
                    told_before = {tuple(sorted(m)) for m in (*start.count.before, *start.count.paid)}
                    for m in solved:
                        size = {2: "pairs", 3: "triples"}.get(len(m), "larger choices")
                        again[size] += many
                        again[f"{size} that were paid before"] += many * (m in told_before)
                        again["find nothing"] += many * (not of.shared(m))
                        again["find nothing, as the sum's pairs and triples tell"] += many * any(not of.shared(t) for k in (2, 3) for t in combinations(m, k))
            for d in (0, *SMALL, ENOUGH):
                r = said[way, d]
                add(tables[way, d], many, r.low, r.high, len(r.count.fours), r.paid, r.empty)
        c = said[WAYS[1], 0].count
        add(sums, many, c.low, c.high, len(c.fours), 0, 0)
        ours = said[WAYS[-1], 0]
        regions["the sum gives the number" if not ours.direct else "five are found" if ours.found else "five are only named"] += many
        if ours.direct:
            shape = Counter(r.open for r in ours.regions)
            regions[f"{shape[True]} open and {shape[False]} closed"] += many
    lines = ["", f"{title}: {len(families)} families, which stand for {sum(m for _, m in families)}", " | ".join(["way", "direct budget", *COLUMNS]), f"{SUM} | - | {row(sums)}"]
    lines += [f"{way.name} | enough | {row(tables[way, ENOUGH])}" for way in WAYS]
    lines += [f"{way.name} | {d} | {row(tables[way, d])}" for d in (0, *SMALL) for way in WAYS if way.letter not in "WD"]
    return [*lines, "this client: " + ", ".join(f"{name} {n}" for name, n in sorted(regions.items(), key=lambda x: (x[0][0].isdigit(), x))),
            "its direct solves: " + ", ".join(f"{k} {again[k]}" for k in sorted(again))]


def in_turns(program: Program, families: list[tuple[Account, int]]) -> list[str]:
    """Several turns with the same direct budget each, against the model. And small budgets of all three kinds, where a turn more must go on from there"""
    draw = random.Random(3710)
    seen = Counter[str]()
    plans = [(of, draw.choice((1, 2, 3, 7, 15)), draw.randrange(2, 6)) for of, _ in families]
    got = iter(asked_all(program, [request("R", of.family, d, as_asked((ALL,) * many)) for of, budget, many in plans for d in (0, budget)]))
    for of, budget, many in plans:
        start, end = told(of, next(got)), told(of, next(got))
        want, solved = followed(start, (budget,) * many) if start.direct else (start, [])
        if end != want or len(set(solved)) != len(solved):
            fail(f"{request('R', of.family, budget, as_asked((ALL,) * many))}: {end}, and the model says {want}")
        right(of, as_asked((ALL,) * many), end, "several turns")
        seen["several turns, and the number isn't known yet"] += not end.known
        seen["several turns, and the number is known"] += end.known
    little = [(of, draw.randrange(8), tuple((draw.randrange(12), draw.randrange(4)) for _ in range(draw.randrange(1, 9)))) for of, _ in families]
    got = iter(asked_all(program, [request("R", of.family, d, as_asked(turns[:k])) for of, d, turns in little for k in (len(turns) - 1, len(turns))]))
    for of, d, turns in little:
        before, after = told(of, next(got)), told(of, next(got))
        right(of, as_asked(turns), after, "small budgets")
        if not before.low <= after.low <= after.high <= before.high or not before.paid <= after.paid <= before.paid + d or after.paid > d * len(turns):
            fail(f"{request('R', of.family, d, as_asked(turns))}: first {before}, and then {after}")
        if before.direct and (after.count != before.count or after.found != before.found or not after.direct):
            fail(f"{request('R', of.family, d, as_asked(turns))}: the sum goes on: {before}, {after}")
        seen["small budgets, and the last turn goes on with the sum"] += not before.direct and not after.direct and before != after
        seen["small budgets, and the last turn changes to direct counting"] += after.direct and not before.direct
        seen["small budgets, and the last turn goes on with direct counting"] += before.direct and after.paid > before.paid
    if not all(seen.values()) or len(seen) != 5:
        fail(f"the cases are too weak: {seen}")
    return ["", *(f"{name}: {n}" for name, n in seen.items())]


def compared(program: Program) -> list[str]:
    shown = images()
    of_three = list(shown)
    standing = [(new_account(family_of(3, tuple(shown[of_three[i]] for i in chosen)), True), many) for chosen, many in families_of_five(of_three)]
    held = [(of, 1) for of in held_out(random.Random(3600), HELD_OUT)]
    lines = ["after CA35S's client without probes, and when all pairs and triples that are needed are known. Each reply with direct counting is what CA37G's model says for each region: the limits, the solves and the empty ones",
             "mean width: of the limits, highest less lowest"]
    for title, families in (("five blocks on three bits", standing), ("held out", held)):
        lines += compared_ways(program, f"{title}, of {len(families)} those that are open", open_ones(program, families))
    lines += in_turns(program, open_ones(program, held)[:600])
    wrong = ["R", "R 5", "R 5 0 0 0 0", "R 5 0 0 0 1 5 1 1 1 0 0", "Z 5 0 0 0 0 1 1 1 0 0", "R 5 0 0 0 0 1 1 1 0 0 7"]
    if refused := [r for r in program.ask(wrong, program.path.parent / "wrong.tix") if r != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, f"refused: {len(wrong)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# One request each

def chain(last: int) -> Family:
    """x is 0, x = y, y = z, z = w, and w is `last`. All five share 0000 if it is 0, and nothing if it is 1."""
    says = ((fixed(0, 0),), (related(False, 0, 1),), (related(False, 1, 2),), (related(False, 2, 3),), (fixed(3, last),))
    return new_family(4, tuple(new_block(4, tuple(range(4)), some) for some in says))


def loads() -> Iterator[tuple[str, Family]]:
    yield "the chain, five share one tuple", chain(0)
    yield "the chain, five share nothing", chain(1)
    yield "family 311", [of.family for of in held_out(random.Random(3600), 311)][-1]
    for item in earlier_loads():
        if item.name != "4 rings":
            yield item.name, item.family
    yield "11 blocks that all share something", planes(11)


ONE_BY_ONE: Final = (Way("this client", "R", ALL), Way("this client without the excess", "P", ALL), Way("all fours, then region by region", "C", ALL), Way("no fours, region by region", "C", NO_FOURS), Way("no fours, all blocks together", "W", NO_FOURS),
                     Way("no sum, region by region", "B", NO_FOURS), Way("no sum, all blocks together", "D", NO_FOURS))


def requests() -> Iterator[tuple[str, Account, Way, Asked]]:
    for name, family in loads():
        of = new_account(family, False)
        for way in ONE_BY_ONE:
            yield name, of, way, as_asked((way.turn,))


def counted(program: Program) -> list[str]:
    lines = ["what one request does. found: how many tuples five share at least. joins: of two blocks. conditions: how many the solver takes in",
             "request | blocks | the number | way | found | pairs and triples | fours | regions (open) | direct solves | that find nothing | joins | conditions"]
    for name, of, way, asked in requests():
        line, ticks = program.work(request(way.letter, of.family, ENOUGH, asked))
        got = told(of, line)
        right(of, asked, got, name)
        if not got.known:
            fail(f"{name}, {way.name}: the number isn't known: {got}")
        lines.append(" | ".join(map(str, [name, len(of.everyone), of.union, way.name, got.found or "-", len(got.count.before) + len(got.count.paid), len(got.count.fours), f"{len(got.regions)} ({sum(r.open for r in got.regions)})" if got.direct else "-",
                                          got.paid, got.empty, program.functions(ticks, "CA27F.Union")["joint"], program.functions(ticks, "CA13H.Store")["tell"]])))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

REPEATED: Final = 5


def measured(program: Program, rounds: int, raw: Path) -> None:
    some = [of for of, _ in open_ones(program, [(of, 1) for of in held_out(random.Random(3600), 600)])][:200]
    jobs: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]

    def job(name: str, way: str, ofs: Sequence[Account], texts: list[str]) -> None:
        lines = program.ask(texts, program.path.parent / "none.tix")
        for of, line in zip(ofs, lines, strict=True):
            if not (got := told(of, line)).low <= of.union <= got.high:
                fail(f"{name}, {way}: {got}, and the number is {of.union}")
        jobs.append((name, way, texts, lines))
    for name, of, way, asked in requests():
        job(name, way.name, [of] * REPEATED, [request(way.letter, of.family, ENOUGH, asked)] * REPEATED)
    for title, letter, budgets, direct in (("this client, no direct budget", "R", ALL, 0), *((w.name, w.letter, w.turn, ENOUGH) for w in ONE_BY_ONE)):
        job(f"the first {len(some)} open held-out families, once", title, some, [request(letter, of.family, direct, as_asked((budgets,))) for of in some])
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
    print(f"a whole process, reading and printing included, for the same request {REPEATED} times or for {len(some)} families; one warm-up, then {rounds} rounds in mixed order; none was stopped")
    print("live: the most that a collection saw in one more run with -G1 -A64k")
    print("request | way | elapsed ms: median (range) | allocated MB | live MB")
    for name, title, lines, want in jobs:
        runs = taken[name, title]
        print(f"{name} | {title} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {timed(program.path, lines, want, '-G1', '-A64k').live:.2f}")


def build(root: Path, name: str, *flags: str) -> Program:
    """More than one program may come from the same sources. Then they are checked once."""
    if not (root / "src").exists():
        for part in ("src", "clients", "ca37r"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *flags, "Main.agda"], cwd=root / "ca37r", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return new_program(root / name / "Main", root / "ca37r" / ".hpc")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            # The program that counts its calls is slow, so a plain one is compared.
            with tempfile.TemporaryDirectory() as name, ThreadPoolExecutor(1) as pool:
                root = Path(name)
                plain = build(root, "plain")
                counting = pool.submit(build, root, "counting", "--ghc-flag=-fhpc")
                report = "\n".join([*compared(plain), "", *counted(counting.result())]) + "\n"
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says: {report}")
            print("ca37r: ok")
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name), "plain"), int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
