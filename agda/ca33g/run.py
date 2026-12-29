#!/usr/bin/env python3
"""Step CA33G: the mass of a block if a tuple weighs a sum of products, compiled. The masses and limits are compared with an account that lists
the rows of each block, and for wide blocks with CA32G's account that ties names together, once for each term. What the program
does with 1, 2 and more terms is counted and timed (doc/reports/REPORT-CA33G.md).
Run by hand; the study's check covers agda/clients/CA33G and agda/test/refused/CA33G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33g/run.py check'   answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33g/run.py record'  the same, but write agda/ca33g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33g/run.py time'    times: a warm-up and 7 rounds; writes times.txt and raw.csv

The blocks, the forests and the accounts are those of agda/ca32g/run.py and what it loads. Needs `agda` of the study's pin on the
PATH, and works on a copy.
"""
import csv
import importlib.util
import math
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass
from functools import partial
from itertools import product
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca33g"
ROUNDS: Final = 7

type Pairs = tuple[tuple[int, int], ...]             # for false and for true, the last position first
type Parents = tuple[int, ...]


# What this account uses of the earlier ones, and its types. They load each other by their paths, so mypy can't see them there.

class Block(Protocol):
    names: int
    selected: tuple[int, ...]

    def numbers(self) -> list[int]: ...
    def tuples(self) -> frozenset[tuple[int, ...]]: ...


class Family(Protocol):
    positions: int
    blocks: tuple[Block, ...]
    forest: Parents


class OneTerm(Protocol):
    def by_groups(self) -> dict[str, str]: ...


class FromRows(Protocol):
    def answers(self) -> dict[str, str]: ...


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


_spec = importlib.util.spec_from_file_location("ca32g_run", HERE / "ca32g" / "run.py")
assert _spec and _spec.loader
single = importlib.util.module_from_spec(_spec)
sys.modules["ca32g_run"] = single
_spec.loader.exec_module(single)

one_term: Callable[[tuple[Block, ...], Parents, Pairs], OneTerm] = single.Request
from_rows: Callable[[int, tuple[Block, ...], Parents, tuple[int, ...]], FromRows] = single.weighed.Table
small: Callable[[random.Random], Iterable[Family]] = single.blocks_of.small


def fail(message: str) -> NoReturn:
    sys.exit(f"ca33g: {message}")


def spaced(numbers: Iterable[int]) -> str:
    return " ".join(map(str, numbers))


# ---------------------------------------------------------------------------------------------------------------------
# Two accounts

def weigh(term: Pairs, row: Sequence[int]) -> int:
    return math.prod(p[b] for p, b in zip(term, row, strict=True))


def only(x: int, bit: int, term: Pairs) -> Pairs:
    return tuple(p if k != x else ((0, p[1]) if bit else (p[0], 0)) for k, p in enumerate(term))


def where_equal(x: int, y: int, term: Pairs) -> tuple[Pairs, ...]:
    return tuple(only(x, bit, only(y, bit, term)) for bit in (0, 1))


@dataclass(frozen=True)
class Request:
    blocks: tuple[Block, ...]
    forest: Parents
    positions: int
    terms: tuple[Pairs, ...]

    def family(self) -> list[int]:
        return [self.positions, len(self.blocks), *(n for k, b in zip(self.forest, self.blocks, strict=True) for n in (k, *b.numbers()))]

    def text(self, engine: str) -> str:
        return f"{engine} {spaced([*self.family(), len(self.terms), *(n for t in self.terms for p in t for n in p)])}"

    def listed(self, weight: Callable[[Sequence[int]], int]) -> dict[str, str]:
        return from_rows(self.positions, self.blocks, self.forest, tuple(weight(row) for row in product((0, 1), repeat=self.positions))).answers()

    def by_rows(self) -> dict[str, str]:
        """Each tuple with the sum of its terms, and for `t` each term alone"""
        found = self.listed(lambda row: sum(weigh(t, row) for t in self.terms))
        alone = [list(map(int, self.listed(partial(weigh, t))["l"].split())) for t in self.terms]
        largest = self.listed(lambda row: max((weigh(t, row) for t in self.terms), default=0))
        return {"m": found["m"], "l": found["l"], "k": found["l"], "e": found["e"], "t": spaced([sum(low for low, _ in alone), sum(high for _, high in alone)]), "w": largest["l"]}

    def by_groups(self) -> dict[str, str]:
        """CA32G's account for each term: no tuple is listed."""
        each = [list(map(int, one_term(self.blocks, self.forest, t).by_groups()["m"].split())) for t in self.terms]
        sums = [sum(m[k] for m in each) for k in range(4)]
        limits = [max(0, sums[0] + sums[3] - sums[2]), max(0, sums[0] - sums[1])]
        return {"m": spaced([*sums, *limits]), "l": spaced(limits), "k": spaced(limits), "t": spaced([sum(m[4] for m in each), sum(m[5] for m in each)])}


# ---------------------------------------------------------------------------------------------------------------------

def some_term(rng: random.Random, positions: int) -> Pairs:
    """Often an indicator of some bits, so that a term is 0 for most tuples"""
    some = rng.choice(((1,), (0, 1, 2, 3), (0, 1), (0, 0, 1), tuple(range(1, 10))))
    return tuple((rng.choice(some), rng.choice(some)) for _ in range(positions))


def requests(rng: random.Random) -> Iterator[Request]:
    for f in rng.sample(list(small(random.Random(33))), 3000):
        yield Request(f.blocks, f.forest, f.positions, tuple(some_term(rng, f.positions) for _ in range(rng.choice((0, 1, 2, 2, 3, 4)))))


def build(root: Path, counting: bool) -> Program:
    for part in ("src", "clients", "ca33g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={'-fhpc' if counting else '-rtsopts'}", "Main.agda"], cwd=root / "ca33g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = single.blocks_of.Program(root / "out" / "Main", root / "ca33g" / ".hpc")
    return made


def compared(program: Program) -> list[str]:
    every = program.path.parent / "all.tix"
    rng = random.Random(34)
    asked = list(requests(rng))
    want = [r.by_rows() for r in asked]
    for r, w in zip(asked, want, strict=True):
        if any(got != w[engine] for engine, got in r.by_groups().items()):
            fail(f"{r}: the two accounts disagree")
    for engine in "mltkew":
        for r, w, got in zip(asked, want, program.ask([r.text(engine) for r in asked], every), strict=True):
            if got != w[engine]:
                fail(f"{r.text(engine)}: the program prints {got}; expected {w[engine]}")
    # Equal bits: the terms are made by the program. The account looks at the bits of each tuple.
    seen = Counter[str]()
    lines, wants = [], []
    for r in asked:
        if r.positions:
            x, y, term = rng.randrange(r.positions), rng.randrange(r.positions), some_term(rng, r.positions)
            found = r.listed(lambda row: weigh(term, row) if row[x] == row[y] else 0)
            lines.append(f"q {spaced([*r.family(), *(n for p in term for n in p), x, y])}")
            wants.append(f"{found['l']} {found['e']}")
            seen["one table where two different positions are equal"] += x != y
            seen["  and other limits than for the whole table"] += found["l"] != Request(r.blocks, r.forest, r.positions, (term,)).by_rows()["l"]
    for line, equal, got in zip(lines, wants, program.ask(lines, every), strict=True):
        if got != equal:
            fail(f"{line}: the program prints {got}; expected {equal}")
    for r, w in zip(asked, want, strict=True):
        low, high = map(int, w["l"].split())
        low_each, high_each = map(int, w["t"].split())
        if not low <= low_each <= int(w["e"]) <= high == high_each:
            fail(f"{r}: the limits aren't in order: {w}")
        seen["no term at all"] += not r.terms
        seen["a block has a name that isn't shown"] += any(len(set(b.selected)) < b.names for b in r.blocks)
        seen["two terms or more"] += len(r.terms) > 1
        seen["  a tuple of the union has weight in two terms, and the largest term gives other limits"] += len(r.terms) > 1 and w["w"] != w["l"]
        seen["  the lower limit is larger if the limits of the terms are added"] += low < low_each
    # What has to be refused: a term is missing or one too many, a table too short, a position that isn't there
    r = next(r for r in asked if len(r.terms) == 2 and r.positions)
    whole = r.text("l").split()
    malformed = ["l", "l 1 0", " ".join(whole[:-1]), " ".join([*whole, "1"]), " ".join([whole[0], *map(str, r.family()), "3", *whole[len(r.family()) + 2:]]), f"z {' '.join(whole[1:])}", f"{lines[0].rsplit(' ', 1)[0]} 99", lines[0].rsplit(" ", 1)[0]]
    if refused := [(a, got) for a, got in zip(malformed, program.ask(malformed, every), strict=True) if got != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(asked)} families of blocks with up to 4 terms: the masses of blocks, edges, pairs and triples and both limits, in one walk, for each term alone, and from lists, and the mass of the union",
            *(f"  {name}: {n}" for name, n in seen.items()), f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

AMOUNTS: Final = (1, 2, 4, 16)


def term(positions: int, i: int) -> Pairs:
    return tuple((1 + (k + i) % 3, (k * (i + 1)) % 4) for k in range(positions))


def terms_of(positions: int, amount: int) -> tuple[Pairs, ...]:
    """Two terms are one table where the last two bits are equal."""
    return where_equal(0, 1, term(positions, 0)) if amount == 2 else tuple(term(positions, i) for i in range(amount))


def loads() -> Iterator[tuple[str, str, str, str]]:
    """8 positions: CA30D's families. More positions can't be listed any more."""
    families = [("10 blocks with the same 256 tuples", single.blocks_of.same(10)), ("10 blocks, two images of 128 tuples in turn", single.blocks_of.in_turn(10, 2))]
    for name, f in families:
        for amount in AMOUNTS:
            r = Request(f.blocks, f.forest, 8, terms_of(8, amount))
            want = r.by_rows()
            for engine in "ltke":
                yield f"{name}, {amount} terms", engine, r.text(engine), want[engine]
    for positions in (32, 64):
        for amount in AMOUNTS:
            r = Request(tuple(single.tied(positions, i) for i in range(3)), single.blocks_of.below(1, 3), positions, terms_of(positions, amount))
            want = r.by_groups()
            for engine in "lt":
                yield f"3 blocks of {positions} positions, {amount} terms", engine, r.text(engine), want[engine]


EXPLAINED: Final = "Engines: l the limits of the added terms, all terms in one walk; t the limits of each term alone, added; k as l, but from lists of tuples; e the mass of the listed union. Two terms are one table where the last two bits are equal"
COUNTED: Final = (("CA27F.Union", "joint"), ("CA13H.Store", "tell"), ("CA18H.Lists", "total"), ("CA24K.Classes", "older"), ("CA32G.Product", "seen'45'pair"), ("CA32G.Product", "others"))


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: joint blocks made (CA27F.Union.joint), conditions told to the store (CA13H.Store.tell), steps along lists of tuples to add up weights (CA18H.Lists.total), and steps along the positions:",
             "to put an older name in (CA24K.Classes.older), for the weights of a class (CA32G.Product.seen-pair), and for the table of the others (its others).", EXPLAINED, "family; engine | joint | tell | total | older | seen-pair | others"]
    for name, engine, text, want in loads():
        answer, counts = program.work(text)
        if answer != want:
            fail(f"{name}, {engine}: {answer}; expected {want}")
        lines.append(f"{name}; {engine} | " + " | ".join(str(program.functions(counts, module)[f]) for module, f in COUNTED))
    return lines


HEADER: Final = ("family", "engine", "round", "milliseconds")


def timed(program: Program) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [*loads(), ("nothing", "-", "", "")]
    raw: list[tuple[str, str, int, float]] = []

    def once(text: str, want: str) -> float:
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=text, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if done.stdout.splitlines() != ([want] if text else []):
            fail(f"{text}: {done.stdout}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for name, engine, text, want in random.Random(number).sample(every, len(every)):
            taken = once(text, want)
            if number >= 0:
                raw.append((name, engine, number, taken))
    lines = [f"milliseconds for one request in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw. No run took longer than 600 s.", EXPLAINED, "family; engine | time | allocated | live"]
    for name, engine, text, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (name, engine)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input=text, capture_output=True, text=True, check=True)
        found = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{name}; {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {found['bytes allocated']} | {found['max_bytes_used']}")
    return "\n".join(lines) + "\n", raw


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" | "time" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name), command != "time")
        if command == "time":
            load = os.getloadavg()[0]
            text, raw = timed(program)
            text = f"processors {os.cpu_count()}, load before {load:.2f}\n{text}"
            (STUDY / "times.txt").write_text(text)
            with (STUDY / "raw.csv").open("w", newline="") as file:
                csv.writer(file).writerows([HEADER, *raw])
            print(text, end="")
            return
        report = "\n".join([*compared(program), *counted(program)]) + "\n"
    print(report, end="")
    recorded = STUDY / "recorded.txt"
    if command == "record":
        recorded.write_text(report)
    elif report != recorded.read_text():
        fail(f"this isn't what {recorded.name} says")


if __name__ == "__main__":
    main()
