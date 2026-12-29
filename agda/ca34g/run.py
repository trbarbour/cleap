#!/usr/bin/env python3
"""Step CA34G: limits for a sum of terms by one shared forest and by a forest for each term, compiled. The program prints which forests it
chose. An account that lists the tuples of each block checks that each is a forest of the greatest weight, and works out
both limits along it. Then the work is counted and timed (doc/reports/REPORT-CA34G.md).
Run by hand; the study's check covers agda/clients/CA34G and agda/test/refused/CA34G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca34g/run.py check'   answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34g/run.py record'  the same, but write agda/ca34g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34g/run.py time'    times: a warm-up and 7 rounds; writes times.txt and raw.csv

The blocks and the requests are those of agda/ca33g/run.py and what it loads. Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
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
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca34g"
ROUNDS: Final = 7

type Pairs = tuple[tuple[int, int], ...]             # for false and for true, the last position first
type Tuples = frozenset[tuple[int, ...]]


class Block(Protocol):
    def tuples(self) -> Tuples: ...


class Request(Protocol):
    @property
    def blocks(self) -> tuple[Block, ...]: ...
    @property
    def positions(self) -> int: ...
    @property
    def terms(self) -> tuple[Pairs, ...]: ...
    def text(self, engine: str) -> str: ...


class Program(Protocol):
    path: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]: ...
    def work(self, request: str) -> tuple[str, str]: ...
    def functions(self, counts: str, module: str) -> dict[str, int]: ...


_spec = importlib.util.spec_from_file_location("ca33g_run", HERE / "ca33g" / "run.py")
assert _spec and _spec.loader
sums = importlib.util.module_from_spec(_spec)
sys.modules["ca33g_run"] = sums
_spec.loader.exec_module(sums)

request: Callable[[tuple[Block, ...], tuple[int, ...], int, tuple[Pairs, ...]], Request] = sums.Request
small_requests: Callable[[random.Random], Iterator[Request]] = sums.requests
weigh: Callable[[Pairs, Sequence[int]], int] = sums.weigh
blocks_of = sums.single.blocks_of


def fail(message: str) -> NoReturn:
    sys.exit(f"ca34g: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account: masses from sets of tuples, and the limits along a plan that the program printed

@dataclass(frozen=True)
class Plan:
    """Members in order, the first placed one first, and for each its parent's place in that order, or None"""
    members: tuple[int, ...]
    parents: tuple[int | None, ...]


def plans(numbers: Sequence[int], size: int, amount: int) -> list[Plan]:
    if len(numbers) != 2 * size * amount:
        fail(f"{amount} plans for {size} blocks, but the program prints {numbers}")
    found = []
    for k in range(amount):
        part = numbers[2 * size * k:2 * size * (k + 1)]
        pairs = list(zip(part[0::2], part[1::2], strict=True))[::-1]
        plan = Plan(tuple(size - 1 - name for name, _ in pairs), tuple(place - back if back else None for place, (_, back) in enumerate(pairs)))
        if sorted(plan.members) != list(range(size)) or any(p is not None and not 0 <= p < place for place, p in enumerate(plan.parents)):
            fail(f"{part} isn't a plan")
        found.append(plan)
    return found


@dataclass(frozen=True)
class Account:
    tuples: tuple[Tuples, ...]
    terms: tuple[Pairs, ...]

    def mass(self, terms: Sequence[Pairs], members: Sequence[int]) -> int:
        common = frozenset.intersection(*(self.tuples[i] for i in members))
        return sum(weigh(t, row) for t in terms for row in common)

    def union(self) -> int:
        return sum(weigh(t, row) for t in self.terms for row in frozenset[tuple[int, ...]]().union(*self.tuples))

    def edges(self, terms: Sequence[Pairs], plan: Plan) -> int:
        return sum(self.mass(terms, (plan.members[p], m)) for m, p in zip(plan.members, plan.parents, strict=True) if p is not None)

    def heaviest(self, terms: Sequence[Pairs]) -> int:
        """Kruskal's way, not Prim's"""
        root = list(range(len(self.tuples)))
        weight = 0
        for mass, a, b in sorted(((self.mass(terms, (a, b)), a, b) for a, b in combinations(range(len(root)), 2)), reverse=True):
            if root[a] != root[b]:
                weight += mass
                root = [root[a] if r == root[b] else r for r in root]
        return weight

    def limits(self, term: Pairs, plan: Plan) -> tuple[int, int]:
        size = len(self.tuples)
        singles = sum(self.mass((term,), (i,)) for i in range(size))
        pairs = sum(self.mass((term,), two) for two in combinations(range(size), 2))
        triples = sum(self.mass((term,), (plan.members[p], plan.members[q], plan.members[later]))
                      for later in range(size) for q in range(later) if (p := plan.parents[q]) is not None)
        return max(0, singles + triples - pairs), singles - self.edges((term,), plan)

    def answers(self, shared: Plan, own: Sequence[Plan]) -> dict[str, str]:
        one = [self.limits(t, shared) for t in self.terms]
        each = [self.limits(t, p) for t, p in zip(self.terms, own, strict=True)]
        s, o = (sum(a for a, _ in one), sum(b for _, b in one)), (sum(a for a, _ in each), sum(b for _, b in each))
        b = sum(max(p[0], q[0]) for p, q in zip(one, each, strict=True)), sum(min(p[1], q[1]) for p, q in zip(one, each, strict=True))
        return {"s": f"{s[0]} {s[1]}", "o": f"{o[0]} {o[1]}", "b": f"{b[0]} {b[1]}", "c": f"{s[0]} {o[1]}", "u": f"{s[1]}", "v": f"{o[1]}", "h": "1", "e": f"{self.union()}"}


def account(r: Request, printed: str) -> tuple[Account, dict[str, str], Plan, list[Plan]]:
    made = Account(tuple(b.tuples() for b in r.blocks), r.terms)
    shared, *own = plans(list(map(int, printed.split())), len(r.blocks), 1 + len(r.terms))
    for terms, plan in [(r.terms, shared), *(((t,), p) for t, p in zip(r.terms, own, strict=True))]:
        if made.edges(terms, plan) != made.heaviest(terms):
            fail(f"{r.text('p')}: a forest isn't the heaviest one")
    return made, made.answers(shared, own), shared, own


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool) -> Program:
    for part in ("src", "clients", "ca34g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={'-fhpc' if counting else '-rtsopts'}", "Main.agda"], cwd=root / "ca34g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    made: Program = blocks_of.Program(root / "out" / "Main", root / "ca34g" / ".hpc")
    return made


def apart(positions: int, size: int) -> Request:
    """Four terms, one for each choice of the first two bits. Each block has one condition on these two bits, six conditions in turn, so
    a block lies in two terms, and two blocks have nothing or one term in common."""
    first, second = positions - 1, positions - 2
    conditions = [blocks_of.Fixed(first, 0), blocks_of.Fixed(second, 0), blocks_of.Related(True, first, second), blocks_of.Fixed(first, 1), blocks_of.Fixed(second, 1), blocks_of.Related(False, first, second)]
    blocks = tuple(blocks_of.Block(positions, tuple(range(positions)), (conditions[i % 6],)) for i in range(size))
    terms = tuple(tuple((int(a == 0), int(a == 1)) if k == first else (int(b == 0), int(b == 1)) if k == second else (1, 1) for k in range(positions)) for a in (0, 1) for b in (0, 1))
    return request(blocks, (0,) * size, positions, terms)


def crowded(rng: random.Random) -> Iterator[Request]:
    """Every name is shown and the blocks have few conditions, so that many blocks share a tuple. The terms look at one or two bits."""
    for _ in range(4000):
        positions, size = rng.randrange(2, 5), rng.randrange(3, 8)

        def condition() -> object:
            a, b = rng.sample(range(positions), 2)
            return blocks_of.Fixed(a, rng.randrange(2)) if rng.random() < .6 else blocks_of.Related(rng.random() < .5, a, b)

        def term() -> Pairs:
            chosen = rng.sample(range(positions), rng.randrange(1, 3))
            return tuple(rng.choice(((0, 1), (1, 0), (1, 3))) if k in chosen else (1, 1) for k in range(positions))

        blocks = tuple(blocks_of.Block(positions, tuple(range(positions)), tuple(condition() for _ in range(rng.randrange(3)))) for _ in range(size))
        yield request(blocks, (0,) * size, positions, tuple(term() for _ in range(rng.randrange(1, 5))))


def compared(program: Program) -> list[str]:
    every = program.path.parent / "all.tix"
    asked = [*small_requests(random.Random(34)), *crowded(random.Random(35)), *(apart(p, n) for p in (2, 3) for n in range(8))]
    seen = Counter[str]()
    printed = program.ask([r.text("p") for r in asked], every)
    found = [account(r, text) for r, text in zip(asked, printed, strict=True)]
    for engine in "sobcuvhe":
        for r, (_, want, _, _), got in zip(asked, found, program.ask([r.text(engine) for r in asked], every), strict=True):
            if got != want[engine]:
                fail(f"{r.text(engine)}: the program prints {got}; expected {want[engine]}")
    for r, (made, want, shared, own) in zip(asked, found, strict=True):
        (sl, sh), (ol, oh), (bl, bh) = (map(int, want[e].split()) for e in "sob")
        mass = int(want["e"])
        if not (max(sl, ol) <= bl <= mass <= bh <= oh <= sh and bh == oh):
            fail(f"{r}: the limits aren't in order: {want}")
        seen["two terms or more"] += len(r.terms) > 1
        seen["  a tuple of the union has weight in two terms"] += any(sum(weigh(t, row) > 0 for t in r.terms) > 1 for row in frozenset[tuple[int, ...]]().union(*made.tuples))
        seen["  a term that is 0 on every block beside one that isn't"] += len({made.mass((t,), (i,)) > 0 for t in r.terms for i in range(len(r.blocks))}) > 1 and any(all(made.mass((t,), (i,)) == 0 for i in range(len(r.blocks))) for t in r.terms)
        seen["the shared limits aren't equal"] += sl < sh
        seen["  a term's own forest is heavier for it than the shared one, so the upper limit is lower"] += oh < sh
        seen["  the lower limit is higher by the separate forests"] += ol > sl
        seen["  the lower limit is lower by the separate forests"] += ol < sl
        seen["  the better one in each term is higher than both"] += bl > max(ol, sl)
        seen["  either limit is better"] += bl > sl or bh < sh
        seen["  the separate forests close the interval"] += sl < sh and bl == bh
    whole = next(r for r in asked if len(r.terms) == 2 and r.positions).text("b")
    malformed = ["b", whole.rsplit(" ", 1)[0], f"{whole} 1", f"z{whole[1:]}"]
    if refused := [(a, got) for a, got in zip(malformed, program.ask(malformed, every), strict=True) if got != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    rare = ("  the lower limit is lower by the separate forests", "  the better one in each term is higher than both")
    if not all(n for name, n in seen.items() if name not in rare):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(asked)} families of blocks with up to 4 terms: the chosen forests, each of the greatest weight, the limits of all ways along them, and the mass of the union",
            *(f"  {name}: {n}" for name, n in seen.items()), f"refused: {len(malformed)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

WAYS: Final = "uvscobe"


def loads() -> Iterator[tuple[str, str, str, str | None]]:
    """Up to 8 positions the answers are the account's. The terms of `apart` don't look at the other positions, so each further one doubles every number."""
    same = blocks_of.same(10)
    for amount in (1, 4, 16):
        r = request(same.blocks, same.forest, 8, sums.terms_of(8, amount))
        for engine in WAYS:
            yield f"10 blocks with the same 256 tuples, {amount} terms", engine, r.text(engine), None
    for size, most in ((10, 14), (20, 10)):
        for positions in (4, 6, 8, 10, 12, 14, 32):
            for engine in WAYS:
                if engine != "e" or positions <= most:
                    yield f"{size} blocks in different terms, {positions} positions", engine, apart(positions, size).text(engine), None


def expected(program: Program) -> dict[str, str]:
    """What each load has to answer"""
    every = program.path.parent / "loads.tix"
    want: dict[str, str] = {}
    same = blocks_of.same(10)
    for amount in (1, 4, 16):
        r = request(same.blocks, same.forest, 8, sums.terms_of(8, amount))
        found = account(r, program.ask([r.text("p")], every)[0])[1]
        want.update({r.text(e): found[e] for e in WAYS})
    for size in (10, 20):
        r = apart(4, size)
        found = account(r, program.ask([r.text("p")], every)[0])[1]
        for positions in (4, 6, 8, 10, 12, 14, 32):
            want.update({apart(positions, size).text(e): " ".join(str(int(n) << positions - 4) for n in found[e].split()) for e in WAYS})
    return want


EXPLAINED: Final = ("Ways: u only the upper limit of the shared forest; v only the upper one of the separate forests; s both limits of the shared one; c the lower one of the shared, the upper one of the separate forests; "
                    "o both limits of the separate ones; b the better one in each term; e the mass of the listed union. `In different terms`: four terms, each block in two of them")
COUNTED: Final = (("CA34G.Forests", "masses"), ("CA13H.Store", "tell"), ("CA34G.Forests", "pair'45'at"), ("CA34G.Forests", "triple'45'at"), ("CA34G.Forests", "first"), ("CA34G.Forests", "rest"), ("CA30E.Grow", "insert"), ("CA18H.Lists", "total"))


def counted(program: Program, want: dict[str, str]) -> list[str]:
    lines = ["what one request enters: blocks and joint blocks solved (CA34G.Forests.masses), conditions told to the store (CA13H.Store.tell), readings of the table for two and for three members with their steps (pair-at, triple-at),",
             "steps along the numbers of the terms (first, rest), steps to put an edge in its place (CA30E.Grow.insert), and steps along lists of tuples (CA18H.Lists.total)", EXPLAINED,
             "family; way | answer | masses | tell | pair-at | triple-at | first | rest | insert | total"]
    for name, engine, text, _ in loads():
        answer, counts = program.work(text)
        if answer != want[text]:
            fail(f"{name}, {engine}: {answer}; expected {want[text]}")
        lines.append(f"{name}; {engine} | {answer} | " + " | ".join(str(program.functions(counts, module)[f]) for module, f in COUNTED))
    return lines


HEADER: Final = ("family", "way", "round", "milliseconds")


def timed(program: Program, want: dict[str, str]) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [*((name, engine, text, want[text]) for name, engine, text, _ in loads()), ("nothing", "-", "", "")]
    raw: list[tuple[str, str, int, float]] = []

    def once(text: str, answer: str) -> float:
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=text, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if done.stdout.splitlines() != ([answer] if text else []):
            fail(f"{text}: {done.stdout}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for name, engine, text, answer in random.Random(number).sample(every, len(every)):
            taken = once(text, answer)
            if number >= 0:
                raw.append((name, engine, number, taken))
    lines = [f"milliseconds for one request in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated; and the most live data, from a further run with a complete collection after each 64 kB (+RTS -A64k -G1).", EXPLAINED, "family; way | time | allocated | live"]
    for name, engine, text, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (name, engine)]

        def measured(*options: str) -> dict[str, str]:
            done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", *options, "-RTS"], input=text, capture_output=True, text=True, check=True)
            return dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))

        lines.append(f"{name}; {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {measured()['bytes allocated']} | {measured('-A64k', '-G1')['max_bytes_used']}")
    return "\n".join(lines) + "\n", raw


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" | "time" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name), command != "time")
        want = expected(program)
        if command == "time":
            load = os.getloadavg()[0]
            text, raw = timed(program, want)
            text = f"processors {os.cpu_count()}, load before {load:.2f}\n{text}"
            (STUDY / "times.txt").write_text(text)
            with (STUDY / "raw.csv").open("w", newline="") as file:
                csv.writer(file).writerows([HEADER, *raw])
            print(text, end="")
            return
        report = "\n".join([*compared(program), *counted(program, want)]) + "\n"
    print(report, end="")
    recorded = STUDY / "recorded.txt"
    if command == "record":
        recorded.write_text(report)
    elif report != recorded.read_text():
        fail(f"this isn't what {recorded.name} says")


if __name__ == "__main__":
    main()
