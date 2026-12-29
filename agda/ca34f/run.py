#!/usr/bin/env python3
"""Step CA34F: what the inequality for a positive number of shared tuples takes out of CA33E's interval, compiled and compared with an account
that works on sets of tuples (doc/reports/REPORT-CA34F.md). Run by hand; the study's check covers agda/clients/CA34F and
agda/test/refused/CA34F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca34f/run.py check'     against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34f/run.py record'    the same, but write agda/ca34f/recorded.txt

A tuple of bits is a number here, and the sum of three is Python's `^`. Nothing is timed: the tests save no question, so there is no
faster way to compare. Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import importlib.util
import random
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca34f" / "recorded.txt"
MALFORMED: Final = ("", "k", "k 1 2 3", "k" + 13 * " 1", "k" + 15 * " 1", "k a" + 13 * " 1", "a" + 14 * " 1")

type Tuples = frozenset[int]
type Quad = tuple[Tuples, Tuples, Tuples, Tuples]


class Block(Protocol):
    def tuples(self) -> frozenset[tuple[int, ...]]: ...


class Family(Protocol):
    @property
    def blocks(self) -> tuple[Block, ...]: ...


# CA33E's families of blocks. The module is loaded by its path, so mypy can't see it there.
_spec = importlib.util.spec_from_file_location("ca33e_run", HERE / "ca33e" / "run.py")
assert _spec and _spec.loader
_earlier = importlib.util.module_from_spec(_spec)
sys.modules["ca33e_run"] = _earlier
_spec.loader.exec_module(_earlier)
small: Callable[[random.Random], Iterator[Family]] = _earlier.small


def fail(message: str) -> NoReturn:
    sys.exit(f"ca34f: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account

@dataclass(frozen=True)
class Numbers:
    """How many tuples each one, each two and each three of four sets show together, in the order of the members"""
    ones: tuple[int, ...]
    twos: tuple[int, ...]
    threes: tuple[int, ...]

    def text(self) -> str:
        return " ".join(map(str, ("k", *self.ones, *self.twos, *self.threes)))

    def interval(self) -> tuple[int, int]:
        """No region of the four sets is negative."""
        pairs = dict(zip(PAIRS, self.twos, strict=True))
        triples = dict(zip(TRIPLES, self.threes, strict=True))
        low = max(0, *(sum(t for i, t in triples.items() if p <= i) - n for p, n in pairs.items()))
        high = min(*self.threes, *(n - sum(p for i, p in pairs.items() if m in i) + sum(t for i, t in triples.items() if m in i) for m, n in enumerate(self.ones)))
        return low, high

    def passes(self, q: int) -> bool:
        if q == 0:
            return True
        triples = dict(zip(TRIPLES, self.threes, strict=True))
        for pair, n in zip(PAIRS, self.twos, strict=True):
            u, v = (t for i, t in triples.items() if pair <= i)
            if u * v > n * q:
                return False
        return True


PAIRS: Final = tuple(frozenset(c) for c in combinations(range(4), 2))
TRIPLES: Final = tuple(frozenset(c) for c in combinations(range(4), 3))


def numbers_of(sets: Quad) -> tuple[Numbers, int]:
    def shared(size: int) -> tuple[int, ...]:
        return tuple(len(frozenset.intersection(*c)) for c in combinations(sets, size))
    return Numbers(shared(1), shared(2), shared(3)), shared(4)[0]


def flat(first: int, directions: Iterable[int]) -> Tuples:
    """With `first` and the directions, all sums: closed under the sum of three"""
    found = {first}
    for d in directions:
        found |= {x ^ d for x in found}
    return frozenset(found)


def closed(some: Tuples) -> bool:
    return all(a ^ b ^ c in some for a, b, c in product(some, repeat=3))


def flats(bits: int) -> list[Tuples]:
    """All closed sets of tuples that aren't empty"""
    found = {flat(first, ds) for size in range(bits + 1) for ds in combinations(range(1, 1 << bits), size) for first in range(1 << bits)}
    return sorted(found, key=sorted)


def of_blocks() -> Iterator[Quad]:
    """The 8,000 families of CA33E"""
    for family in small(random.Random(43)):
        a, b, c, e = (frozenset(sum(bit << i for i, bit in enumerate(row)) for row in block.tuples()) for block in family.blocks)
        yield a, b, c, e


def drawn(rng: random.Random, amount: int) -> Iterator[Quad]:
    """Closed sets of four to six bits, each through the same tuple or a tuple of another one"""
    for _ in range(amount):
        bits = rng.randrange(4, 7)
        a, b, c, e = (flat(rng.randrange(1 << bits) if rng.random() < .2 else 0, (rng.randrange(1 << bits) for _ in range(rng.randrange(bits - 2, bits + 1)))) for _ in range(4))
        yield a, b, c, e


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path) -> Path:
    for part in ("src", "clients", "ca34f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "Main.agda"], cwd=root / "ca34f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return root / "out" / "Main"


def ask(program: Path, requests: list[str]) -> list[str]:
    done = subprocess.run([str(program)], input="\n".join(requests), capture_output=True, text=True, timeout=600)
    answers = done.stdout.splitlines()
    if done.returncode != 0 or len(answers) != len(requests):
        fail(f"{len(requests)} requests, {len(answers)} lines: {done.stderr}")
    return answers


def compared(program: Path, name: str, families: Iterable[Quad], are_closed: bool) -> list[str]:
    seen = dict[Numbers, set[int]]()
    total = 0
    for sets in families:
        total += 1
        numbers, four = numbers_of(sets)
        seen.setdefault(numbers, set()).add(four)
    amounts = Counter[str]()
    for (numbers, fours), line in zip(seen.items(), ask(program, [n.text() for n in seen]), strict=True):
        low, high = numbers.interval()
        kept = [q for q in range(low, high + 1) if numbers.passes(q)]
        if [int(n) for n in line.split()] != [low, high, *kept] or not all(low <= q <= high for q in fours):
            fail(f"{name}: {numbers}, {fours}: {line}")
        wrong = [q for q in fours if q not in kept]
        if are_closed and (wrong or not all(numbers.passes(t) for t in numbers.threes)):
            fail(f"{name}: {numbers} are refused {wrong}")
        amounts["the right number is refused"] += bool(wrong)
        if low < high:
            amounts["more than one number in the interval"] += 1
            amounts["of these: some number is taken out"] += len(kept) < high - low + 1
            amounts["of these: an end is moved"] += not kept or (kept[0], kept[-1]) != (low, high)
            amounts["of these: the upper end is the least triple, and the lower one is 0"] += (low, high) == (0, min(numbers.threes))
        if are_closed and fours - {0}:
            pairs = zip(PAIRS, numbers.twos, strict=True)
            triples = dict(zip(TRIPLES, numbers.threes, strict=True))
            products = [(n, [t for i, t in triples.items() if p <= i]) for p, n in pairs]
            amounts["some inequality is an equation for the right number"] += any(u * v == n * q for q in fours - {0} for n, (u, v) in products)
    names = ("the right number is refused", "some inequality is an equation for the right number", "more than one number in the interval", "of these: some number is taken out",
             "of these: an end is moved", "of these: the upper end is the least triple, and the lower one is 0")
    return [f"{name}: {total} families, {len(seen)} different sets of fourteen numbers", *(f"{name}: {what}: {amounts[what]}" for what in names if are_closed or "equation" not in what)]


def any_sets() -> Iterator[Quad]:
    """One tuple or none for each of the 15 sets of members. Few of them are closed."""
    kinds = [frozenset(c) for size in (1, 2, 3, 4) for c in combinations(range(4), size)]
    for chosen in product((False, True), repeat=15):
        a, b, c, e = (frozenset(i for i, (kind, there) in enumerate(zip(kinds, chosen, strict=True)) if there and m in kind) for m in range(4))
        yield a, b, c, e


def report(program: Path) -> str:
    three = flats(3)
    if len(three) != 51 or {f for f in map(frozenset[int], (c for size in range(1, 9) for c in combinations(range(8), size))) if closed(f)} != set(three):
        fail("the closed sets of three bits")
    if refused := [line for line in ask(program, list(MALFORMED)) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return "\n".join([*compared(program, "blocks of CA33E", of_blocks(), True),
                      *compared(program, "all closed sets of three bits", combinations_with_replacement(three, 4), True),
                      *compared(program, "closed sets of four to six bits", drawn(random.Random(47), 60000), True),
                      *compared(program, "any sets", any_sets(), False), f"refused: {len(MALFORMED)} malformed requests"]) + "\n"


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                text = report(build(Path(name)))
            print(text, end="")
            if command == "record":
                RECORDED.write_text(text)
            elif text != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
