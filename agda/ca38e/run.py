#!/usr/bin/env python3
"""Step CA38E: how much of what singles - pairs + triples - fours misses is found by evidence about one pivot (doc/reports/REPORT-CA38E.md). Run by hand;
the study's check covers agda/clients/CA38E and agda/test/refused/CA38E.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38e/run.py check'     against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38e/run.py record'    the same, but write agda/ca38e/recorded.txt

All numbers are counted from the rows that the blocks of CA36R's held-out families show. A row is a number from 0, a block a set of rows, and a five a set
of blocks. So nothing here knows of Agda's books. Then some of the evidence is written into an Agda file, in random order, with repeated and worse
entries and with the five blocks turned, and Agda must compute the same totals from it.
"""
import random
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from math import comb
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca38e" / "recorded.txt"
HELD_OUT: Final = 3000
IN_AGDA: Final = 40
type Five = frozenset[int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38e: {message}")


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


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
held_out: Final[Callable[[random.Random, int], Iterator[Of]]] = landed("ca36r").held_out


# ---------------------------------------------------------------------------------------------------------------------
# The rows

@dataclass(frozen=True)
class Seen:
    full: bool                      # each row is in some block
    missed: int                     # the union less the sum with fours
    guesses: Mapping[Five, int]     # from pairs and triples only, where it is more than 0
    exact: Mapping[Five, int]       # how many rows are in all five, where it is more than 0


def best(evidence: Mapping[Five, int], blocks: int) -> int:
    return max((sum(e for five, e in evidence.items() if pivot in five) for pivot in range(blocks)), default=0)


def seen(family: Family) -> Seen:
    rows = list(product((0, 1), repeat=family.positions))
    shows = [frozenset(i for i, row in enumerate(rows) if row in some) for some in (b.tuples() for b in family.blocks)]
    everyone = range(len(shows))

    def count(*members: int) -> int:
        return len(frozenset.intersection(*(shows[m] for m in members)))
    union = len(frozenset[int]().union(*shows))
    missed = union - sum((-1) ** (k + 1) * count(*of) for k in range(1, 5) for of in combinations(everyone, k))
    if missed != sum(comb(t - 1, 4) for i in range(len(rows)) if (t := sum(i in s for s in shows))):
        fail(f"{shows}: the sum misses {missed}")
    fives = [frozenset(f) for f in combinations(everyone, 5)]

    def guess(five: Five) -> int:
        return max(sum(count(a, b, c) for c in five - {a, b}) - 2 * count(a, b) for a, b in combinations(sorted(five), 2))
    guesses = {f: e for f in fives if (e := guess(f)) > 0}
    exact = {f: e for f in fives if (e := count(*f))}
    of = Seen(union == len(rows), missed, guesses, exact)
    if any(e > exact.get(f, 0) for f, e in guesses.items()):
        fail(f"{shows}: a guess is too large")
    if not max(guesses.values(), default=0) <= best(guesses, len(shows)) <= best(exact, len(shows)) <= missed:
        fail(f"{shows}: one entry, one pivot and what is missed are in the wrong order")
    return of


# ---------------------------------------------------------------------------------------------------------------------
# The same books in Agda

def stream(draw: random.Random, evidence: Mapping[Five, int]) -> list[tuple[tuple[int, ...], int]]:
    """Each five with its number, some of them again with that or a smaller one, all in random order. A five in a random order too"""
    entries = [(f, e) for f, e in evidence.items()] + [(f, draw.randint(0, e)) for f, e in evidence.items() if draw.random() < .5]
    draw.shuffle(entries)
    return [(tuple(draw.sample(sorted(f), 5)), e) for f, e in entries]


def in_agda(cases: Sequence[tuple[int, Sequence[tuple[tuple[int, ...], int]], tuple[int, int, int]]]) -> str:
    def book(entries: Sequence[tuple[tuple[int, ...], int]]) -> str:
        return " ∷ ".join([*(f"(key (five {' '.join(f'v{m}' for m in f)}) , {e})" for f, e in entries), "[]"])
    return "\n".join([
        "{-# OPTIONS --safe --cubical-compatible #-}", "module Same where", "open import Kics.Base", "open import CA13H.Language using (Var)",
        "open import CA36E.Quads using (five)", "open import CA38E.Evidence", "private variable n : Nat",
        "v0 : Var (suc n)", "v0 = inl tt", *(line for k in range(1, 9) for line in (f"v{k} : Var ({'suc (' * k}suc n{')' * k})", f"v{k} = inr v{k - 1}")),
        "says : Book n → Nat × (Nat × Nat)", "says b = single b , best b , total b",
        *(line for i, (blocks, entries, (a, b, c)) in enumerate(cases) for line in (f"case{i} : says {{{blocks}}} (take-in ({book(entries)}) []) ≡ ({a} , {b} , {c})", f"case{i} = refl"))]) + "\n"


def accepted(text: str) -> str | None:
    """Agda's message, or nothing if it accepts the file"""
    with tempfile.TemporaryDirectory() as name:
        (Path(name) / "Same.agda").write_text(text)
        done = subprocess.run(["agda", "-i", str(HERE / "src"), "-i", str(HERE / "clients"), "-i", name, "-l", "cubical", str(Path(name) / "Same.agda")], cwd=HERE, capture_output=True, text=True)
    return None if done.returncode == 0 else done.stdout + done.stderr


def report() -> str:
    families = [of.family for of in held_out(random.Random(3600), HELD_OUT)]
    accounts = [(len(f.blocks), seen(f)) for f in families]

    def many(holds: Callable[[int, Seen], bool]) -> int:
        return sum(holds(n, of) for n, of in accounts)

    def single(evidence: Mapping[Five, int]) -> int:
        return max(evidence.values(), default=0)
    lines = [f"{len(accounts)} held-out families, with each pair and each triple counted. A five has the best bound from any two of its blocks"]
    lines += [f"{title}: {number}" for title, number in (
        ("every row is in some block", many(lambda n, of: of.full)),
        ("the sum with fours misses something", many(lambda n, of: of.missed > 0)),
        ("some five has a positive bound", many(lambda n, of: bool(of.guesses))),
        ("the best pivot is more than the best entry", many(lambda n, of: best(of.guesses, n) > single(of.guesses))),
        ("the best entry is all that is missed, and that isn't 0", many(lambda n, of: 0 < single(of.guesses) == of.missed)),
        ("the best pivot is all that is missed, and that isn't 0", many(lambda n, of: 0 < best(of.guesses, n) == of.missed)),
        ("all entries added are more than what is missed", many(lambda n, of: sum(of.guesses.values()) > of.missed)))]
    ways: tuple[tuple[str, Callable[[Seen], Mapping[Five, int]]], ...] = (("bounds from pairs", lambda of: of.guesses), ("exact numbers", lambda of: of.exact))
    lines += ["", "all families together: missed | best entries | best pivots | all entries added"]
    lines += [f"{title} | {sum(of.missed for _, of in accounts)} | {sum(single(way(of)) for _, of in accounts)} | {sum(best(way(of), n) for n, of in accounts)} | {sum(sum(way(of).values()) for _, of in accounts)}"
              for title, way in ways]
    lines += [f"with exact numbers the best pivot is all that is missed in {many(lambda n, of: 0 < best(of.exact, n) == of.missed)} of {many(lambda n, of: of.missed > 0)}"]
    draw = random.Random(38)
    chosen = [(n, stream(draw, of.guesses), (single(of.guesses), best(of.guesses, n), sum(of.guesses.values()))) for n, of in accounts if of.guesses][:IN_AGDA]
    if message := accepted(in_agda(chosen)):
        fail(message)
    n, entries, (a, b, c) = chosen[0]
    if accepted(in_agda([(n, entries, (a, b + 1, c))])) is None:
        fail("Agda accepts a wrong total")
    lines += ["", f"Agda computes the same best entry, best pivot and sum from {len(chosen)} of these books, given as {sum(len(e) for _, e, _ in chosen)} entries in random order, and refuses one that is changed"]
    return "\n".join(lines) + "\n"


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            got = report()
            if command == "record":
                RECORDED.write_text(got)
            elif got != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says: {got}")
            print("ca38e: ok")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
