#!/usr/bin/env python3
"""Step CA15E: random programs against an account in Python, and faults that the proofs must notice
(doc/reports/REPORT-CA15E.md). Run by hand; the study's check covers agda/clients/CA15E and agda/test/refused/CA15E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca15e/replay.py compare'    the programs, by `refl`
    nix-shell agda/toolchain.nix --run 'python3 agda/ca15e/replay.py fault'      the faults
    nix-shell agda/toolchain.nix --run 'python3 agda/ca15e/replay.py count'      the table of visits in the report

The account's solver is a truth table: the set of rows that are left. It has no store. With enough fuel the answers are
also compared with the rows themselves, without any search. Needs `agda` of the study's pin on the PATH.
"""
import random
import re
import shutil
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "ca11e"))
sys.dont_write_bytecode = True
from prices import OPTIONS, agda, agda_list, equation  # noqa: E402

SEED: Final = 15
SAMPLES: Final = 150


def fail(message: str) -> NoReturn:
    raise SystemExit(f"ca15e: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# Programs. An unknown is its place, the newest is 0.

Row = tuple[bool, ...]
Key = tuple[bool, ...]
State = tuple[tuple[Key, bool], ...]                     # the decisions, the last one first


@dataclass(frozen=True)
class Is:
    x: int
    b: bool


@dataclass(frozen=True)
class Pair:
    x: int
    y: int
    equal: bool


Atom = Is | Pair


@dataclass(frozen=True)
class Ret:
    value: int


@dataclass(frozen=True)
class Fail:
    pass


@dataclass(frozen=True)
class Draw:
    x: int
    off: "Program"
    on: "Program"


@dataclass(frozen=True)
class Guess:
    x: int
    then: "Program"


@dataclass(frozen=True)
class Given:
    atoms: tuple[Atom, ...]
    then: "Program"


@dataclass(frozen=True)
class Either:
    """One of two bits is true: a test that the solver has no word for."""
    x: int
    y: int
    then: "Program"


Program = Ret | Fail | Draw | Guess | Given | Either


def holds(row: Row, atom: Atom) -> bool:
    match atom:
        case Is(x, b):
            return row[x] == b
        case Pair(x, y, equal):
            return (row[x] == row[y]) == equal


def ways(row: Row, program: Program) -> int | None:
    """What the program returns for one row."""
    match program:
        case Ret(value):
            return value
        case Fail():
            return None
        case Draw(x, off, on):
            return ways(row, on if row[x] else off)
        case Guess(_, then):
            return ways(row, then)
        case Given(atoms, then):
            return ways(row, then) if all(holds(row, a) for a in atoms) else None
        case Either(x, y, then):
            return ways(row, then) if row[x] or row[y] else None


# ---------------------------------------------------------------------------------------------------------------------
# Trees with hints, as in CA15E.Source

@dataclass(frozen=True)
class Choice:
    key: Key
    off: Callable[[], "Tree"]
    on: Callable[[], "Tree"]


@dataclass(frozen=True)
class Under:
    atoms: tuple[Atom, ...]
    then: Callable[[], "Tree"]


Tree = Ret | Fail | Choice | Under


def certain(program: Program) -> tuple[Atom, ...]:
    match program:
        case Ret() | Fail() | Draw():
            return ()
        case Guess(_, then) | Either(_, _, then):
            return certain(then)
        case Given(atoms, then):
            return atoms + certain(then)


def tree(keys: tuple[Key, ...], program: Program) -> Tree:
    def one(x: int, passes: Callable[[bool], bool], then: Callable[[], Tree]) -> Tree:
        return Choice(keys[x], lambda: then() if passes(False) else Fail(), lambda: then() if passes(True) else Fail())

    def two(x: int, y: int, passes: Callable[[bool, bool], bool], then: Callable[[], Tree]) -> Tree:
        return Choice(keys[x], lambda: one(y, lambda b: passes(False, b), then), lambda: one(y, lambda b: passes(True, b), then))

    def tests(atoms: tuple[Atom, ...], then: Callable[[], Tree]) -> Tree:
        match atoms:
            case ():
                return then()
            case (Is(x, b), *rest):
                return one(x, lambda a: a == b, lambda: tests(tuple(rest), then))
            case (Pair(x, y, equal), *rest):
                return two(x, y, lambda a, b: (a == b) == equal, lambda: tests(tuple(rest), then))
            case _:
                raise AssertionError
    def body(program: Program) -> Tree:
        match program:
            case Ret() | Fail():
                return program
            case Draw(x, off, on):
                return Choice(keys[x], lambda: tree(keys, off), lambda: tree(keys, on))
            case Guess(x, then):
                return Choice(keys[x], lambda: body(then), lambda: body(then))
            case Given(atoms, then):
                return tests(atoms, lambda: body(then))
            case Either(x, y, then):
                return two(x, y, lambda a, b: a or b, lambda: body(then))
    return Under(certain(program), lambda: body(program))


@dataclass(frozen=True)
class Skip:
    fuel: int
    state: State


@dataclass(frozen=True)
class Report:
    found: tuple[int, ...]
    cut: bool
    skips: tuple[Skip, ...] = ()
    visits: int = 0
    looked: int = 0

    def beside(self, other: "Report") -> "Report":
        return Report(self.found + other.found, self.cut or other.cut, self.skips + other.skips,
                      self.visits + other.visits, self.looked + other.looked)


def search(fuel: int, state: State, t: Tree) -> Report:
    """The reference."""
    match t:
        case Ret(value):
            return Report((value,), False, visits=1)
        case Fail():
            return Report((), False, visits=1)
        case Under(_, then):
            return search(fuel, state, then())
        case Choice(key, off, on):
            known = dict(state)
            if key in known:
                below = search(fuel, state, on() if known[key] else off())
            elif fuel == 0:
                below = Report((), True)
            else:
                below = search(fuel - 1, ((key, False), *state), off()).beside(search(fuel - 1, ((key, True), *state), on()))
            return Report((), False, visits=1).beside(below)


@dataclass(frozen=True)
class Known:
    rows: frozenset[Row]
    owed: tuple[Atom, ...]


def prune(keys: tuple[Key, ...], budget: int, fuel: int, t: Tree) -> Report:
    def enter(fuel: int, state: State, known: Known, atoms: tuple[Atom, ...], t: Tree) -> Report:
        rows, owed, looked = known.rows, known.owed + atoms, 0
        while owed and looked < budget:
            rows, owed, looked = frozenset(r for r in rows if holds(r, owed[0])), owed[1:], looked + 1
            if not rows:
                return Report((), False, (Skip(fuel, state),), 0, looked)
        return Report((), False, looked=looked).beside(go(fuel, state, Known(rows, owed), t))

    def go(fuel: int, state: State, known: Known, t: Tree) -> Report:
        match t:
            case Ret() | Fail():
                return search(fuel, state, t)
            case Under(atoms, then):
                return enter(fuel, state, known, atoms, then())
            case Choice(key, off, on):
                before = dict(state)
                if key in before:
                    below = go(fuel, state, known, on() if before[key] else off())
                elif fuel == 0:
                    below = Report((), True)
                else:
                    told = {b: tuple(Is(x, b) for x, k in enumerate(keys) if k == key) for b in (False, True)}
                    below = enter(fuel - 1, ((key, False), *state), known, told[False], off()).beside(
                        enter(fuel - 1, ((key, True), *state), known, told[True], on()))
                return Report((), False, visits=1).beside(below)
    return go(fuel, (), Known(frozenset(product((False, True), repeat=len(keys))), ()), t)


def told(keys: tuple[Key, ...], report: Report) -> bool | None:
    """Whether the reference is cut, if that is known without more search."""
    if report.cut:
        return True
    enough = all(sum(k not in dict(s.state) for k in keys) <= s.fuel for s in report.skips)
    return False if enough else None


# ---------------------------------------------------------------------------------------------------------------------
# The same in Agda's notation

def bit(b: bool) -> str:
    return "true" if b else "false"


def var(x: int) -> str:
    return f"({'inr (' * x}inl tt{')' * x})"


def key_text(key: Key) -> str:
    return agda_list([bit(b) for b in key])


def atoms_text(atoms: tuple[Atom, ...]) -> str:
    def text(atom: Atom) -> str:
        match atom:
            case Is(x, b):
                return f"{var(x)} is {bit(b)}"
            case Pair(x, y, equal):
                return f"{var(x)} {'≐' if equal else '≢'} {var(y)}"
    return agda_list([text(a) for a in atoms])


def program_text(program: Program) -> str:
    match program:
        case Ret(value):
            return f"(ret {value})"
        case Fail():
            return "fail"
        case Draw(x, off, on):
            return f"(draw {var(x)} {program_text(off)} {program_text(on)})"
        case Guess(x, then):
            return f"(guess {var(x)} {program_text(then)})"
        case Given(atoms, then):
            return f"(given {atoms_text(atoms)} {program_text(then)})"
        case Either(x, y, then):
            return f"(other {var(x)} {var(y)} _||_ {program_text(then)})"


def status(cut: bool) -> str:
    return "cut" if cut else "exhausted"


def state_text(state: State) -> str:
    return agda_list([f"({key_text(key)} , {bit(b)})" for key, b in state])


HEAD: Final = OPTIONS + """

-- Written by agda/ca15e/replay.py.
module Compared where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA13H.Language
open import CA15E.Prune
open import CA15E.Sound
open import CA15E.Source

keys : (n : Nat) → List ID → Var n → ID
keys (suc n) (i ∷ js) (inl _) = i
keys (suc n) (i ∷ js) (inr x) = keys n js x
keys (suc n) []       _       = []

seen : {n : Nat} {A : Set} → List (Skip n A) → List (Nat × Decisions)
seen []       = []
seen (u ∷ us) = (fuel u , decisions u) ∷ seen us

record Shown : Set where
  constructor shown
  field
    answers? : List Nat
    walked?  : Status
    skips    : List (Nat × Decisions)
    visited  : Nat
    lookups  : Nat
    status?  : Told
    finished : Outcome Nat

show : (n : Nat) → List ID → Nat → Nat → Program n Nat → Shown
show n js k m p = shown (found R) (walked R) (seen (skipped R)) (visits R) (looked R) (status-known n (keys n js) k R) (finish n (keys n js) k R)
  where R = pruned n (keys n js) k m p

reference? : (n : Nat) → List ID → Nat → Program n Nat → Outcome Nat × Nat
reference? n js m p = search m [] (tree (keys n js) p) , nodes m [] (tree (keys n js) p)

"""


@dataclass(frozen=True)
class Sample:
    keys: tuple[Key, ...]
    budget: int
    fuel: int
    program: Program


def outcome(report: Report) -> str:
    return f"(outcome {agda_list([str(v) for v in report.found])} {status(report.cut)})"


def equations(sample: Sample) -> str:
    n, keys = len(sample.keys), agda_list([key_text(k) for k in sample.keys])
    t = tree(sample.keys, sample.program)
    whole, short = search(sample.fuel, (), t), prune(sample.keys, sample.budget, sample.fuel, t)
    if whole.found != short.found:
        fail(f"the account disagrees with itself: {sample}")
    known = told(sample.keys, short)
    skips = agda_list([f"({s.fuel} , {state_text(s.state)})" for s in short.skips])
    said = "not-known" if known is None else f"(it-is {status(known)})"
    p = program_text(sample.program)
    return equation(f"show {n} {keys} {sample.budget} {sample.fuel} {p}",
                    f"shown {agda_list([str(v) for v in short.found])} {status(short.cut)} {skips} {short.visits} {short.looked} {said} {outcome(whole)}") \
        + equation(f"reference? {n} {keys} {sample.fuel} {p}", f"({outcome(whole)} , {whole.visits})")


def drawn(r: random.Random) -> Sample:
    size = r.randrange(1, 5)
    pool = [key for length in range(3) for key in product((False, True), repeat=length)]
    keys = tuple(r.sample(pool, size)) if r.random() < 0.7 else tuple(r.choice(pool[:3]) for _ in range(size))

    def atom() -> Atom:
        return Is(r.randrange(size), r.random() < 0.5) if r.random() < 0.3 else Pair(r.randrange(size), r.randrange(size), r.random() < 0.5)

    def some(depth: int) -> Program:
        kind = r.random()
        if depth == 0 or kind < 0.1:
            return Ret(r.randrange(3)) if r.random() < 0.85 else Fail()
        if kind < 0.35:
            return Draw(r.randrange(size), some(depth - 1), some(depth - 1))
        if kind < 0.55:
            return Guess(r.randrange(size), some(depth - 1))
        if kind < 0.9:
            return Given(tuple(atom() for _ in range(r.randrange(1, 4))), some(depth - 1))
        return Either(r.randrange(size), r.randrange(size), some(depth - 1))
    return Sample(keys, r.choice((0, 1, 2, 3, 9)), r.randrange(size + 1), some(3))


def shapes(samples: list[Sample]) -> list[tuple[str, int]]:
    """What the brief names must occur, or comparing the samples shows little."""
    runs = [(s, prune(s.keys, s.budget, s.fuel, tree(s.keys, s.program)), search(s.fuel, (), tree(s.keys, s.program))) for s in samples]
    return [
        ("a skipped subtree", sum(bool(p.skips) for _, p, _ in runs)),
        ("a skipped subtree and an answer", sum(bool(p.skips and p.found) for _, p, _ in runs)),
        ("a status that isn't known", sum(told(s.keys, p) is None for s, p, _ in runs)),
        ("a reference cut only in skipped subtrees", sum(w.cut and not p.cut for _, p, w in runs)),
        ("two unknowns with one key", sum(len({*s.keys}) < len(s.keys) for s, _, _ in runs)),
        ("an answer returned twice", sum(len({*w.found}) < len(w.found) for _, _, w in runs)),
    ]


def against_rows(samples: list[Sample]) -> int:
    """With fuel for every key, the values found are those of the rows that give equal keys equal bits."""
    compared = 0
    for s in samples:
        found = prune(s.keys, s.budget, len(s.keys), tree(s.keys, s.program))
        rows = [r for r in product((False, True), repeat=len(s.keys)) if len({*zip(s.keys, r, strict=True)}) == len({*s.keys})]
        if found.cut or {*found.found} != {v for r in rows if (v := ways(r, s.program)) is not None}:
            fail(f"the rows disagree: {s}")
        compared += 1
    return compared


def compare(root: Path) -> None:
    r = random.Random(SEED)
    samples = [drawn(r) for _ in range(SAMPLES)]
    for name, number in shapes(samples):
        if number == 0:
            fail(f"no sample has {name}")
        print(f"  programs with {name}: {number}")
    print(f"rows: {against_rows(samples)} programs")
    (root / "Compared.agda").write_text(HEAD + "".join(map(equations, samples)))
    accepted, said = agda(root, "Compared.agda")
    if not accepted:
        fail(f"the comparison is refused: {said[-3000:]}")
    print(f"compared: {len(samples)} programs, {2 * len(samples)} equations")


# ---------------------------------------------------------------------------------------------------------------------
# Faults in what runs. Each must be refused by a proof, and not by Prune itself.

FAULTS: Final = (
    ("a check that stopped counts as a refutation", "result (stopped σ cs) = open-as (known σ cs)", "result (stopped σ cs) = refuted"),
    ("a decision tells the other bit", "enter m ((i , true) ∷ δ) s (told i true) r", "enter m ((i , true) ∷ δ) s (told i false) r"),
    ("a skipped subtree isn't reported", "(skip m δ h ∷ [])", "[]"),
    ("a skipped subtree counts as cut", "report [] exhausted (skip", "report [] cut (skip"),
    ("it is reported with one unit of fuel less", "pruneC nothing      (suc m) δ s i l r =\n    beside (enter m", "pruneC nothing      (suc m) δ s i l r =\n    beside (enter (pred m)"),
    ("a satisfiable branch is dropped with the refuted one", "enterC (open-as s) m δ h = prune m δ s h", "enterC (open-as s) m δ h = report [] exhausted [] 0 0"),
    ("enough fuel is one unit too low", "at-most (suc a) zero    = false", "at-most (suc zero) zero = true\nat-most (suc (suc a)) zero = false"),
    ("an open unknown isn't counted", "if-open nothing  c = suc c", "if-open nothing  c = c"),
    ("the status is said to be known", "tells exhausted false = not-known", "tells exhausted false = it-is exhausted"),
    ("only the first skipped subtree is settled", "settle (u ∷ us) = both (settle-one (ample u) u) (settle us)", "settle (u ∷ us) = settle-one (ample u) u"),
)


def fault(root: Path) -> None:
    def one(number: int, name: str, old: str, new: str) -> str:
        copy = root / str(number)
        shutil.copytree(HERE / "src", copy / "src", ignore=shutil.ignore_patterns("_build"))
        shutil.copytree(HERE / "clients", copy / "clients", ignore=shutil.ignore_patterns("_build"))
        (copy / "cleap-agda.agda-lib").write_text("name: ca15e\ninclude: src clients .\nflags: --safe -W error\n")
        file = copy / "clients" / "CA15E" / "Prune.agda"
        text = file.read_text()
        if text.count(old) != 1:
            fail(f"the fault was not put in: {name}")
        text = text.replace(old, new)
        if "pred m" in new:
            text = text.replace("record Skip (n", "pred : Nat → Nat\npred zero    = zero\npred (suc m) = m\n\nrecord Skip (n")
        file.write_text(text)
        accepted, said = agda(copy, "clients/CA15E/Settled.agda")
        found = re.search(r"CA15E/(\w+)\.agda:(\d+)\.\S+ error: \[(\w+)", said)
        if accepted or not found or found[1] == "Prune":
            fail(f"not noticed: {name}\n{said[-800:]}")
        return f"{name}: {found[3]} in {found[1]}, line {found[2]}"
    with ThreadPoolExecutor(4) as pool:
        for line in pool.map(lambda numbered: one(numbered[0], *numbered[1]), enumerate(FAULTS)):
            print(line, flush=True)


# ---------------------------------------------------------------------------------------------------------------------

def generate_and_test(size: int) -> Program:
    """Draws every unknown, then asks that each equals the next older one and that the ends differ."""
    program: Program = Given((*(Pair(x, x - 1, True) for x in range(size - 1, 0, -1)), Pair(size - 1, 0, False)), Ret(7))
    for x in range(size):
        program = Guess(x, program)
    return program


def alone(program: Program) -> Program:
    """The guard without the draws before it."""
    return alone(program.then) if isinstance(program, Guess) else program


def count() -> None:
    print("unknowns | nodes visited by the reference, guard alone | after drawing them all | nodes visited when pruned | constraints looked at")
    for size in (2, 4, 8, 12):
        keys = tuple(tuple(b == "1" for b in f"{x:05b}") for x in range(size))
        whole = generate_and_test(size)
        plain = [search(size, (), tree(keys, p)).visits for p in (alone(whole), whole)]
        short = [prune(keys, 99, size, tree(keys, p)) for p in (alone(whole), whole)]
        if short[0] != short[1] or short[1].found:
            fail("the two are not pruned alike")
        print(f"{size} | {plain[0]} | {plain[1]} | {short[1].visits} | {short[1].looked}")


def main() -> None:
    match sys.argv[1:]:
        case ["count"]:
            count()
        case ["compare" | "fault" as mode]:
            with tempfile.TemporaryDirectory() as name:
                root = Path(name)
                if mode == "fault":
                    fault(root)
                    return
                for part in ("src", "clients"):
                    shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build"))
                (root / "cleap-agda.agda-lib").write_text("name: ca15e\ninclude: src clients .\nflags: --safe -W error\n")
                compare(root)
        case _:
            fail("give `compare`, `fault` or `count`")


if __name__ == "__main__":
    main()
