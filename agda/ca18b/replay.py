#!/usr/bin/env python3
"""Step CA18B: random guards against an account in Python, faults that the proofs must notice, and the work avoided
(doc/reports/REPORT-CA18B.md). Run by hand; the study's check covers agda/clients/CA18B and agda/test/refused/CA18B only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca18b/replay.py compare'    guards and payments, by `refl`
    nix-shell agda/toolchain.nix --run 'python3 agda/ca18b/replay.py fault'      the faults
    python3 agda/ca18b/replay.py count                                           the tables of work in the report

The account finds the needed bits another way than Agda does: it lists every path through a number, keeps those whose
value passes, and takes what they have in common before they part. Its solver is a table from unknowns to bits.
Needs `agda` of the study's pin on the PATH.
"""
import random
import re
import shutil
import sys
import tempfile
import threading
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from functools import cache
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "ca11e"))
sys.dont_write_bytecode = True
from prices import OPTIONS, agda, agda_list, equation  # noqa: E402

SEED: Final = 18
SAMPLES: Final = 120


def fail(message: str) -> NoReturn:
    raise SystemExit(f"ca18b: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# Lifted numbers, sums and guards

Key = tuple[bool, ...]
Bits = tuple[tuple[Key, bool], ...]
State = tuple[tuple[Key, bool], ...]                     # the decisions, the last one first


@dataclass(frozen=True)
class Numeral:
    value: int


@dataclass(frozen=True)
class More:
    """Some successors of a number."""
    by: int
    of: "Number"


@dataclass(frozen=True)
class Choice:
    key: Key
    off: "Number"
    on: "Number"


@dataclass(frozen=True)
class Failed:
    pass


Number = Numeral | More | Choice | Failed


@dataclass(frozen=True)
class Var:
    place: int                                           # the oldest is 0


@dataclass(frozen=True)
class Nil:
    pass


@dataclass(frozen=True)
class Up:
    of: "Sum"


@dataclass(frozen=True)
class Plus:
    a: "Sum"
    b: "Sum"


Sum = Var | Nil | Up | Plus


def items(g: Sum) -> tuple[int | None, ...]:
    """The variables from left to right, with `None` for a unit."""
    match g:
        case Var(place):
            return (place,)
        case Nil():
            return ()
        case Up(of):
            return (None, *items(of))
        case Plus(a, b):
            return items(a) + items(b)


def paths(a: Number) -> Iterator[tuple[Bits, int]]:
    match a:
        case Numeral(value):
            yield (), value
        case More(by, of):
            yield from ((bits, value + by) for bits, value in paths(of))
        case Choice(key, off, on):
            for b, branch in ((False, off), (True, on)):
                yield from ((((key, b), *bits), value) for bits, value in paths(branch))
        case Failed():
            return


@cache
def listed(a: Number) -> tuple[tuple[Bits, int], ...]:
    return tuple(paths(a))


@cache
def constructors(a: Number) -> int:
    """What one walk through the whole number looks at."""
    match a:
        case Numeral(value):
            return value + 1
        case More(by, of):
            return by + constructors(of)
        case Choice(_, off, on):
            return 1 + constructors(off) + constructors(on)
        case Failed():
            return 1


def keys(a: Number) -> tuple[Key, ...]:
    match a:
        case More(_, of):
            return keys(of)
        case Choice(key, off, on):
            return (key, *keys(off), *keys(on))
        case _:
            return ()


def common(passing: list[Bits]) -> Bits:
    """What all of them begin with."""
    first = passing[0]
    length = 0
    while all(len(p) > length and p[length] == first[length] for p in passing) if len(first) > length else False:
        length += 1
    return first[:length]


def needed(env: tuple[Number, ...], left: int | None, rest: tuple[int | None, ...]) -> Bits | None:
    """The bits that every success needs, where `left` is to be paid by `rest`. `None` if there is no success."""
    if left is None:
        return None
    bits: Bits = ()
    for x in dict.fromkeys(reversed([i for i in rest if i is not None])):        # by the last place where it comes
        worth = [[v for _, v in listed(env[i])] if i is not None else [1] for i in rest if i != x]
        if not all(worth):
            return None
        low, high, often = sum(map(min, worth)), sum(map(max, worth)), rest.count(x)
        passing = [p for p, v in listed(env[x]) if low + often * v <= left <= high + often * v]
        if not passing:
            return None
        bits = common(passing) + bits
    return bits


def walked(env: tuple[Number, ...], left: int | None, rest: tuple[int | None, ...]) -> int:
    """How many constructors of numbers Agda's functions look at for such a hint: for each variable its own number,
    and the numbers of all other places for their range."""
    if left is None:
        return 0
    places = [i for i in rest if i is not None]
    return sum(constructors(env[x]) + sum(constructors(env[i]) for i in places if i != x) for x in set(places))


# ---------------------------------------------------------------------------------------------------------------------
# The search, with and without hints. The guard is read item by item, then the pair behind it.

@dataclass(frozen=True)
class Guard:
    total: Sum
    target: int
    env: tuple[Number, ...]
    pair: tuple[Number, Number]


@dataclass(frozen=True)
class Skip:
    fuel: int
    state: State


@dataclass
class Report:
    found: list[tuple[int, int]] = field(default_factory=list)
    cut: bool = False
    skips: list[Skip] = field(default_factory=list)
    visits: int = 0
    looked: int = 0
    read: int = 0                                        # constructors of numbers, while searching
    hints: int = 0
    walked: int = 0                                      # constructors of numbers, for the hints
    compared: int = 0                                    # keys compared with the solver's list


@dataclass(frozen=True)
class Solver:
    unknowns: tuple[Key, ...]
    budget: int


def go(guard: Guard, fuel: int, solver: Solver | None, state: State = ()) -> Report:
    """With a solver the pruned search, and without one the reference, after some decisions."""
    out = Report()
    order = items(guard.total)
    size = len(order)

    def tell(fuel: int, state: dict[Key, bool], known: dict[int, bool], owed: tuple[tuple[int, bool], ...]) -> tuple[dict[int, bool], tuple[tuple[int, bool], ...]] | None:
        assert solver
        done = 0
        table = dict(known)
        while owed and done < solver.budget:
            (x, b), owed, done = owed[0], owed[1:], done + 1
            out.looked += 1
            if table.setdefault(x, b) != b:
                out.skips.append(Skip(fuel, tuple(reversed(state.items()))))
                return None
        return table, owed

    def constraints(bits: Bits | None) -> tuple[tuple[int, bool], ...]:
        assert solver
        if bits is None:
            return ((0, True), (0, False)) if solver.unknowns else ()
        out.compared += sum(solver.unknowns.index(key) + 1 if key in solver.unknowns else len(solver.unknowns) for key, _ in bits)
        return tuple((solver.unknowns.index(key), b) for key, b in bits if key in solver.unknowns)

    def number(a: Number, place: int, left: int | None, value: int, first: int, fuel: int, state: dict[Key, bool],
               known: dict[int, bool], owed: tuple[tuple[int, bool], ...]) -> None:
        """Reads `a` at a place: an item of the sum, or then a field of the pair."""
        while True:
            match a:
                case Numeral(by) | More(by, _):
                    value += by
                    out.read += by + isinstance(a, Numeral)
                    if place < size:
                        left = None if left is None or left < by else left - by
                    if isinstance(a, Numeral):
                        break
                    a = a.of
                case Failed():
                    out.visits += 1
                    out.read += 1
                    return
                case Choice(key, off, on):
                    out.visits += 1
                    out.read += 1
                    if key in state:
                        a = on if state[key] else off
                        continue
                    if fuel == 0:
                        out.cut = True
                        return
                    for b, branch in ((False, off), (True, on)):
                        now = {**state, key: b}
                        if solver:
                            out.compared += len(solver.unknowns)
                            told = tuple((x, b) for x, k in enumerate(solver.unknowns) if k == key)
                            checked = tell(fuel - 1, now, known, owed + told)
                            if checked:
                                number(branch, place, left, value, first, fuel - 1, now, *checked)
                        else:
                            number(branch, place, left, value, first, fuel - 1, now, known, owed)
                    return
        after(place + 1, left, value, first, fuel, state, known, owed)

    def after(place: int, left: int | None, value: int, first: int, fuel: int, state: dict[Key, bool],
              known: dict[int, bool], owed: tuple[tuple[int, bool], ...]) -> None:
        while place < size and order[place] is None:
            left, place = None if not left else left - 1, place + 1
        if place < size:
            x = order[place]
            assert x is not None
            if solver:
                out.hints += 1
                out.walked += walked(guard.env, left, order[place:])
                checked = tell(fuel, state, known, owed + constraints(needed(guard.env, left, order[place:])))
                if checked is None:
                    return
                known, owed = checked
            number(guard.env[x], place, left, 0, 0, fuel, state, known, owed)
        elif place == size and left != 0:
            out.visits += 1
        elif place == size:
            number(guard.pair[0], size, left, 0, 0, fuel, state, known, owed)
        elif place == size + 1:
            number(guard.pair[1], size + 1, left, 0, value, fuel, state, known, owed)
        else:
            out.visits += 1
            out.found.append((first, value))
    after(0, guard.target, 0, 0, fuel, dict(reversed(state)), {}, ())
    return out


def told(solver: Solver, report: Report) -> bool | None:
    """Whether the reference is cut, if that is known without more search."""
    if report.cut:
        return True
    enough = all(sum(k not in dict(s.state) for k in solver.unknowns) <= s.fuel for s in report.skips)
    return False if enough else None


# ---------------------------------------------------------------------------------------------------------------------
# The payment query, its numbers at the generator's keys

def up_to(supply: Key, n: int) -> Number:
    """`upTo`: the largest value first."""
    return Numeral(0) if n == 0 else Choice(supply, Numeral(n), up_to((False, True, *supply), n - 1))


ONES: Final[Key] = (False, False, False)
TWOS: Final[Key] = (False, False, True, False)
PAID: Final = Plus(Var(3), Plus(Var(4), Var(4)))


def payment(t: int, b: int, c: int) -> Guard:
    x, y = up_to(ONES, b), up_to(TWOS, c)
    return Guard(PAID, t, (Numeral(t), Numeral(b), Numeral(c), x, y), (x, y))


def every_key(guard: Guard) -> tuple[Key, ...]:
    return tuple(k for a in (*guard.env, *guard.pair) for k in keys(a))


# ---------------------------------------------------------------------------------------------------------------------
# The same in Agda's notation

def bit(b: bool) -> str:
    return "true" if b else "false"


def key_text(key: Key) -> str:
    return agda_list([bit(b) for b in key])


def number_text(a: Number) -> str:
    match a:
        case Numeral(value):
            return f"(numᴸ {value})"
        case More(by, of):
            return f"{'(sucᴸ ' * by}{number_text(of)}{')' * by}"
        case Choice(key, off, on):
            return f"(choiceᴺ {key_text(key)} {number_text(off)} {number_text(on)})"
        case Failed():
            return "failᴺ"


def sum_text(g: Sum, size: int) -> str:
    match g:
        case Var(place):
            back = size - 1 - place
            return f"(at {'(there ' * back}here{')' * back})"
        case Nil():
            return "nil"
        case Up(of):
            return f"(up {sum_text(of, size)})"
        case Plus(a, b):
            return f"({sum_text(a, size)} ⊕ {sum_text(b, size)})"


def status(cut: bool) -> str:
    return "cut" if cut else "exhausted"


def bits_text(bits: Bits | State) -> str:
    return agda_list([f"({key_text(key)} , {bit(b)})" for key, b in bits])


def pairs_text(found: list[tuple[int, int]]) -> str:
    return agda_list([f"({x} , {y})" for x, y in found])


HEAD: Final = OPTIONS + """

-- Written by agda/ca18b/replay.py.
module Compared where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import Kics.Types
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; ∅; _▸_; nat; here; there)
open import Search.Programs using (numᴸ)
open import CA11H.Workload using (tied; tree) renaming (result to outcome-of)
open import CA15E.Prune
open import CA15E.Sound
open import CA18B.Syntax
open import CA18B.Numbers using (Bits)
open import CA18B.Hints
open import CA18B.Payment using (numbers; ones; twos; payment; keys-of)

seen : {n : Nat} {A : Set} → List (Skip n A) → List (Nat × Decisions)
seen []       = []
seen (u ∷ us) = (fuel u , decisions u) ∷ seen us

record Shown : Set where
  constructor shown
  field
    first?  : Bits
    pays    : List (Nat × Nat)
    walked? : Status
    skips   : List (Nat × Decisions)
    visited : Nat
    lookups : Nat

report-of : {Γ : Ctx} → List ID → Nat → Nat → Sum Γ → Nat → Envᴸ Γ → Pairᴸ → (ks : List ID) → Report (size ks) (Nat × Nat)
report-of _ k m g t γ p ks = begin (size ks) (key ks) k m (hinted g t γ p ks)

show : {Γ : Ctx} → List ID → Nat → Nat → Sum Γ → Nat → Envᴸ Γ → Pairᴸ → Shown
show ks k m g t γ p = shown (bits γ (just t) (items g)) (found R) (walked R) (seen (skipped R)) (visits R) (looked R)
  where R = report-of ks k m g t γ p ks

-- What is said of the status, and the settled outcome, when the list has every key
end-of : {Γ : Ctx} → List ID → Nat → Nat → Sum Γ → Nat → Envᴸ Γ → Pairᴸ → Told × Outcome (Nat × Nat)
end-of ks k m g t γ p = status-known (size ks) (key ks) k R , finish (size ks) (key ks) k R
  where R = report-of ks k m g t γ p ks

reference? : {Γ : Ctx} → Nat → Sum Γ → Nat → Envᴸ Γ → Pairᴸ → Outcome (Nat × Nat) × Nat
reference? m g t γ p = search m [] (guarded g [] t γ p) , nodes m [] (guarded g [] t γ p)

"""


@dataclass(frozen=True)
class Sample:
    guard: Guard
    solver: Solver
    fuel: int
    covered: bool


def outcome(report: Report) -> str:
    return f"(outcome {pairs_text(report.found)} {status(report.cut)})"


def equations(sample: Sample, words: str | None = None) -> str:
    guard, solver, fuel = sample.guard, sample.solver, sample.fuel
    whole, short = go(guard, fuel, None), go(guard, fuel, solver)
    if whole.found != short.found:
        fail(f"the account disagrees with itself: {sample}")
    size = len(guard.env)
    env = "tt"
    for a in guard.env:
        env = f"({env} , {number_text(a)})"
    scope = "(∅" + " ▸ nat" * size + ")"
    ks = agda_list([key_text(k) for k in solver.unknowns])
    the_guard = words or f"{sum_text(guard.total, size)} {guard.target} {env} (pairᴸ {number_text(guard.pair[0])} {number_text(guard.pair[1])})"
    if words:
        scope = "_"
    first = needed(guard.env, guard.target, items(guard.total))
    skips = agda_list([f"({s.fuel} , {bits_text(s.state)})" for s in short.skips])
    known = told(solver, short)
    said = "not-known" if known is None else f"(it-is {status(known)})"
    text = equation(f"show {{{scope}}} {ks} {solver.budget} {fuel} {the_guard}",
                    f"shown {'nothing' if first is None else f'(just {bits_text(first)})'} {pairs_text(short.found)} {status(short.cut)} {skips} {short.visits} {short.looked}")
    text += equation(f"reference? {{{scope}}} {fuel} {the_guard}", f"({outcome(whole)} , {whole.visits})")
    if sample.covered:
        text += equation(f"end-of {{{scope}}} {ks} {solver.budget} {fuel} {the_guard}", f"({said} , {outcome(whole)})")
    return text


def drawn(r: random.Random) -> Sample:
    pool: list[Key] = [(), (False,), (True,), (False, True), (True, True)]

    def number(depth: int) -> Number:
        kind = r.random()
        if depth == 0 or kind < 0.2:
            return Numeral(r.randrange(4)) if r.random() < 0.92 else Failed()
        if kind < 0.35:
            return More(r.randrange(1, 3), number(depth - 1))
        return Choice(r.choice(pool), number(depth - 1), number(depth - 1))

    def total(depth: int) -> Sum:
        kind = r.random()
        if depth == 0 or kind < 0.25:
            return Var(r.randrange(3)) if r.random() < 0.85 else Nil()
        return Up(total(depth - 1)) if kind < 0.4 else Plus(total(depth - 1), total(depth - 1))
    env = tuple(number(2) for _ in range(3))
    pair = (r.choice(env), r.choice(env)) if r.random() < 0.7 else (number(1), number(1))
    guard = Guard(total(2), r.randrange(8), env, pair)
    unknowns = every_key(guard)
    covered = r.random() < 0.8
    if not covered:
        unknowns = tuple(k for k in unknowns if r.random() < 0.6)
    elif r.random() < 0.5:
        unknowns = tuple(dict.fromkeys(unknowns))
    return Sample(guard, Solver(unknowns, r.choice((0, 1, 2, 4, 20))), r.randrange(6), covered)


def shapes(samples: list[Sample]) -> list[tuple[str, int]]:
    """What the brief names must occur, or comparing the samples shows little."""
    runs = [(s, go(s.guard, s.fuel, s.solver), go(s.guard, s.fuel, None)) for s in samples]
    return [
        ("a skipped subtree", sum(bool(p.skips) for _, p, _ in runs)),
        ("a skipped subtree and an answer", sum(bool(p.skips and p.found) for _, p, _ in runs)),
        ("a hint that says something, and no skipped subtree", sum(bool(needed(s.guard.env, s.guard.target, items(s.guard.total)) and not p.skips) for s, p, _ in runs)),
        ("a status that isn't known", sum(s.covered and told(s.solver, p) is None for s, p, _ in runs)),
        ("a reference cut only in skipped subtrees", sum(w.cut and not p.cut for _, p, w in runs)),
        ("a key left out of the list", sum(not s.covered for s, _, _ in runs)),
        ("an answer returned twice", sum(len({*w.found}) < len(w.found) for _, _, w in runs)),
    ]


def compare(root: Path) -> None:
    r = random.Random(SEED)
    samples = [drawn(r) for _ in range(SAMPLES)]
    for name, amount in shapes(samples):
        if amount == 0:
            fail(f"no sample has {name}")
        print(f"  guards with {name}: {amount}")
    texts = [equations(s) for s in samples]
    paid = [(t, b, c) for b in range(4) for c in range(3) for t in range(b + 2 * c + 2)]
    for t, b, c in paid:
        guard = payment(t, b, c)
        solver = Solver(keys(guard.env[3]) + keys(guard.env[4]), 99)
        direct = [(x, y) for x in range(b, -1, -1) for y in range(c, -1, -1) if x + 2 * y == t]
        if go(guard, b + c, solver).found != direct:
            fail(f"the loops disagree: {t} {b} {c}")
        for fuel in range(b + c + 1):
            words = f"(Guard.sum payment) {t} (numbers {t} {b} {c}) (pairᴸ (ones {b}) (twos {c}))"
            texts.append(equations(Sample(guard, solver, fuel, True), words))
            texts.append(equation(f"outcome-of tied {t} {b} {c} {fuel}", outcome(go(guard, fuel, None))))
    print(f"payments: {len(paid)}, at every fuel up to enough")
    (root / "Compared.agda").write_text(HEAD + "".join(texts))
    accepted, said = agda(root, "Compared.agda")
    if not accepted:
        fail(f"the comparison is refused: {said[-3000:]}")
    print(f"compared: {sum(text.count(' = refl') for text in texts)} equations")


# ---------------------------------------------------------------------------------------------------------------------
# Faults in what runs. Each must be refused by a proof, and not by the module that has it.

FAULTS: Final = (
    ("the bit of the branch that is out", "Numbers", "just (with-bit i true bs)", "just (with-bit i false bs)"),
    ("a branch's bits although both are possible", "Numbers", "turn i (just _)  (just _)  = just []", "turn i (just bs) (just _)  = just bs"),
    ("the least value ignores one branch", "Numbers", "just (lesser a c , greater b d)", "just (c , greater b d)"),
    ("the greatest value forgets the longer side", "Numbers", "greater (suc m) zero    = suc m", "greater (suc m) zero    = zero"),
    ("the two ends of the range are changed round", "Hints", "at-most (a + times c v) r && at-most r (b + times c v)", "at-most (b + times c v) r && at-most r (a + times c v)"),
    ("a variable that comes twice counts once", "Hints", "one-more true  n = suc n", "one-more true  n = suc zero"),
    ("the hint forgets what is paid already", "Hints", "under (announce ks (bits o (at x ∷ us)))", "under (announce ks (bits (just 0) (at x ∷ us)))"),
    ("a hint is said of the items without the next one", "Hints", "under (announce ks (bits o (at x ∷ us)))", "under (announce ks (bits o us))"),
    ("a key gets the unknown of another", "Hints", "among i us false (just x) = just (inr x)", "among i us false (just x) = just (inl tt)"),
    ("too much paid is taken for enough", "Hints", "less-one (just zero)    = nothing", "less-one (just zero)    = just zero"),
    ("the callee isn't compared", "Syntax", "if (same-term f minusᴱ)", "if true"),
)


def fault(root: Path) -> None:
    def one(number: int, name: str, module: str, old: str, new: str) -> str:
        copy = root / str(number)
        shutil.copytree(HERE / "src", copy / "src", ignore=shutil.ignore_patterns("_build"))
        shutil.copytree(HERE / "clients", copy / "clients", ignore=shutil.ignore_patterns("_build"))
        (copy / "cleap-agda.agda-lib").write_text("name: ca18b\ninclude: src clients .\nflags: --safe -W error\n")
        file = copy / "clients" / "CA18B" / f"{module}.agda"
        text = file.read_text()
        if text.count(old) != 1:
            fail(f"the fault was not put in: {name}")
        file.write_text(text.replace(old, new))
        accepted, said = agda(copy, "clients/CA18B/Controls.agda")
        found = re.search(r"CA18B/(\w+)\.agda:(\d+)\.\S+ error: \[(\w+)", said)
        if accepted or not found:
            fail(f"not noticed: {name}\n{said[-800:]}")
        return f"{name}: {found[3]} in {found[1]}, line {found[2]}"
    with ThreadPoolExecutor(3) as pool:
        for line in pool.map(lambda numbered: one(numbered[0], *numbered[1]), enumerate(FAULTS)):
            print(line, flush=True)


# ---------------------------------------------------------------------------------------------------------------------

def count() -> None:
    print("t | b | c | fuel | answers | nodes: reference | nodes: pruned | subtrees skipped | hints | constraints looked at"
          " | keys compared | number parts read: reference | read: pruned | read for hints | status | nodes to settle it")
    for t, b, c, fuel in ((4, 4, 2, 6), (0, 4, 2, 6), (9, 4, 2, 6), (9, 4, 2, 3), (16, 16, 8, 24), (120, 120, 60, 180), (240, 120, 60, 180),
                          (0, 120, 60, 180), (241, 120, 60, 180), (120, 120, 60, 90), (241, 120, 60, 90)):
        guard = payment(t, b, c)
        solver = Solver(keys(guard.env[3]) + keys(guard.env[4]), 10 ** 6)
        whole, short = go(guard, fuel, None), go(guard, fuel, solver)
        if whole.found != short.found:
            fail("the answers differ")
        known = told(solver, short)
        # No key comes twice, so the reference reads one decided choice for each decision on its way to the subtree.
        settling = 0
        if known is None:
            unsure = [s for s in short.skips if told(solver, Report(skips=[s])) is None]
            settling = sum(go(guard, s.fuel, None, s.state).visits - len(s.state) for s in unsure)
        said = {True: "cut", False: "exhausted", None: "not known"}[known]
        print(f"{t} | {b} | {c} | {fuel} | {len(whole.found)} | {whole.visits} | {short.visits} | {len(short.skips)} | {short.hints} | {short.looked}"
              f" | {short.compared} | {whole.read} | {short.read} | {short.walked} | {said} | {settling}")


def main() -> None:
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["count"]:
            threading.stack_size(1 << 29)
            worker = threading.Thread(target=count)
            worker.start()
            worker.join()
        case ["compare" | "fault" as mode]:
            with tempfile.TemporaryDirectory() as name:
                root = Path(name)
                if mode == "fault":
                    fault(root)
                    return
                for part in ("src", "clients"):
                    shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build"))
                (root / "cleap-agda.agda-lib").write_text("name: ca18b\ninclude: src clients .\nflags: --safe -W error\n")
                compare(root)
        case _:
            fail("give `compare`, `fault` or `count`")


if __name__ == "__main__":
    main()
