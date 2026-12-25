#!/usr/bin/env python3
"""Step CA16C: its modules from no interface files, and its footprint against an independent account
(doc/reports/REPORT-CA16C.md). Run by hand; the study's check covers agda/clients/CA16C and agda/test/refused/CA16C only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca16c/footprint.py'            everything, the parts at once
    nix-shell agda/toolchain.nix --run 'python3 agda/ca16c/footprint.py count'      the small enumeration, here and in Agda
    nix-shell agda/toolchain.nix --run 'python3 agda/ca16c/footprint.py compare'    larger trees, and the wrong accounts
    nix-shell agda/toolchain.nix --run 'python3 agda/ca16c/footprint.py roots'      the modules, what they reach, the refusals
    nix-shell agda/toolchain.nix --run 'python3 agda/ca16c/footprint.py record'     as `roots`, but write agda/ca16c/closure.txt

The account here is no search. It looks at each place of a tree by its path from the root: the path's decisions say whether
the run gets there, whether it is new to the run, and whether the incoming state was asked. `count` takes every tree of
height two or less over three leaves and two keys, every pair of states and three fuels. Agda counts the same with its own
search and must reach the same numbers. Works on copies without the Cubical library. Needs `agda` of the study's pin on
the PATH.
"""
import random
import shutil
import sys
import tempfile
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from functools import cache
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "ca11e"))
sys.dont_write_bytecode = True
from prices import KEYS, OPTIONS, Choice, Fail, Path_, Ret, Start, Tree, agda, agda_list, begun, equation, text  # noqa: E402

ROOTS: Final = ("Footprint", "Reuse", "First", "Cost", "Controls")
SEED: Final = 16
SAMPLES: Final = 60


def fail(message: str) -> NoReturn:
    raise SystemExit(f"ca16c: {message}")


def ensure(holds: bool, message: str) -> None:
    if not holds:
        fail(message)


def accept(root: Path, *arguments: str) -> None:
    accepted, said = agda(root, *arguments)
    ensure(accepted, f"{arguments[-1]} is not accepted: {said[-3000:]}")


# ---------------------------------------------------------------------------------------------------------------------
# The account, by paths

Answer = bool | None                                      # None: the key was open
Need = tuple[str, Answer]
Trace = tuple[int, Path_, int]                            # the value, the run's own decisions with the newest first, the fuel left
Traces = tuple[tuple[Trace, ...], bool]                   # and whether all of the tree was seen


@dataclass(frozen=True)
class Run:
    traces: Traces
    needs: tuple[Need, ...]
    upto_first: tuple[Need, ...]                          # what was asked before the first answer
    successful: tuple[Need, ...]                          # what was asked on the way to some answer
    visited: int


@cache
def places(tree: Tree, path: Path_ = ()) -> tuple[tuple[Path_, Tree], ...]:
    """Every place with the path to it, the root first and the left before the right."""
    below: tuple[tuple[Path_, Tree], ...] = ()
    if isinstance(tree, Choice):
        below = places(tree.left, (*path, (tree.key, False))) + places(tree.right, (*path, (tree.key, True)))
    return ((path, tree), *below)


def run(tree: Tree, fuel: int, start: dict[str, bool]) -> Run:
    found: list[Trace] = []
    reasons: list[tuple[Path_, Need]] = []
    ways: list[Path_] = []
    upto_first: tuple[Need, ...] | None = None
    everything, visited = True, 0
    for path, here in places(tree):
        own: dict[str, bool] = {}
        for key, side in path:                           # the path must keep to the start and to itself
            if start.get(key, own.setdefault(key, side) if key not in start else side) != side:
                break
        else:
            spare = fuel - len(own)
            if spare < 0:
                everything = False
                continue
            match here:
                case Ret(value):
                    found.append((value, tuple(reversed(own.items())), spare))
                    ways.append(path)
                    if upto_first is None:
                        upto_first = tuple(need for _, need in reasons)
                case Choice(key, _, _):
                    visited += 1
                    if key not in own:
                        reasons.append((path, (key, start.get(key))))
                case Fail():
                    pass
    needs = tuple(need for _, need in reasons)
    return Run((tuple(found), everything), needs, needs if upto_first is None else upto_first,
               tuple(need for path, need in reasons if any(way[:len(path)] == path for way in ways)), visited)


def fits(needs: tuple[Need, ...], state: dict[str, bool]) -> bool:
    return all(state.get(key) == answer for key, answer in needs)


@cache
def keys_of(tree: Tree) -> frozenset[str]:
    return frozenset(here.key for _, here in places(tree) if isinstance(here, Choice))


def newest(state: Start) -> dict[str, bool]:
    return dict(reversed(state))


def once(needs: tuple[Need, ...]) -> tuple[tuple[Need, ...], int]:
    """The last of each, and how many comparisons a search from the front of the rest makes."""
    kept: list[Need] = []
    compared = 0
    for need in reversed(needs):
        known = need in kept
        compared += kept.index(need) + 1 if known else len(kept)
        if not known:
            kept.insert(0, need)
    return tuple(kept), compared


# ---------------------------------------------------------------------------------------------------------------------
# The small enumeration

def trees(height: int) -> list[Tree]:
    small: list[Tree] = [Fail(), Ret(0), Ret(1)]
    if height == 0:
        return small
    lower = trees(height - 1)
    return small + [Choice(key, left, right) for key in "ab" for left, right in product(lower, repeat=2)]


STATES: Final[tuple[dict[str, bool], ...]] = tuple(
    {key: side for key, side in zip("ab", sides, strict=True) if side is not None} for sides in product((None, False, True), repeat=2))

# Tests of a second state that are too weak: what each keeps of the old run
WEAK: Final[dict[str, Callable[[Run], tuple[Need, ...]]]] = {
    "the keys that were open are left out": lambda old: tuple(need for need in old.needs if need[1] is not None),
    "only what the first answer needed": lambda old: old.upto_first,
    "only what lies on the way to an answer": lambda old: old.successful,
}


@dataclass(frozen=True)
class Counts:
    comparisons: int
    accepted: int                                        # by the footprint
    gained: int                                          # and not by all keys of the tree
    lost: int                                            # by all keys and not by the footprint: must be 0
    wrong: int                                           # accepted, with other traces or another status: must be 0
    weak: tuple[int, ...]                                # accepted by each weak test, with other traces or another status


def counted() -> Counts:
    comparisons = accepted = gained = lost = wrong = 0
    weak = [0] * len(WEAK)
    for tree in trees(2):
        for fuel in range(3):
            runs = [run(tree, fuel, state) for state in STATES]
            for old_state, old in zip(STATES, runs, strict=True):
                kept = [part(old) for part in WEAK.values()]
                for state, new in zip(STATES, runs, strict=True):
                    comparisons += 1
                    differs = new.traces != old.traces
                    everywhere = all(state.get(key) == old_state.get(key) for key in keys_of(tree))
                    if fits(old.needs, state):
                        accepted += 1
                        gained += not everywhere
                        wrong += differs
                    else:
                        lost += everywhere
                    if differs:
                        for n, needs in enumerate(kept):
                            weak[n] += fits(needs, state)
    return Counts(comparisons, accepted, gained, lost, wrong, tuple(weak))


COUNTING: Final = OPTIONS + """

-- Written by agda/ca16c/footprint.py.
module Counted where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Keys using (keys)
open import CA13I.Replay
open import CA16C.Footprint
open import CA16C.First
open import CA16C.Controls

private variable
  A B : Set

gather : (A → List B) → List A → List B
gather f []       = []
gather f (x ∷ xs) = f x ++ gather f xs

trees : Nat → List (Tree Nat)
trees zero    = fail ∷ ret 0 ∷ ret 1 ∷ []
trees (suc n) = shareᴸ (trees n) λ ts → trees zero ++ gather (λ i → gather (λ l → gather (λ r → choice i l r ∷ []) ts) ts) (a ∷ b ∷ [])

states : List Decisions
states = gather (λ x → gather (λ y → (x ++ y) ∷ []) (one b)) (one a)
  where
  one : ID → List Decisions
  one i = [] ∷ ((i , false) ∷ []) ∷ ((i , true) ∷ []) ∷ []

sameℕ : Nat → Nat → Bool
sameℕ zero    zero    = true
sameℕ zero    (suc _) = false
sameℕ (suc _) zero    = false
sameℕ (suc m) (suc n) = sameℕ m n

same-side : Bool → Bool → Bool
same-side p q = same-answer (just p) (just q)

same-made : Decisions → Decisions → Bool
same-made []            []            = true
same-made []            (_ ∷ _)       = false
same-made (_ ∷ _)       []            = false
same-made ((i , p) ∷ δ) ((j , q) ∷ ε) = sameID i j && same-side p q && same-made δ ε

same-list : List (Trace Nat) → List (Trace Nat) → Bool
same-list []                 []                 = true
same-list []                 (_ ∷ _)            = false
same-list (_ ∷ _)            []                 = false
same-list (trace v Δ g ∷ xs) (trace w Λ h ∷ ys) = sameℕ v w && same-made Δ Λ && sameℕ g h && same-list xs ys

same-status : Status → Status → Bool
same-status exhausted exhausted = true
same-status exhausted cut       = false
same-status cut       exhausted = false
same-status cut       cut       = true

same : Outcome (Trace Nat) → Outcome (Trace Nat) → Bool
same o p = same-status (status o) (status p) && same-list (answers o) (answers p)

not : Bool → Bool
not true  = false
not false = true

all-keys : List ID → Decisions → Decisions → Bool
all-keys []       δ ε = true
all-keys (i ∷ is) δ ε = same-answer (decided i δ) (decided i ε) && all-keys is δ ε

-- Comparisons, accepted, accepted beyond all keys, wrong, wrong without the misses, wrong from the first answer
record Counts : Set where
  constructor counts
  field
    c₁ c₂ c₃ c₄ c₅ c₆ : Nat
open Counts

plus : Counts → Counts → Counts
plus (counts c d e f g h) (counts c′ d′ e′ f′ g′ h′) = counts (c + c′) (d + d′) (e + e′) (f + f′) (g + g′) (h + h′)

one-if : Bool → Nat
one-if true  = 1
one-if false = 0

total : List Counts → Counts
total []       = counts 0 0 0 0 0 0
total (x ∷ xs) = plus x (total xs)

-- The old run's footprints are computed once, and the results are those of CA13I's search.
Old : Set
Old = Decisions × (Outcome (Trace Nat) × (List Need × List Need))

pair : List ID → Old → Old → Counts
pair is (δ , o , whole , first′) (ε , p , _) =
  shareᴸ (matches whole ε) λ fit → shareᴸ (not (same p o)) λ differs →
  counts 1 (one-if fit) (one-if (fit && not (all-keys is δ ε))) (one-if (fit && differs))
         (one-if (matches (hits-only whole) ε && differs)) (one-if (matches first′ ε && differs))

for-tree : Tree Nat → Nat → Counts
for-tree t n = shareᴸ (gather (λ δ → (δ , traced n δ t , footprint (recorded n δ t) , snd (peek n [] δ t)) ∷ []) states) λ runs →
  total (gather (λ old → gather (λ new → pair (keys t) old new ∷ []) runs) runs)

all : Counts
all = total (gather (λ t → for-tree t 0 ∷ for-tree t 1 ∷ for-tree t 2 ∷ []) (trees 2))

"""


def count(root: Path) -> list[str]:
    here = counted()
    ensure((len(trees(0)), len(trees(1)), len(trees(2)), len(STATES)) == (3, 21, 885, 9), "the enumeration has another size")
    ensure(here.wrong == 0 and here.lost == 0, f"the footprint's test is wrong: {here}")
    ensure(min(here.gained, *here.weak) > 0, f"the enumeration shows too little: {here}")
    misses, first, successful = here.weak
    numbers = f"counts {here.comparisons} {here.accepted} {here.gained} {here.wrong} {misses} {first}"
    (root / "made" / "Counted.agda").write_text(COUNTING + equation("all", numbers))
    accept(root, "made/Counted.agda")
    return [f"enumerated: {here.comparisons} comparisons, {here.accepted} accepted by the footprint, {here.gained} of them not by all keys, "
            f"{here.wrong} wrong; Agda counts the same",
            f"accepted by a weaker test although the result differs: {misses} without the open keys, {first} from the first answer (Agda too), "
            f"{successful} from the ways to answers (here only)"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger trees with more keys, and states with older entries

@dataclass(frozen=True)
class Sample:
    tree: Tree
    fuel: int
    state: Start
    others: tuple[Start, ...]


def drawn(random_: random.Random) -> Sample:
    def grown(height: int) -> Tree:
        if height == 0 or random_.random() < 0.15:
            return Fail() if random_.random() < 0.3 else Ret(random_.randrange(5))
        return Choice(random_.choice("abcd"), grown(height - 1), grown(height - 1))

    def state() -> Start:
        return tuple((random_.choice("abcd"), random_.random() < 0.5) for _ in range(random_.randrange(5)))
    tree, start = Choice(random_.choice("abcd"), grown(3), grown(3)), state()
    # One that differs in a single key, one with the newest entries only and in another order, and three at random
    key = random_.choice("abcd")
    changed = ((key, not newest(start).get(key, False)), *start)
    shuffled = list(newest(start).items())
    random_.shuffle(shuffled)
    return Sample(tree, random_.randrange(5), start, (changed, tuple(shuffled), state(), state(), state()))


COMPARING: Final = OPTIONS + """

-- Written by agda/ca16c/footprint.py.
module Compared where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay
open import CA16C.Footprint
open import CA16C.Cost

tests : List Need → List Decisions → List Bool
tests xs []       = []
tests xs (ε ∷ εs) = matches xs ε ∷ tests xs εs

"""


def needs_text(needs: tuple[Need, ...]) -> str:
    return agda_list([f"({KEYS[key]} , {'nothing' if answer is None else f'just {str(answer).lower()}'})" for key, answer in needs])


def traces_text(traces: Traces) -> str:
    found, everything = traces
    return f"(outcome {agda_list([f'trace {v} {begun(own)} {spare}' for v, own, spare in found])} {'exhausted' if everything else 'cut'})"


def equations(sample: Sample, given: Run) -> str:
    asked = f"{sample.fuel} {begun(sample.state)} {text(sample.tree)}"
    short, compared = once(given.needs)
    found, _ = given.traces
    keys = sum(isinstance(here, Choice) for _, here in places(sample.tree))
    return (equation(f"recorded {asked}", f"run-of {traces_text(given.traces)} {needs_text(given.needs)}")
            + equation(f"once (footprint (recorded {asked}))", needs_text(short))
            + equation(f"tests (footprint (recorded {asked})) {agda_list([begun(other) for other in sample.others])}",
                       agda_list([str(fits(given.needs, newest(other))).lower() for other in sample.others]))
            + equation(f"costs {asked}", f"costs-of {keys} {given.visited} {len(given.needs)} {len(short)} {compared} {len(found)} "
                                         f"{sum(len(own) for _, own, _ in found)}"))


def shapes(samples: list[Sample]) -> Iterator[tuple[str, int]]:
    """What the brief names must occur, or comparing the samples shows little."""
    runs = [(sample, run(sample.tree, sample.fuel, newest(sample.state))) for sample in samples]
    yield "a decided branch", sum(any(answer is not None for _, answer in r.needs) for _, r in runs)
    yield "an open root with no fuel", sum(s.fuel == 0 and r.needs[0][1] is None for s, r in runs)
    yield "a key met again, answered by the run", sum(r.visited > len(r.needs) for _, r in runs)
    yield "a key asked for again", sum(len(once(r.needs)[0]) < len(r.needs) for _, r in runs)
    yield "an older entry that is shadowed", sum(len({*s.state}) > len(newest(s.state)) for s, _ in runs)
    yield "a branch without an answer that asks", sum(set(r.successful) != set(r.needs) and bool(r.traces[0]) for _, r in runs)
    yield "a state that fits though a key of the tree differs", sum(
        any(fits(r.needs, newest(o)) and any(newest(o).get(k) != newest(s.state).get(k) for k in keys_of(s.tree)) for o in s.others) for s, r in runs)


def compare(root: Path) -> list[str]:
    random_ = random.Random(SEED)
    samples = [drawn(random_) for _ in range(SAMPLES)]
    lines: list[str] = []
    for sample in samples:
        given = run(sample.tree, sample.fuel, newest(sample.state))
        lines.append(equations(sample, given))
        for other in sample.others:
            ensure(not fits(given.needs, newest(other)) or run(sample.tree, sample.fuel, newest(other)).traces == given.traces,
                   f"the account's own test is wrong for {sample} and {other}")
    seen = list(shapes(samples))
    for name, number in seen:
        ensure(number > 0, f"no sample has {name}")
    (root / "made" / "Compared.agda").write_text(COMPARING + "".join(lines))
    accept(root, "made/Compared.agda")
    said = [f"compared: {len(samples)} larger trees, {sum(line.count('refl') for line in lines)} equations"]
    said += [f"  samples with {name}: {number}" for name, number in seen]

    # An account that is wrong in one respect must be refused. The left side fails after asking for `b`, `a` is met again,
    # `d` is decided, and `c` is met at the end of the fuel.
    tree = Choice("a", Choice("b", Fail(), Fail()), Choice("a", Ret(0), Choice("d", Choice("c", Ret(1), Ret(2)), Ret(3))))
    sample = Sample(tree, 1, (("d", False),), ((("b", True), ("d", False)),))
    right = run(tree, 1, newest(sample.state))
    faults = {
        "the keys that were open are left out": replace(right, needs=WEAK["the keys that were open are left out"](right)),
        "a branch without an answer asks for nothing": replace(right, needs=right.successful),
        "the run's own decisions are asked for": replace(right, needs=(right.needs[0], right.needs[1], ("a", True), *right.needs[2:])),
        "a choice at the end of the fuel asks for nothing": replace(right, needs=right.needs[:-1]),
    }
    (root / "made" / "Compared.agda").write_text(COMPARING + equations(sample, right))
    accept(root, "made/Compared.agda")
    for name, wrong in faults.items():
        ensure(wrong != right, f"no fault: {name}")
        (root / "made" / "Compared.agda").write_text(COMPARING + equations(sample, wrong))
        accepted, out = agda(root, "made/Compared.agda")
        ensure(not accepted and "[UnequalTerms]" in out, f"not noticed: {name}: {out}")
        said.append(f"noticed: {name}")
    return said


# ---------------------------------------------------------------------------------------------------------------------
# The modules

def copy(root: Path) -> None:
    shutil.copytree(HERE / "src", root / "src", ignore=shutil.ignore_patterns("_build"))
    shutil.rmtree(root / "src" / "Univalence")
    (root / "src" / "Smoke.agda").unlink()
    for step in ("CA10D", "CA10E", "CA13I", "CA16C"):
        shutil.copytree(HERE / "clients" / step, root / "clients" / step, ignore=shutil.ignore_patterns("_build"))
    shutil.copytree(HERE / "test" / "refused" / "CA16C", root / "refused" / "CA16C")
    (root / "made").mkdir()
    (root / "ca16c.agda-lib").write_text("name: ca16c\ninclude: src clients refused made\nflags: --safe -W error\n")


def roots(root: Path, record: bool) -> list[str]:
    said: list[str] = []
    closure: list[str] = []
    for name in ROOTS:
        accept(root, "--dependency-graph=graph.dot", f"clients/CA16C/{name}.agda")
        graph = (root / "graph.dot").read_text()
        reached = sorted({line.split('"')[1] for line in graph.splitlines() if '[label="' in line})
        ensure(f"CA16C.{name}" in reached, f"the graph of {name} doesn't show {name}")
        ours = [module for module in reached if not module.startswith("Agda.")]
        for module in ours:
            files = [file for part in ("src", "clients") if (file := root / part / (module.replace(".", "/") + ".agda")).exists()]
            ensure(len(files) == 1, f"{name} reaches {module}, which is in {len(files)} files")
            options = [line for line in files[0].read_text().splitlines() if "OPTIONS" in line]
            ensure(options == [OPTIONS], f"{name} reaches {module}, whose options are {options}")
        closure += [f"{name} {module}" for module in reached]
        said.append(f"{name}: accepted, reaches {len(ours)} modules of ours, all --safe --cubical-compatible, "
                    f"and {len(reached) - len(ours)} builtin ones")
    recorded = HERE / "ca16c" / "closure.txt"
    if record:
        recorded.write_text("\n".join(closure) + "\n")
    ensure(recorded.read_text().splitlines() == closure, "a root reaches other modules than closure.txt records")

    files = sorted((root / "refused" / "CA16C").glob("*.agda"))
    ensure(len(files) > 0, "nothing to refuse")
    for file in files:
        lines = file.read_text().splitlines()
        want, why = (next((line.removeprefix(mark) for line in lines if line.startswith(mark)), "") for mark in ("-- expect: ", "-- because: "))
        ensure(bool(want and why), f"{file.name} doesn't say how it is refused")
        accepted, out = agda(root, str(file.relative_to(root)))
        # The accepted twin stands before the refused declaration, so the error must be in the last line.
        ensure(not accepted and f"[{want}]" in out and why in out and f"{file.name}:{len(lines)}." in out,
               f"{file.name} is not refused as it says: {out}")
    said.append(f"refused as expected: {len(files)}")
    return said


def main() -> None:
    arguments = sys.argv[1:] or ["all"]
    if len(arguments) != 1 or arguments[0] not in ("all", "count", "compare", "roots", "record"):
        fail("give nothing, `count`, `compare`, `roots` or `record`")
    asked = arguments[0]

    def isolated(job: Callable[[Path], list[str]]) -> list[str]:
        with tempfile.TemporaryDirectory() as name:
            copy(Path(name))
            return job(Path(name))

    jobs: list[Callable[[Path], list[str]]] = []
    if asked in ("all", "count"):
        jobs.append(count)
    if asked in ("all", "compare"):
        jobs.append(compare)
    if asked in ("all", "roots", "record"):
        jobs.append(lambda root: roots(root, asked == "record"))
    with ThreadPoolExecutor() as pool:
        for lines in pool.map(isolated, jobs):
            print("\n".join(lines), flush=True)
    print("ca16c: passed")


if __name__ == "__main__":
    main()
