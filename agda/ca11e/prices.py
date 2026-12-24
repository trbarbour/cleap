#!/usr/bin/env python3
"""Step CA11E: its modules from no interface files, and its prices against an independent account
(doc/reports/REPORT-CA11E.md). Run by hand; the study's check covers agda/clients/CA11E and agda/test/refused/CA11E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca11e/prices.py'            everything, the two halves at once
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11e/prices.py compare'    the comparison and its faults, without the source link
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11e/prices.py roots'      the modules, what they reach, the refusals, the formula
    nix-shell agda/toolchain.nix --run 'python3 agda/ca11e/prices.py record'     as `roots`, but write agda/ca11e/closure.txt

`compare` draws small trees at random from a fixed seed, with keys that are met again, failures and decisions made before
the search. For each it lists the occurrences with their prices, the least fuel for the whole tree, and the result of both
searches at every fuel. It does the same for CA10F's triangle, whose draws it follows itself. Agda must compute the same.
Works on copies without the Cubical library. Needs `agda` of the study's pin on the PATH.
"""
import random
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
ROOTS: Final = ("Price", "Controls", "Source", "Triangle")
OPTIONS: Final = "{-# OPTIONS --safe --cubical-compatible #-}"
SEED: Final = 11
TREES: Final = 60                 # random trees
LARGEST: Final = 10               # the triangles that Agda computes: 0 to this
FORMULA: Final = 60               # and those for which only the count's formula is compared, here


def fail(message: str) -> NoReturn:
    raise SystemExit(f"ca11e: {message}")


def ensure(holds: bool, message: str) -> None:
    if not holds:
        fail(message)


# ---------------------------------------------------------------------------------------------------------------------
# The independent account. An occurrence is a path; its price is the number of DIFFERENT keys on it that weren't decided
# at the start. This looks at the whole path at once, and not at what is decided at each step as Agda's `price` does.

@dataclass(frozen=True)
class Ret:
    value: int


@dataclass(frozen=True)
class Fail:
    pass


@dataclass(frozen=True)
class Choice:
    key: str
    left: "Tree"
    right: "Tree"


Tree = Ret | Fail | Choice
Path_ = tuple[tuple[str, bool], ...]
Value = int | tuple[int, int]
Start = tuple[tuple[str, bool], ...]


def leaves(tree: Tree, path: Path_ = ()) -> Iterator[tuple[Path_, Ret | Fail]]:
    match tree:
        case Choice(key, left, right):
            yield from leaves(left, (*path, (key, False)))
            yield from leaves(right, (*path, (key, True)))
        case leaf:
            yield path, leaf


def consistent(path: Path_, start: Start) -> bool:
    return len({key for key, _ in (*path, *start)}) == len({*path, *start})


def fresh(path: Path_, start: Start) -> int:
    return len({key for key, _ in path} - {key for key, _ in start})


@dataclass(frozen=True)
class Account:
    occurrences: tuple[tuple[Value, int], ...]      # each value with its price, from the left
    need: int                                       # the least fuel for the whole tree

    def result(self, fuel: int, rightmost: bool) -> str:
        order = reversed(self.occurrences) if rightmost else self.occurrences
        return f"outcome {agda_list([value(v) for v, cost in order if cost <= fuel])} {'exhausted' if self.need <= fuel else 'cut'}"


def account(tree: Tree, start: Start) -> Account:
    open_leaves = [(path, leaf) for path, leaf in leaves(tree) if consistent(path, start)]
    return Account(tuple((leaf.value, fresh(path, start)) for path, leaf in open_leaves if isinstance(leaf, Ret)),
                   max(fresh(path, start) for path, _ in open_leaves))


def draws(m: int) -> Iterator[tuple[int, int]]:
    """The source program `upTo m`: m, or else a draw from m - 1. With the number of choices made."""
    made = 0
    for x in range(m, 0, -1):
        made += 1
        yield x, made
    yield 0, made


def pairs(n: int) -> list[tuple[tuple[int, int], int]]:
    return [((x, y), first + second) for x, first in draws(n) for y, second in draws(x)]


def triangle(n: int) -> Account:
    found = pairs(n)
    return Account(tuple(found), max(cost for _, cost in found))      # no branch of this tree fails


# ---------------------------------------------------------------------------------------------------------------------
# As Agda text

KEYS: Final = {"a": "[]", "b": "(false ∷ [])", "c": "(true ∷ [])", "d": "(false ∷ true ∷ [])"}


def agda_list(items: list[str]) -> str:
    return f"({' ∷ '.join([*items, '[]'])})"


def value(v: Value) -> str:
    return str(v) if isinstance(v, int) else f"({v[0]} , {v[1]})"


def text(tree: Tree) -> str:
    match tree:
        case Ret(v):
            return f"(ret {v})"
        case Fail():
            return "fail"
        case Choice(key, left, right):
            return f"(choice {KEYS[key]} {text(left)} {text(right)})"


def begun(start: Start) -> str:
    return agda_list([f"({KEYS[key]} , {str(side).lower()})" for key, side in start])


HEAD: Final = OPTIONS + """

-- Written by agda/ca11e/prices.py.
module Compared where

open import Kics.Base
open import Kics.Runtime
open import CA10B.Provider using (searchᴿ)
open import CA10E.Fuel using (need)
open import CA10F.Workload using (tree; full)
open import CA11E.Price using (price)

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

-- Every derivation, from the left.
ways  : {A : Set} (δ : Decisions) (t : Tree A) → List (Σ A (Derivation δ t))
waysC : {A : Set} (d : Maybe Bool) (δ : Decisions) (i : ID) (l r : Tree A) → List (Σ A (DerivationC d δ i l r))
ways δ (ret a)        = (a , refl) ∷ []
ways δ (choice i l r) = waysC (decided i δ) δ i l r
ways δ fail           = []
waysC (just false) δ i l r = ways δ l
waysC (just true)  δ i l r = ways δ r
waysC nothing      δ i l r = map (λ { (v , d) → v , inl d }) (ways ((i , false) ∷ δ) l)
                           ++ map (λ { (v , d) → v , inr d }) (ways ((i , true) ∷ δ) r)

prices : {A : Set} (δ : Decisions) (t : Tree A) → List (A × Nat)
prices δ t = map (λ { (v , d) → v , price δ t d }) (ways δ t)

numbers : Tree Nat → Tree Nat       -- says which type a tree that only fails has
numbers t = t
"""

FORMULA_HEAD: Final = OPTIONS + """

-- Written by agda/ca11e/prices.py.
module Formula where

open import Kics.Base
open import CA11E.Triangle using (priced-at; lower; same?; tree-need)
"""


def equation(left: str, right: str) -> str:
    return f"_ : {left} ≡ {right}\n_ = refl\n"


def compared(start: str, tree: str, given: Account) -> str:
    lines = [equation(f"prices {start} {tree}", agda_list([f"({value(v)} , {cost})" for v, cost in given.occurrences])),
             equation(f"need {start} {tree}", str(given.need))]
    for fuel in range(given.need + 2):
        lines += [equation(f"{search} {fuel} {start} {tree}", given.result(fuel, rightmost))
                  for search, rightmost in (("search", False), ("searchᴿ", True))]
    return "".join(lines)


# ---------------------------------------------------------------------------------------------------------------------
# The samples

def grown(random_: random.Random, depth: int) -> Tree:
    if depth == 0 or random_.random() < 0.15:
        return Fail() if random_.random() < 0.3 else Ret(random_.randrange(3))
    return Choice(random_.choice("abcd"), grown(random_, depth - 1), grown(random_, depth - 1))


def sampled() -> list[tuple[Tree, Start]]:
    random_ = random.Random(SEED)
    found: list[tuple[Tree, Start]] = []
    for _ in range(TREES):
        keys = random_.sample("abcd", random_.choice((0, 0, 1, 2)))
        found.append((grown(random_, 4), tuple((key, random_.random() < 0.5) for key in keys)))
    return found


def shapes(samples: list[tuple[Tree, Start]]) -> str:
    """The samples must contain what the brief names, or comparing them shows little."""
    def repeated(tree: Tree, start: Start) -> bool:
        return any(len(path) > fresh(path, start) for path, leaf in leaves(tree) if consistent(path, start) and isinstance(leaf, Ret))

    def unequal(tree: Tree, start: Start) -> bool:
        occurrences = set(account(tree, start).occurrences)
        return len({v for v, _ in occurrences}) < len(occurrences)

    def failing(tree: Tree, start: Start) -> bool:
        return not account(tree, start).occurrences and account(tree, start).need > 0

    def complete_but_cut(tree: Tree, start: Start) -> bool:
        given = account(tree, start)
        return bool(given.occurrences) and max(cost for _, cost in given.occurrences) < given.need

    kinds: dict[str, Callable[[Tree, Start], bool]] = {
        "a key met again or decided before": repeated, "equal values at unequal prices": unequal,
        "no success and a choice": failing, "every success before the end": complete_but_cut}
    counts = {name: sum(holds(*sample) for sample in samples) for name, holds in kinds.items()}
    for name, count in counts.items():
        ensure(count > 0, f"no sample has {name}")
    return "; ".join(f"{name}: {count}" for name, count in counts.items())


# ---------------------------------------------------------------------------------------------------------------------
# Running Agda

def copy(root: Path) -> None:
    shutil.copytree(HERE / "src", root / "src", ignore=shutil.ignore_patterns("_build"))
    shutil.rmtree(root / "src" / "Univalence")
    (root / "src" / "Smoke.agda").unlink()
    for step in ("CA10B", "CA10E", "CA10F", "CA11E"):
        shutil.copytree(HERE / "clients" / step, root / "clients" / step, ignore=shutil.ignore_patterns("_build"))
    shutil.copytree(HERE / "test" / "refused" / "CA11E", root / "refused" / "CA11E")
    (root / "made").mkdir()
    (root / "ca11e.agda-lib").write_text("name: ca11e\ninclude: src clients refused made\nflags: --safe -W error\n")


def agda(root: Path, *arguments: str) -> tuple[bool, str]:
    done = subprocess.run(["agda", *arguments], cwd=root, capture_output=True, text=True)
    return done.returncode == 0, done.stdout + done.stderr


def accept(root: Path, *arguments: str) -> None:
    accepted, said = agda(root, *arguments)
    ensure(accepted, f"{arguments[-1]} is not accepted: {said[-3000:]}")


def formulas() -> str:
    """In Python alone: this account of the triangle against CA10F's and against the count."""
    sys.path.insert(0, str(HERE / "ca10f"))
    sys.dont_write_bytecode = True
    from run import priced       # CA10F's enumerator: a grid filtered by inequalities
    cases = 0
    for n in range(FORMULA + 1):
        given = pairs(n)
        ensure(given == priced("t", n), f"the draws and the inequalities differ at {n}")
        for fuel in range(n + 3):
            count = sum(cost <= fuel for _, cost in given)
            want = fuel * (fuel - 1) // 2 + (fuel == n) if fuel <= n else (n + 1) * (n + 2) // 2
            ensure(count == want, f"{count} pairs for {n} at {fuel}, and the formula says {want}")
            cases += 1
    return f"formula: {cases} pairs of a number up to {FORMULA} and a fuel, with CA10F's enumerator"


def compare(root: Path) -> list[str]:
    said = [formulas()]
    samples = sampled()
    said.append(f"samples: {len(samples)} trees; {shapes(samples)}")
    trees = [compared(begun(start), f"(numbers {text(tree)})", account(tree, start)) for tree, start in samples]
    triangles = [compared("[]", f"(tree full {n})", triangle(n)) for n in range(LARGEST + 1)]
    made = "".join((*trees, *triangles))
    (root / "made" / "Compared.agda").write_text(HEAD + made)
    accept(root, "made/Compared.agda")
    said.append(f"computed: {made.count('refl')} equations, for the samples and the triangles up to {LARGEST}")

    # An account that is wrong in one respect must be refused, or the comparison shows nothing.
    again = Choice("a", Choice("a", Ret(0), Ret(1)), Ret(2))
    rest = Choice("a", Ret(7), Choice("b", Fail(), Fail()))
    zero = Account(tuple((v, cost + (v == (0, 0))) for v, cost in triangle(3).occurrences), triangle(3).need)
    wrong = {
        "a key met again is paid twice": ("[]", text(again), Account(((0, 2), (2, 1)), 1)),
        "(0 , 0) is priced like the other pairs with 0": ("[]", "(tree full 3)", zero),
        "exhausted once every success is there": ("[]", text(rest), Account(((7, 1),), 1)),
    }
    for name, (start, tree, given) in wrong.items():
        lines = [line for line in compared(start, tree, given).split("_ : ") if line]
        refused = 0
        for line in lines:
            (root / "made" / "Compared.agda").write_text(HEAD + "_ : " + line)
            accepted, out = agda(root, "made/Compared.agda")
            ensure(accepted or "[UnequalTerms]" in out, f"refused for another reason: {out}")
            refused += not accepted
        ensure(refused > 0, f"not noticed: {name}")
        said.append(f"noticed, by {refused} of {len(lines)} equations: {name}")
    return said


def by_cases(root: Path) -> str:
    """The price by cases, the count and the tree's need, as Triangle defines them, on numbers."""
    cases = [equation(f"priced-at {n} {x} {y}", str(cost)) for n in range(LARGEST + 1) for (x, y), cost in pairs(n)]
    cases += [equation(f"lower {f} + same? {f} {n}", str(sum(cost <= f for _, cost in triangle(n).occurrences)))
              for n in range(LARGEST + 1) for f in range(n + 1)]
    cases += [equation(f"tree-need {n}", str(triangle(n).need)) for n in range(LARGEST + 1)]
    (root / "made" / "Formula.agda").write_text(FORMULA_HEAD + "".join(cases))
    accept(root, "made/Formula.agda")
    return f"cases: {len(cases)} equations for the price by cases, the count and the tree's need"


def roots(root: Path, record: bool) -> list[str]:
    said: list[str] = []
    closure: list[str] = []
    for name in ROOTS:
        accept(root, "--dependency-graph=graph.dot", f"clients/CA11E/{name}.agda")
        graph = (root / "graph.dot").read_text()
        reached = sorted({line.split('"')[1] for line in graph.splitlines() if '[label="' in line})
        ensure(f"CA11E.{name}" in reached, f"the graph of {name} doesn't show {name}")
        ours = [module for module in reached if not module.startswith("Agda.")]
        for module in ours:
            files = [file for part in ("src", "clients") if (file := root / part / (module.replace(".", "/") + ".agda")).exists()]
            ensure(len(files) == 1, f"{name} reaches {module}, which is in {len(files)} files")
            options = [line for line in files[0].read_text().splitlines() if "OPTIONS" in line]
            ensure(options == [OPTIONS], f"{name} reaches {module}, whose options are {options}")
        closure += [f"{name} {module}" for module in reached]
        said.append(f"{name}: accepted, reaches {len(ours)} modules of ours, all --safe --cubical-compatible, "
                    f"and {len(reached) - len(ours)} builtin ones")
    recorded = HERE / "ca11e" / "closure.txt"
    if record:
        recorded.write_text("\n".join(closure) + "\n")
    ensure(recorded.read_text().splitlines() == closure, "a root reaches other modules than closure.txt records")

    files = sorted((root / "refused" / "CA11E").glob("*.agda"))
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
    said.append(by_cases(root))
    return said


def main() -> None:
    arguments = sys.argv[1:] or ["all"]
    if len(arguments) != 1 or arguments[0] not in ("all", "compare", "roots", "record"):
        fail("give nothing, `compare`, `roots` or `record`")
    asked = arguments[0]

    def isolated(job: Callable[[Path], list[str]]) -> list[str]:
        with tempfile.TemporaryDirectory() as name:
            copy(Path(name))
            return job(Path(name))

    jobs: list[Callable[[Path], list[str]]] = []
    if asked in ("all", "compare"):
        jobs.append(compare)
    if asked != "compare":
        jobs.append(lambda root: roots(root, asked == "record"))
    with ThreadPoolExecutor() as pool:
        for lines in pool.map(isolated, jobs):
            print("\n".join(lines), flush=True)
    print("ca11e: passed")


if __name__ == "__main__":
    main()
