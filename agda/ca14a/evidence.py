#!/usr/bin/env python3
"""Step CA14A: its modules from no interface files, and its certificates against an independent account
(doc/reports/REPORT-CA14A.md). Run by hand; the study's check covers agda/clients/CA14A and agda/test/refused/CA14A only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca14a/evidence.py'            everything, the parts at once
    nix-shell agda/toolchain.nix --run 'python3 agda/ca14a/evidence.py compare'    the comparison and its faults
    nix-shell agda/toolchain.nix --run 'python3 agda/ca14a/evidence.py roots'      the modules, what they reach, and the refusals
    nix-shell agda/toolchain.nix --run 'python3 agda/ca14a/evidence.py record'     as `roots`, but write agda/ca14a/closure.txt

The account knows no layers and no resuming. It lists every path of a tree with its end, and cuts the list by the number
of new decisions. A subtree that waits is a group of paths with one beginning, and is harmless when none of them returns a
value. Agda decides the same with `harmless?`, and goes on from the cut. Half of the random trees, and the prices, are
those of agda/ca11e/prices.py. The other half fail more often. Works on copies without the Cubical library. Needs `agda` of the study's pin on the PATH.
"""
import random
import shutil
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import groupby
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE / "ca11e"))
from prices import (OPTIONS, Choice, Fail, Path_, Ret, Start, Tree, account, accept, agda, agda_list, begun, consistent,  # noqa: E402
                    ensure, equation, fail, fresh, leaves, sampled, shapes, text)

ROOTS: Final = ("Harmless", "Stable", "Bound", "Cheap", "Controls")
SEED: Final = 14
TREES: Final = 60


# ---------------------------------------------------------------------------------------------------------------------
# The independent account

def entrance(path: Path_, start: Start, fuel: int) -> Path_:
    """The beginning of a path that is too dear, up to and with its new decision number fuel + 1."""
    return next(path[:length] for length in range(len(path) + 1) if fresh(path[:length], start) == fuel + 1)


@dataclass(frozen=True)
class Cut:
    verdicts: tuple[bool, ...]           # for each subtree that waits, from the left: it holds no success
    new: tuple[tuple[int, int], ...]     # the successes still to come, with their extra units, the cheapest first
    left: int                            # the units that would end the search, or 0

    @property
    def harmless(self) -> bool:
        return all(self.verdicts)

    def after(self, g: int) -> tuple[int, ...]:
        return tuple(value for value, extra in self.new if extra <= g)


def cut(tree: Tree, start: Start, fuel: int) -> Cut:
    dear = [(path, leaf) for path, leaf in leaves(tree) if consistent(path, start) and fresh(path, start) > fuel]
    groups = groupby(dear, key=lambda found: entrance(found[0], start, fuel))
    new = [(leaf.value, fresh(path, start) - fuel - 1) for path, leaf in dear if isinstance(leaf, Ret)]
    return Cut(tuple(not any(isinstance(leaf, Ret) for _, leaf in group) for _, group in groups),
               tuple(sorted(new, key=lambda success: success[1])),
               max((fresh(path, start) - fuel - 1 for path, _ in dear), default=0))


HEAD: Final = OPTIONS + """

-- Written by agda/ca14a/evidence.py.
module Compared where

open import Kics.Base
open import Kics.Bag using (Dec; yes; no)
open import Kics.Runtime
open import CA12A.Layers
open import CA14A.Harmless
open import CA14A.Stable using (Left)
open import CA14A.Bound using (bound; harmless?)

holds : {A : Set} → Dec A → Bool
holds (yes _) = true
holds (no _)  = false

one-by-one : Layer Nat → List Bool
one-by-one []      = []
one-by-one (p ∷ F) = holds (harmless? (p ∷ [])) ∷ one-by-one F

numbers : Tree Nat → Tree Nat       -- says which type a tree that only fails has
numbers t = t

"""


def bools(given: tuple[bool, ...]) -> str:
    return agda_list([str(one).lower() for one in given])


def compared(tree: Tree, start: Start) -> list[str]:
    lines: list[str] = []
    for fuel in range(account(tree, start).need + 1):
        given = cut(tree, start, fuel)
        left = f"(Left {fuel} {begun(start)} (numbers {text(tree)}))"
        lines += [equation(f"one-by-one {left}", bools(given.verdicts)),
                  equation(f"holds (harmless? {left})", str(given.harmless).lower()),
                  equation(f"bound {left}", str(given.left))]
        lines += [equation(f"found (layers {g} {left})", agda_list([str(v) for v in given.after(g)])) for g in range(given.left + 1)]
    return lines


# Three rules that a client might use in place of the certificate. Each is wrong.

def nothing_unseen(tree: Tree, start: Start, fuel: int) -> bool:
    """The values to come are all in the list already."""
    seen = {value for value, cost in account(tree, start).occurrences if cost <= fuel}
    return {value for value, _ in cut(tree, start, fuel).new} <= seen


def one_quiet_unit(tree: Tree, start: Start, fuel: int) -> bool:
    return not cut(tree, start, fuel).after(0)


def forgetful(tree: Tree, start: Start, fuel: int) -> tuple[bool, ...]:
    """For each subtree that waits: it holds no success from NO decisions."""
    def below(tree: Tree, path: Path_) -> Tree:
        for _, side in path:
            ensure(isinstance(tree, Choice), "a path leaves the tree")
            if isinstance(tree, Choice):
                tree = tree.right if side else tree.left
        return tree
    entrances = dict.fromkeys(entrance(path, start, fuel) for path, _ in leaves(tree) if consistent(path, start) and fresh(path, start) > fuel)
    return tuple(not account(below(tree, path), ()).occurrences for path in entrances)


def failing(random_: random.Random, depth: int) -> Tree:
    if depth == 0 or random_.random() < 0.15:
        return Ret(random_.randrange(3)) if random_.random() < 0.25 else Fail()
    return Choice(random_.choice("abcd"), failing(random_, depth - 1), failing(random_, depth - 1))


def mostly_failing() -> list[tuple[Tree, Start]]:
    """CA11E's trees seldom have a cut that hides failures only."""
    random_ = random.Random(SEED)
    return [(failing(random_, 4), ()) for _ in range(TREES)]


# ---------------------------------------------------------------------------------------------------------------------
# Running Agda

def copy(root: Path) -> None:
    shutil.copytree(HERE / "src", root / "src", ignore=shutil.ignore_patterns("_build"))
    shutil.rmtree(root / "src" / "Univalence")
    (root / "src" / "Smoke.agda").unlink()
    for step in ("CA9B", "CA9C", "CA10B", "CA10E", "CA10G", "CA11E", "CA12A", "CA12B", "CA14A"):
        shutil.copytree(HERE / "clients" / step, root / "clients" / step, ignore=shutil.ignore_patterns("_build"))
    shutil.copytree(HERE / "test" / "refused" / "CA14A", root / "refused" / "CA14A")
    (root / "made").mkdir()
    (root / "ca14a.agda-lib").write_text("name: ca14a\ninclude: src clients refused made\nflags: --safe -W error\n")


def compare(root: Path) -> list[str]:
    samples = [*sampled(), *mostly_failing()]
    said = [f"samples: {len(samples)} trees; {shapes(samples)}"]
    cuts = [(tree, start, fuel) for tree, start in samples for fuel in range(account(tree, start).need)]
    harmless = sum(cut(*one).harmless for one in cuts)
    mixed = sum(len(set(cut(*one).verdicts)) == 2 for one in cuts)
    said.append(f"cuts: {len(cuts)}, of which {harmless} hide failures only; in {mixed} more, only some of the waiting subtrees are harmless")
    ensure(0 < harmless < len(cuts) and mixed > 0, "the samples show one kind of cut only")
    made = [line for tree, start in samples for line in compared(tree, start)]
    (root / "made" / "Compared.agda").write_text(HEAD + "".join(made))
    accept(root, "made/Compared.agda")
    said.append(f"computed: {len(made)} equations")

    twin: Tree = Choice("a", Ret(7), Choice("b", Ret(7), Fail()))
    later: Tree = Choice("a", Ret(7), Choice("b", Choice("c", Fail(), Ret(8)), Fail()))
    again: Tree = Choice("a", Choice("a", Fail(), Ret(5)), Fail())
    rules: dict[str, tuple[Callable[[Tree, Start, int], bool], Tree, int]] = {
        "no new value is to come": (nothing_unseen, twin, 1), "the next unit brings nothing": (one_quiet_unit, later, 1),
        "the decisions on the way in are forgotten": (lambda *one: all(forgetful(*one)), again, 0)}
    for name, (rule, tree, fuel) in rules.items():
        wrong = sum(rule(*one) != cut(*one).harmless for one in cuts)
        claimed = rule(tree, (), fuel)
        ensure(claimed != cut(tree, (), fuel).harmless, f"the rule is right here: {name}")
        (root / "made" / "Compared.agda").write_text(HEAD + equation(f"holds (harmless? (Left {fuel} [] {text(tree)}))", str(claimed).lower()))
        accepted, out = agda(root, "made/Compared.agda")
        ensure(not accepted and "[UnequalTerms]" in out, f"not noticed, or refused for another reason: {name}: {out}")
        said.append(f"noticed, and wrong at {wrong} of the cuts: {name}")
    unlike = sum(mine != theirs for one in cuts for mine, theirs in zip(cut(*one).verdicts, forgetful(*one), strict=True))
    ensure(unlike > 0, "no sample shows that the decisions matter")
    said.append(f"forgetting the decisions misjudges {unlike} of the {sum(len(cut(*one).verdicts) for one in cuts)} waiting subtrees")
    return said


def roots(root: Path, record: bool) -> list[str]:
    said: list[str] = []
    closure: list[str] = []
    for name in ROOTS:
        accept(root, "--dependency-graph=graph.dot", f"clients/CA14A/{name}.agda")
        reached = sorted({line.split('"')[1] for line in (root / "graph.dot").read_text().splitlines() if '[label="' in line})
        ensure(f"CA14A.{name}" in reached, f"the graph of {name} doesn't show {name}")
        ours = [module for module in reached if not module.startswith("Agda.")]
        for module in ours:
            files = [file for part in ("src", "clients") if (file := root / part / (module.replace(".", "/") + ".agda")).exists()]
            ensure(len(files) == 1, f"{name} reaches {module}, which is in {len(files)} files")
            options = [line for line in files[0].read_text().splitlines() if "OPTIONS" in line]
            ensure(options == [OPTIONS], f"{name} reaches {module}, whose options are {options}")
        ensure("Agda.Builtin.Strict" not in reached, f"{name} reaches Agda.Builtin.Strict")
        closure += [f"{name} {module}" for module in reached]
        said.append(f"{name}: accepted, reaches {len(ours)} modules of ours, all --safe --cubical-compatible, "
                    f"and {len(reached) - len(ours)} builtin ones")
    recorded = HERE / "ca14a" / "closure.txt"
    if record:
        recorded.write_text("\n".join(closure) + "\n")
    ensure(recorded.read_text().splitlines() == closure, "a root reaches other modules than closure.txt records")

    files = sorted((root / "refused" / "CA14A").glob("*.agda"))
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
    print("ca14a: passed")


if __name__ == "__main__":
    main()
