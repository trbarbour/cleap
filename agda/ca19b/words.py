#!/usr/bin/env python3
"""Step CA19B: its modules from no interface files, and its searches against lists of whole words
(doc/reports/REPORT-CA19B.md). Run by hand; the study's check covers agda/clients/CA19B and agda/test/refused/CA19B only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca19b/words.py'            everything, the parts at once
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19b/words.py compare'    the comparisons and the wrong accounts
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19b/words.py mutants'    the modules with a wrong definition
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19b/words.py roots'      the modules, what they reach, the refusals
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19b/words.py record'     as `roots`, but write agda/ca19b/closure.txt

The account here has no tree, no search and no store. It lists the words of all paths, keeps those that agree with the
earlier decisions and give equal keys equal bits, and charges a word its different open keys. Agda runs
`Kics.Runtime.search` and the store's account and must give the same words, order and status. First on every case of the
review's finite comparison, then on random plans with more conditionals, guards and failures.
Works on copies without the Cubical library. Needs `agda` of the study's pin on the PATH.
"""
import random
import shutil
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Final

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path[:0] = [str(HERE / "ca11e"), str(HERE / "ca18d")]
from draws import Atom, Guards, Key, Row, State, Term, Word, agrees, bit, decided, guards_text, keeps, key_text, passes, state_text, word_text  # noqa: E402
from prices import OPTIONS, agda, agda_list, equation  # noqa: E402

ROOTS: Final = ("Told", "Plan", "Exact", "Words", "Table", "Controls")
SEED: Final = 19
SAMPLES: Final = 40


def ensure(holds: bool, message: str) -> None:
    if not holds:
        raise SystemExit(f"ca19b: {message}")


def accept(root: Path, *arguments: str) -> None:
    accepted, said = agda(root, *arguments)
    ensure(accepted, f"{arguments[-1]} is not accepted: {said[-3000:]}")


# ---------------------------------------------------------------------------------------------------------------------
# The account

@dataclass(frozen=True)
class Block:
    word: Word
    guards: Guards


@dataclass(frozen=True)
class Split:
    key: Key
    early: "Plan"
    late: "Plan"


Plan = Block | Split


@dataclass(frozen=True)
class Branch:
    route: State                                         # the first split first
    block: Block


def branches(plan: Plan, route: State = ()) -> list[Branch]:
    if isinstance(plan, Block):
        return [Branch(route, plan)]
    return branches(plan.early, (*route, (plan.key, False))) + branches(plan.late, (*route, (plan.key, True)))


@dataclass(frozen=True)
class Path_:
    """One word that is consistent, whether its guards hold or not."""
    branch: int
    bits: Row
    price: int
    succeeds: bool


def words(plan: Plan, state: State) -> list[Path_]:
    found = []
    for number, branch in enumerate(branches(plan)):
        keys = (*(key for key, _ in branch.route), *branch.block.word)
        for row in product((False, True), repeat=len(branch.block.word)):
            bits = (*(b for _, b in branch.route), *row)
            if keeps(bits, keys, state) and agrees(bits, keys):
                found.append(Path_(number, bits, len({*keys} - {*decided(state)}), passes(row, branch.block.guards)))
    return found


@dataclass(frozen=True)
class Result:
    answers: tuple[Row, ...]
    stopped: tuple[int, ...]                             # the numbers of the branches that stopped


def result(plan: Plan, state: State, fuel: int) -> Result:
    all_words = words(plan, state)
    return Result(tuple(w.bits for w in all_words if w.succeeds and w.price <= fuel),
                  tuple(sorted({w.branch for w in all_words if w.price > fuel})))


# ---------------------------------------------------------------------------------------------------------------------
# The same in Agda's notation

def bits_text(bits: Row) -> str:
    return agda_list([bit(b) for b in bits])


def plan_text(plan: Plan, route: Row = ()) -> str:
    """Each path returns its word."""
    if isinstance(plan, Split):
        return f"split {key_text(plan.key)} ({plan_text(plan.early, (*route, False))}) ({plan_text(plan.late, (*route, True))})"
    size = len(plan.word)
    row = "".join(f"fst ({'snd (' * k}ρ{')' * k}) ∷ " for k in range(size)) + "[]"
    return f"block {size} {word_text(plan.word)} {guards_text(plan.guards)} λ ρ → {''.join(f'{bit(b)} ∷ ' for b in route)}{row}"


def outcome_text(answers: tuple[Row, ...], cut: bool) -> str:
    return f"outcome {agda_list([bits_text(bits) for bits in answers])} {'cut' if cut else 'exhausted'}"


HEAD: Final = OPTIONS + """

-- Written by agda/ca19b/words.py.
module %s where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Project using (size)
open import CA19B.Plan
open import CA19B.Words
open import CA19B.Table

"""


def compared(name: str, state: State, fuel: int, given: Result) -> str:
    here = f"{fuel} {state_text(state)}"
    outcome = outcome_text(given.answers, bool(given.stopped))
    return (equation(f"search {here} (tree {name})", outcome) + equation(f"from-store {here} {name}", outcome)
            + equation(f"size (stopped {here} {name})", str(len(given.stopped))))


# ---------------------------------------------------------------------------------------------------------------------
# The review's comparison, every case (doc/REVIEW-AGDA-THROUGH-652.md, "The first conditional draw")

THREE: Final[tuple[Key, ...]] = ((False,), (True,), (False, False))


def conditional(x: Key, y: Key) -> Plan:
    return Split(x, Block((), ()), Block((y,), ()))


def comparison(root: Path) -> list[str]:
    cases = both = early = 0
    text = HEAD % "Comparison"
    for number, (x, y) in enumerate(product(THREE, repeat=2)):
        plan, name = conditional(x, y), f"plan{number}"
        text += f"{name} : Plan (List Bool)\n{name} = {plan_text(plan)}\n"
        for bits, fuel in product(product((None, False, True), repeat=3), range(3)):
            state = tuple((key, b) for key, b in zip(THREE, bits, strict=True) if b is not None)
            given = result(plan, state, fuel)
            text += compared(name, state, fuel, given)
            cases += 1
            both += bool(given.answers and given.stopped)
            if (False,) in given.answers and y != x and y not in decided(state):
                early += 1
                # The early path has two completions here, so a free second bit would return it twice.
                text += equation(f"size (completions 2 {word_text((x, y))} {state_text(state)} (({key_text(x)} , false) ∷ []))", "2")
    ensure((cases, both, early) == (729, 18, 90), f"other figures than the review's: {(cases, both, early)}")
    (root / "made" / "Comparison.agda").write_text(text)
    accept(root, "made/Comparison.agda")
    return [f"the review's comparison: {cases} cases, {both} with an answer beside a cut, {early} with the early answer and another open second key, no disagreement"]


# ---------------------------------------------------------------------------------------------------------------------
# Random plans

@dataclass(frozen=True)
class Sample:
    plan: Plan
    state: State


def drawn(random_: random.Random) -> Sample:
    pool: list[Key] = [key for length in range(3) for key in product((False, True), repeat=length)]
    few = random_.sample(pool, 3)

    def term(size: int) -> Term:
        return random_.randrange(size) if size and random_.random() < 0.85 else random_.random() < 0.5

    def plan(depth: int) -> Plan:
        if depth and random_.random() < 0.8:
            return Split(random_.choice(few), plan(depth - 1), plan(depth - 1))
        size = random_.randrange(3)
        return Block(tuple(random_.choice(few) for _ in range(size)),
                     tuple(Atom(term(size), term(size), random_.random() < 0.5) for _ in range(random_.choice((0, 0, 1, 1, 2)))))
    return Sample(plan(3), tuple((random_.choice(pool), random_.random() < 0.5) for _ in range(random_.randrange(3))))


def sampled(root: Path) -> list[str]:
    random_ = random.Random(SEED)
    samples = [drawn(random_) for _ in range(SAMPLES)]

    def results(s: Sample) -> list[Result]:
        return [result(s.plan, s.state, fuel) for fuel in range(5)]
    shapes: dict[str, Callable[[Sample], bool]] = {
        "two conditionals or more on one path": lambda s: any(len(b.route) > 1 for b in branches(s.plan)),
        "a branch that can't be entered": lambda s: len({w.branch for w in words(s.plan, s.state)}) < len(branches(s.plan)),
        "an answer beside a cut": lambda s: any(r.answers and r.stopped for r in results(s)),
        "a cut without any successful word": lambda s: any(r.stopped for r in results(s)) and not any(w.succeeds for w in words(s.plan, s.state)),
        "a cut that only failing branches make": lambda s: any(r.stopped and not any(w.succeeds and w.branch in r.stopped for w in words(s.plan, s.state)) for r in results(s)),
        "branches of different prices": lambda s: len({w.price for w in words(s.plan, s.state)}) > 1,
    }
    numbers = {name: sum(map(has, samples)) for name, has in shapes.items()}
    for name, number in numbers.items():
        ensure(number > 0, f"no sample has {name}")
    text = HEAD % "Compared"
    for number, sample in enumerate(samples):
        text += f"plan{number} : Plan (List Bool)\nplan{number} = {plan_text(sample.plan)}\n"
        text += "".join(compared(f"plan{number}", sample.state, fuel, given) for fuel, given in enumerate(results(sample)))
    (root / "made" / "Compared.agda").write_text(text)
    accept(root, "made/Compared.agda")
    return [f"compared: {len(samples)} random plans, {text.count('refl')} equations", *(f"  plans with {name}: {number}" for name, number in numbers.items())]


def faults(root: Path) -> list[str]:
    """An account that is wrong in one respect must be refused."""
    x, y, z = THREE
    never: Guards = (Atom(0, True, True), Atom(0, False, True))
    fails = Split(x, Block((), ()), Block((y,), never))
    nested = Split(x, Block((), ()), Split(y, Block((), ()), Block((z,), ())))
    plain = conditional(x, y)
    alike = conditional(x, x)

    def changed(plan: Plan, state: State, fuel: int, change: Callable[[list[Path_]], list[Path_]]) -> Result:
        kept = change(words(plan, state))
        return Result(tuple(w.bits for w in kept if w.succeeds and w.price <= fuel), tuple(sorted({w.branch for w in kept if w.price > fuel})))

    cases: dict[str, tuple[Plan, State, int, Result]] = {
        "a free bit after the early answer": (plain, (), 2, changed(plain, (), 2, lambda ws: [ws[0], *ws])),
        "every word costs what the longest does": (plain, (), 1, Result((), (0, 1))),
        "only successful words can stop": (fails, (), 1, changed(fails, (), 1, lambda ws: [w for w in ws if w.succeeds])),
        "a branch against a decision can stop": (plain, ((x, False),), 0, Result(((False,),), (1,))),
        "the second key is always another one": (alike, (), 2, result(plain, (), 2)),
        "a conditional is charged once for a path": (nested, (), 2, result(nested, (), 3)),
        "the late branch comes first": (plain, (), 2, changed(plain, (), 2, lambda ws: ws[1:] + ws[:1])),
    }
    said = []
    for name, (plan, state, fuel, wrong) in cases.items():
        right = result(plan, state, fuel)
        ensure(wrong != right, f"no fault: {name}")
        for given in (right, wrong):
            (root / "made" / "Fault.agda").write_text(HEAD % "Fault" + f"plan : Plan (List Bool)\nplan = {plan_text(plan)}\n" + compared("plan", state, fuel, given))
            accepted, out = agda(root, "made/Fault.agda")
            ensure(accepted == (given == right) and (accepted or "[UnequalTerms]" in out), f"not as expected: {name}: {out}")
        said.append(f"noticed: {name}")
    return said


# ---------------------------------------------------------------------------------------------------------------------
# The modules

def copy(root: Path) -> None:
    shutil.copytree(HERE / "src", root / "src", ignore=shutil.ignore_patterns("_build"))
    shutil.rmtree(root / "src" / "Univalence")
    (root / "src" / "Smoke.agda").unlink()
    for step in ("CA13H", "CA14C", "CA15A", "CA18D", "CA19B"):
        shutil.copytree(HERE / "clients" / step, root / "clients" / step, ignore=shutil.ignore_patterns("_build"))
    shutil.copytree(HERE / "test" / "refused" / "CA19B", root / "refused" / "CA19B")
    (root / "made").mkdir()
    (root / "ca19b.agda-lib").write_text("name: ca19b\ninclude: src clients refused made\nflags: --safe -W error\n")


def roots(root: Path, record: bool) -> list[str]:
    said: list[str] = []
    closure: list[str] = []
    for name in ROOTS:
        accept(root, "--dependency-graph=graph.dot", f"clients/CA19B/{name}.agda")
        graph = (root / "graph.dot").read_text()
        reached = sorted({line.split('"')[1] for line in graph.splitlines() if '[label="' in line})
        ensure(f"CA19B.{name}" in reached, f"the graph of {name} doesn't show {name}")
        ours = [module for module in reached if not module.startswith("Agda.")]
        for module in ours:
            files = [file for part in ("src", "clients") if (file := root / part / (module.replace(".", "/") + ".agda")).exists()]
            ensure(len(files) == 1, f"{name} reaches {module}, which is in {len(files)} files")
            options = [line for line in files[0].read_text().splitlines() if "OPTIONS" in line]
            ensure(options == [OPTIONS], f"{name} reaches {module}, whose options are {options}")
        closure += [f"{name} {module}" for module in reached]
        said.append(f"{name}: accepted, reaches {len(ours)} modules of ours, all --safe --cubical-compatible, "
                    f"and {len(reached) - len(ours)} builtin ones")
    recorded = HERE / "ca19b" / "closure.txt"
    if record:
        recorded.write_text("\n".join(closure) + "\n")
    ensure(recorded.read_text().splitlines() == closure, "a root reaches other modules than closure.txt records")

    files = sorted((root / "refused" / "CA19B").glob("*.agda"))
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


def mutants(root: Path) -> list[str]:
    """Definitions that are wrong in one respect, on this copy. A general proof about them must fail, not only an example."""
    late = "enterC nothing  δ i b r = one-more (enter ((i , b) ∷ δ) r)"
    changes = {
        "the store isn't told of repeated keys": ("Told", "Told", "told n δ ks = told-bits n δ ks ++ told-aliases n ks", "told n δ ks = told-bits n δ ks"),
        "the store isn't told of decided keys": ("Told", "Told", "told n δ ks = told-bits n δ ks ++ told-aliases n ks", "told n δ ks = told-aliases n ks"),
        "a conditional costs nothing": ("Plan", "Exact", late, "enterC nothing  δ i b r = enter ((i , b) ∷ δ) r"),
        "the bit of a conditional is forgotten": ("Plan", "Exact", late, "enterC nothing  δ i b r = one-more (enter δ r)"),
        "a route may go against a decision": ("Plan", "Exact", "= only-if (same-bit c b) (enter δ r)", "= enter δ r"),
        "the word of a path leaves out its route": ("Words", "Words", "word-price δ β = need (long (route β) (width β)) δ (all-keys (route β) (keys β))", "word-price δ β = need (width β) δ (keys β)"),
    }
    said: list[str] = []
    for name, (changed, module, old, new) in changes.items():
        path = root / "clients" / "CA19B" / f"{changed}.agda"
        given = path.read_text()
        ensure(given.count(old) == 1, f"no place for the change: {name}")
        path.write_text(given.replace(old, new))
        # The changed definition itself may stand. What fails is the first general proof that needs the right one.
        accepted, out = agda(root, f"clients/CA19B/{module}.agda")
        ensure(not accepted and "error: [Unequal" in out and f"CA19B/{module}.agda" in out, f"not refused as expected: {name}: {out}")
        said.append(f"changed in {changed}.agda, {name}: {module}.agda is refused")
        path.write_text(given)
    return said


def main() -> None:
    arguments = sys.argv[1:] or ["all"]
    ensure(len(arguments) == 1 and arguments[0] in ("all", "compare", "mutants", "roots", "record"), "give nothing, `compare`, `mutants`, `roots` or `record`")
    asked = arguments[0]

    def isolated(job: Callable[[Path], list[str]]) -> list[str]:
        with tempfile.TemporaryDirectory() as name:
            copy(Path(name))
            return job(Path(name))

    jobs: list[Callable[[Path], list[str]]] = []
    if asked in ("all", "compare"):
        jobs += [comparison, sampled, faults]
    if asked in ("all", "mutants"):
        jobs.append(mutants)
    if asked in ("all", "roots", "record"):
        jobs.append(lambda root: roots(root, asked == "record"))
    with ThreadPoolExecutor() as pool:
        for lines in pool.map(isolated, jobs):
            print("\n".join(lines), flush=True)
    print("ca19b: passed")


if __name__ == "__main__":
    main()
