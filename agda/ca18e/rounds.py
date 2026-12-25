#!/usr/bin/env python3
"""Step CA18E: its modules from no interface files, and its recorded rounds against an account made from whole paths
(doc/reports/REPORT-CA18E.md). Run by hand; the study's check covers agda/clients/CA18E and agda/test/refused/CA18E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca18e/rounds.py'            everything, the parts at once
    nix-shell agda/toolchain.nix --run 'python3 agda/ca18e/rounds.py compare'    the finite count, the comparison, the wrong accounts
    nix-shell agda/toolchain.nix --run 'python3 agda/ca18e/rounds.py mutants'    the modules with a wrong definition
    nix-shell agda/toolchain.nix --run 'python3 agda/ca18e/rounds.py roots'      the modules, what they reach, the refusals
    nix-shell agda/toolchain.nix --run 'python3 agda/ca18e/rounds.py record'     as `roots`, but write agda/ca18e/closure.txt

The account here has no search, no frontier and no resume. It takes each way from the root to a leaf by itself, follows
it under the caller's decisions, and notes where it ends within a limit and what it asked. A later round is what the
higher limit has and the lower one hasn't. Works on copies without the Cubical library. Needs `agda` of the study's pin
on the PATH.
"""
import random
import shutil
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "ca11e"))
sys.dont_write_bytecode = True
from prices import OPTIONS, agda, agda_list, equation  # noqa: E402

ROOTS: Final = ("Rebase", "Replay", "Machine", "Controls")
SEED: Final = 18
SAMPLES: Final = 60
DEEPEST: Final = 4                                       # the most choices on one way down a random tree
QUOTA: Final = 99                                        # more transitions than any round here needs


def fail(message: str) -> NoReturn:
    raise SystemExit(f"ca18e: {message}")


def ensure(holds: bool, message: str) -> None:
    if not holds:
        fail(message)


def accept(root: Path, *arguments: str) -> None:
    accepted, said = agda(root, *arguments)
    ensure(accepted, f"{arguments[-1]} is not accepted: {said[-3000:]}")


# ---------------------------------------------------------------------------------------------------------------------
# The account

Key = tuple[bool, ...]
State = tuple[tuple[Key, bool], ...]                     # the latest decision first; it counts
Word = tuple[bool, ...]                                  # the branches from the root


@dataclass(frozen=True)
class Leaf:
    value: int | None                                    # None is a failure


@dataclass(frozen=True)
class Choice:
    key: Key
    left: "Tree"
    right: "Tree"


Tree = Leaf | Choice


@dataclass(frozen=True)
class Answer:
    value: int
    own: State                                           # the search's own decisions, the latest first
    spare: int


@dataclass(frozen=True)
class Wait:
    own: State
    choice: Choice


@dataclass(frozen=True)
class Round:
    """Each part by its place in the tree, from left to right."""
    answers: dict[Word, Answer]
    waiting: dict[Word, Wait]
    asked: dict[Word, tuple[Key, bool | None]]

    def fits(self, state: State) -> bool:
        return all(answer(key, state) == given for key, given in self.asked.values())


def answer(key: Key, state: State) -> bool | None:
    return next((b for k, b in state if k == key), None)


def ways(tree: Tree) -> Iterator[Word]:
    if isinstance(tree, Leaf):
        yield ()
    else:
        yield from ((False, *w) for w in ways(tree.left))
        yield from ((True, *w) for w in ways(tree.right))


def account(tree: Tree, state: State, limit: int) -> Round:
    """Everything up to this limit. `ways` goes from left to right, so each part comes in the order of the tree."""
    answers: dict[Word, Answer] = {}
    waiting: dict[Word, Wait] = {}
    asked: dict[Word, tuple[Key, bool | None]] = {}
    for way in ways(tree):
        here, own = tree, State()
        for depth, branch in enumerate(way):
            assert isinstance(here, Choice)
            known = answer(here.key, own)
            if known is None:
                known = answer(here.key, state)
                asked[way[:depth]] = here.key, known
                if known is None:
                    if len(own) == limit:
                        waiting[way[:depth]] = Wait(own, here)
                        break
                    own = ((here.key, branch), *own)
            if known not in (None, branch):
                break
            here = here.right if branch else here.left
        else:
            assert isinstance(here, Leaf)
            if here.value is not None:
                answers[way] = Answer(here.value, own, limit - len(own))
    return Round(answers, waiting, asked)


def after(tree: Tree, state: State, low: int, high: int) -> Round:
    """What the round from one limit to a higher one adds."""
    old, new = account(tree, state, low), account(tree, state, high)
    return Round({w: a for w, a in new.answers.items() if w not in old.answers}, new.waiting,
                 {w: q for w, q in new.asked.items() if w not in old.asked})


# ---------------------------------------------------------------------------------------------------------------------
# Every tree of two choices on a way, with two keys: how often each short cut is wrong

TWO: Final[tuple[Key, Key]] = ((False,), (True,))


def small(depth: int, place: int = 1) -> Iterator[Tree]:
    """Each answer has the number of its place, so no two are equal."""
    yield Leaf(None)
    yield Leaf(place)
    if depth > 0:
        for key, left, right in product(TWO, small(depth - 1, 2 * place), small(depth - 1, 2 * place + 1)):
            yield Choice(key, left, right)


def finite() -> list[str]:
    states: list[State] = [tuple((k, b) for k, b in zip(TWO, bits, strict=True) if b is not None) for bits in product((None, False, True), repeat=2)]
    tally: Counter[str] = Counter()
    trees = list(small(2))
    for tree, low in product(trees, (0, 1)):
        firsts = {state: account(tree, state, low) for state in states}
        nexts = {state: after(tree, state, low, low + 1) for state in states}
        for one, other in product(states, repeat=2):
            first, second = firsts[one].fits(other), nexts[one].fits(other)
            # What the caller sees: the answers and what still waits, not the questions.
            same = (nexts[one].answers, nexts[one].waiting) == (nexts[other].answers, nexts[other].waiting)
            tally["pairs"] += 1
            if first:
                tally["fits"] += 1
                ensure(firsts[one] == firsts[other], "a caller that fits has another first round")
                tally["fits both"] += second
                ensure(same or not second, "a caller that fits both rounds has another second round")
                tally["first check only, wrong"] += not same
            elif second:
                tally["second check only"] += 1
                tally["second check only, wrong"] += not same
    ensure(all(tally.values()), f"nothing to see: {tally}")
    return [f"small trees: {len(trees)}, with 2 limits and 81 pairs of callers {tally['pairs']} cases, no disagreement",
            f"  the second caller fits the first round: {tally['fits']}, and the second round too: {tally['fits both']}",
            f"  it fits the first round, and its second round is another one: {tally['first check only, wrong']}",
            f"  it fits only the second round: {tally['second check only']}, and its second round is another one: {tally['second check only, wrong']}"]


# ---------------------------------------------------------------------------------------------------------------------
# The same in Agda's notation

def bit(b: bool) -> str:
    return "true" if b else "false"


def key_text(key: Key) -> str:
    return agda_list([bit(b) for b in key])


def state_text(state: State) -> str:
    return agda_list([f"({key_text(key)} , {bit(b)})" for key, b in state])


def tree_text(tree: Tree) -> str:
    match tree:
        case Leaf(None):
            return "fail"
        case Leaf(value):
            return f"(ret {value})"
        case Choice(key, left, right):
            return f"(choice {key_text(key)} {tree_text(left)} {tree_text(right)})"


def round_text(given: Round) -> str:
    """The run is `cut` as soon as something waits."""
    answers = agda_list([f"(trace {a.value} {state_text(a.own)} {a.spare})" for a in given.answers.values()])
    asked = agda_list([f"({key_text(key)} , {'nothing' if b is None else f'just {bit(b)}'})" for key, b in given.asked.values()])
    waiting = agda_list([f"(owes {state_text(w.own)} {key_text(w.choice.key)} {tree_text(w.choice.left)} {tree_text(w.choice.right)})"
                         for w in given.waiting.values()])
    return f"(round (run-of (outcome {answers} {'cut' if given.waiting else 'exhausted'}) {asked}) {waiting})"


def machine_text(rounds: list[Round], state: State) -> str:
    """CA14G's state after these rounds: all answers and what still waits, the last one first."""
    answers = [str(a.value) for r in rounds for a in r.answers.values()]
    waiting = [f"(waits {state_text(w.own + state)} {key_text(w.choice.key)} {tree_text(w.choice.left)} {tree_text(w.choice.right)})"
               for w in rounds[-1].waiting.values()]
    return f"(state {agda_list(answers[::-1])} [] {agda_list(waiting[::-1])})"


HEAD: Final = OPTIONS + """

-- Written by agda/ca18e/rounds.py.
module Compared where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay using (trace)
open import CA14G.Machine
open import CA16C.Footprint
open import CA18E.Rebase
open Keep

-- So that `fail` alone has a type
numbers : Tree Nat → Tree Nat
numbers t = t

"""


@dataclass(frozen=True)
class Sample:
    tree: Tree
    one: State
    other: State
    low: int
    step: int


def recorded(sample: Sample) -> tuple[Round, Round]:
    return account(sample.tree, sample.one, sample.low), after(sample.tree, sample.one, sample.low, sample.low + 1 + sample.step)


def equations(sample: Sample, first: Round, second: Round) -> str:
    tree, one, other = f"(numbers {tree_text(sample.tree)})", state_text(sample.one), state_text(sample.other)
    n, g = sample.low, sample.step
    record = f"(first {n} {one} {tree})"
    record2 = f"(next {g} {one} (owing {record}))"
    begun = f"(resume {QUOTA} (start {n} {other} {tree}))"
    theirs = [account(sample.tree, sample.other, n), after(sample.tree, sample.other, n, n + 1 + g)]
    lines = [equation(f"{record}", round_text(first)), equation(f"{record2}", round_text(second)),
             equation(f"matches (asks {record}) {other}", bit(first.fits(sample.other))),
             equation(f"matches (asks {record2}) {other}", bit(second.fits(sample.other))),
             equation(begun, machine_text(theirs[:1], sample.other)),
             equation(f"resume {QUOTA} (raise {g} {begun})", machine_text(theirs, sample.other))]
    if first.fits(sample.other):
        lines += [equation(f"restored [] {other} {record}", machine_text(theirs[:1], sample.other)),
                  equation(f"resume {QUOTA} (raise {g} (restored [] {other} {record}))", machine_text(theirs, sample.other))]
        if second.fits(sample.other):
            lines.append(equation(f"restored (latest (restored [] {other} {record})) {other} {record2}", machine_text(theirs, sample.other)))
    return "".join(lines)


def drawn(random_: random.Random) -> Sample:
    keys = random_.sample([key for length in range(3) for key in product((False, True), repeat=length)], 4)

    def tree(depth: int) -> Tree:
        if depth == 0 or random_.random() < 0.1:
            return Leaf(None if random_.random() < 0.3 else random_.randrange(4))
        return Choice(random_.choice(keys), tree(depth - 1), tree(depth - 1))

    def state(most: int) -> State:
        return tuple((random_.choice(keys), random_.random() < 0.5) for _ in range(random_.randrange(most + 1)))
    one = state(2)
    # The other caller has one decision more in front, or decisions of its own.
    other = (*((random_.choice(keys), random_.random() < 0.5) for _ in range(1)), *one) if random_.random() < 0.7 else state(3)
    return Sample(tree(random_.randrange(1, DEEPEST + 1)), one, other, random_.choice((0, 0, 1, 1, 2)), random_.randrange(2))


def sampled(root: Path) -> list[str]:
    random_ = random.Random(SEED)
    samples = [drawn(random_) for _ in range(SAMPLES)]
    records = [recorded(sample) for sample in samples]
    shapes = {
        "a caller that fits the first round": sum(f.fits(s.other) for s, (f, _) in zip(samples, records, strict=True)),
        "a caller that fits the first round and not the second": sum(f.fits(s.other) and not n.fits(s.other) for s, (f, n) in zip(samples, records, strict=True)),
        "a caller that fits both, with something waiting between": sum(bool(f.waiting) and f.fits(s.other) and n.fits(s.other) for s, (f, n) in zip(samples, records, strict=True)),
        "several choices waiting": sum(len(f.waiting) > 1 for f, _ in records),
        "nothing waiting": sum(not f.waiting for f, _ in records),
        "questions and no answer in the first round": sum(bool(f.asked) and not f.answers for f, _ in records),
    }
    for name, number in shapes.items():
        ensure(number > 0, f"no sample has {name}")
    lines = [equations(sample, *record) for sample, record in zip(samples, records, strict=True)]
    (root / "made" / "Compared.agda").write_text(HEAD + "".join(lines))
    accept(root, "made/Compared.agda")
    said = [f"compared: {len(samples)} random trees with two callers, {sum(line.count('refl') for line in lines)} equations"]
    said += [f"  with {name}: {number}" for name, number in shapes.items()]

    # An account that is wrong in one respect must be refused. Two choices wait, and `b` was decided before.
    a, b = TWO
    c, d = (False, False), (True, True)
    tree = Choice(a, Choice(c, Leaf(0), Choice(b, Leaf(1), Leaf(2))), Choice(d, Choice(a, Leaf(3), Leaf(4)), Choice(c, Leaf(None), Leaf(None))))
    sample = Sample(tree, ((b, True),), ((b, True), (d, False)), 1, 0)
    first, second = recorded(sample)

    def turned[T](parts: dict[Word, T]) -> dict[Word, T]:
        return dict(reversed(parts.items()))
    faults: dict[str, tuple[Round, Round]] = {
        "an open key isn't noted": (replace(first, asked={w: q for w, q in first.asked.items() if q[1] is not None}), second),
        "a question on the way to failures isn't noted": (first, replace(second, asked={w: q for w, q in second.asked.items() if w != (True, True)})),
        "what waits comes in the other order": (replace(first, waiting=turned(first.waiting)), second),
        "what waits has the caller's decisions too": (replace(first, waiting={w: replace(x, own=x.own + sample.one) for w, x in first.waiting.items()}), second),
        "the next round asks for the keys that waited": (first, replace(second, asked={**{w: (x.choice.key, None) for w, x in first.waiting.items()}, **second.asked})),
        "the next round's answers come in the other order": (first, replace(second, answers=turned(second.answers))),
    }
    for name, wrong in faults.items():
        ensure([[list(part.items()) for part in (r.answers, r.waiting, r.asked)] for r in wrong]
               != [[list(part.items()) for part in (r.answers, r.waiting, r.asked)] for r in (first, second)], f"no fault: {name}")
        for given in ((first, second), wrong):
            (root / "made" / "Compared.agda").write_text(HEAD + equations(sample, *given))
            accepted, out = agda(root, "made/Compared.agda")
            ensure(accepted == (given == (first, second) and given is not wrong) and (accepted or "[UnequalTerms]" in out), f"not as expected: {name}: {out}")
        said.append(f"noticed: {name}")
    return said


# ---------------------------------------------------------------------------------------------------------------------
# The modules

def copy(root: Path) -> None:
    shutil.copytree(HERE / "src", root / "src", ignore=shutil.ignore_patterns("_build"))
    shutil.rmtree(root / "src" / "Univalence")
    (root / "src" / "Smoke.agda").unlink()
    for step in (HERE / "clients").glob("CA*"):          # all, since the earlier steps import each other
        shutil.copytree(step, root / "clients" / step.name, ignore=shutil.ignore_patterns("_build"))
    shutil.copytree(HERE / "test" / "refused" / "CA18E", root / "refused" / "CA18E")
    (root / "made").mkdir()
    (root / "ca18e.agda-lib").write_text("name: ca18e\ninclude: src clients refused made\nflags: --safe -W error\n")


def roots(root: Path, record: bool) -> list[str]:
    said: list[str] = []
    closure: list[str] = []
    for name in ROOTS:
        accept(root, "--dependency-graph=graph.dot", f"clients/CA18E/{name}.agda")
        graph = (root / "graph.dot").read_text()
        reached = sorted({line.split('"')[1] for line in graph.splitlines() if '[label="' in line})
        ensure(f"CA18E.{name}" in reached, f"the graph of {name} doesn't show {name}")
        ours = [module for module in reached if not module.startswith("Agda.")]
        for module in ours:
            files = [file for part in ("src", "clients") if (file := root / part / (module.replace(".", "/") + ".agda")).exists()]
            ensure(len(files) == 1, f"{name} reaches {module}, which is in {len(files)} files")
            options = [line for line in files[0].read_text().splitlines() if "OPTIONS" in line]
            ensure(options == [OPTIONS], f"{name} reaches {module}, whose options are {options}")
        closure += [f"{name} {module}" for module in reached]
        said.append(f"{name}: accepted, reaches {len(ours)} modules of ours, all --safe --cubical-compatible, "
                    f"and {len(reached) - len(ours)} builtin ones")
    recorded = HERE / "ca18e" / "closure.txt"
    if record:
        recorded.write_text("\n".join(closure) + "\n")
    ensure(recorded.read_text().splitlines() == closure, "a root reaches other modules than closure.txt records")

    files = sorted((root / "refused" / "CA18E").glob("*.agda"))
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
    """Definitions that are wrong in one respect, on this copy. A proof about them must fail, not only an example."""
    program = root / "clients" / "CA18E" / "Rebase.agda"
    given = program.read_text()
    both = "beside (walk g ((i , false) ∷ Δ) δ l) (beside (walk g ((i , true) ∷ Δ) δ r) (next-run g δ os))"
    changes = {
        "a waiting choice forgets the caller": ("at ε (owes Δ i l r) = waits (Δ ++ ε) i l r", "at ε (owes Δ i l r) = waits Δ i l r"),
        "a waiting choice forgets the search's own decisions": ("at ε (owes Δ i l r) = waits (Δ ++ ε) i l r", "at ε (owes Δ i l r) = waits ε i l r"),
        "the waiting choices of the two sides change places":
            ("owed n ((i , false) ∷ Δ) δ l ++ owed n ((i , true) ∷ Δ) δ r", "owed n ((i , true) ∷ Δ) δ r ++ owed n ((i , false) ∷ Δ) δ l"),
        "the next round opens one side only": (both, "beside (walk g ((i , false) ∷ Δ) δ l) (next-run g δ os)"),
    }
    said: list[str] = []
    for name, (old, new) in changes.items():
        ensure(given.count(old) == 1, f"no place for the change: {name}")
        program.write_text(given.replace(old, new))
        accept(root, "clients/CA18E/Rebase.agda")
        accepted, out = agda(root, "clients/CA18E/Machine.agda")
        ensure(not accepted and "[UnequalTerms]" in out, f"not refused as expected: {name}: {out}")
        where = "Replay" if "CA18E/Replay.agda:" in out else "Machine"
        said.append(f"changed in Rebase.agda, {name}: {where}.agda is refused")
    program.write_text(given)
    return said


def main() -> None:
    arguments = sys.argv[1:] or ["all"]
    if len(arguments) != 1 or arguments[0] not in ("all", "compare", "mutants", "roots", "record"):
        fail("give nothing, `compare`, `mutants`, `roots` or `record`")
    asked = arguments[0]

    def isolated(job: Callable[[Path], list[str]]) -> list[str]:
        with tempfile.TemporaryDirectory() as name:
            copy(Path(name))
            return job(Path(name))

    jobs: list[Callable[[Path], list[str]]] = []
    if asked in ("all", "compare"):
        jobs += [lambda root: finite(), sampled]
    if asked in ("all", "mutants"):
        jobs.append(mutants)
    if asked in ("all", "roots", "record"):
        jobs.append(lambda root: roots(root, asked == "record"))
    with ThreadPoolExecutor() as pool:
        for lines in pool.map(isolated, jobs):
            print("\n".join(lines), flush=True)
    print("ca18e: passed")


if __name__ == "__main__":
    main()
