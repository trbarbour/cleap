#!/usr/bin/env python3
"""Step CA18D: its modules from no interface files, and its searches against rows that are listed and filtered
(doc/reports/REPORT-CA18D.md). Run by hand; the study's check covers agda/clients/CA18D and agda/test/refused/CA18D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca18d/draws.py'            everything, the parts at once
    nix-shell agda/toolchain.nix --run 'python3 agda/ca18d/draws.py compare'    the comparisons and the wrong accounts
    nix-shell agda/toolchain.nix --run 'python3 agda/ca18d/draws.py mutants'    the modules with a wrong definition
    nix-shell agda/toolchain.nix --run 'python3 agda/ca18d/draws.py roots'      the modules, what they reach, the refusals
    nix-shell agda/toolchain.nix --run 'python3 agda/ca18d/draws.py record'     as `roots`, but write agda/ca18d/closure.txt

The account here has no tree and no search. It lists all rows of positions, keeps those that agree with the earlier
decisions and give equal keys equal bits, and then those that pass the guards. Agda runs `Kics.Runtime.search` and must
give the same rows, order and status. First on every case of the review's finite experiment, then on random larger ones.
Works on copies without the Cubical library. Needs `agda` of the study's pin on the PATH.
"""
import random
import shutil
import sys
import tempfile
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "ca11e"))
sys.dont_write_bytecode = True
from prices import OPTIONS, agda, agda_list, equation  # noqa: E402

ROOTS: Final = ("Word", "Paths", "Order", "Keyed", "Controls")
SEED: Final = 18
SAMPLES: Final = 40
LARGEST: Final = 5                                       # the most positions in a random word


def fail(message: str) -> NoReturn:
    raise SystemExit(f"ca18d: {message}")


def ensure(holds: bool, message: str) -> None:
    if not holds:
        fail(message)


def accept(root: Path, *arguments: str) -> None:
    accepted, said = agda(root, *arguments)
    ensure(accepted, f"{arguments[-1]} is not accepted: {said[-3000:]}")


# ---------------------------------------------------------------------------------------------------------------------
# The account

Row = tuple[bool, ...]
Key = tuple[bool, ...]
Word = tuple[Key, ...]
State = tuple[tuple[Key, bool], ...]                     # the latest decision first; it counts
Term = bool | int                                        # a bit, or a position


@dataclass(frozen=True)
class Atom:
    left: Term
    right: Term
    equal: bool


Guards = tuple[Atom, ...]


def at(row: Row, term: Term) -> bool:
    return term if isinstance(term, bool) else row[term]


def passes(row: Row, guards: Guards) -> bool:
    return all((at(row, g.left) == at(row, g.right)) == g.equal for g in guards)


def decided(state: State) -> dict[Key, bool]:
    return dict(reversed(state))


def keeps(row: Row, word: Word, state: State) -> bool:
    return all(decided(state).get(key, b) == b for key, b in zip(word, row, strict=True))


def agrees(row: Row, word: Word) -> bool:
    return all(b == c for (i, b), (j, c) in combinations(zip(word, row, strict=True), 2) if i == j)


@dataclass(frozen=True)
class Account:
    rows: tuple[Row, ...]                                # the consistent ones, before the guards
    need: int


def account(word: Word, state: State) -> Account:
    rows = tuple(row for row in product((False, True), repeat=len(word)) if keeps(row, word, state) and agrees(row, word))
    return Account(rows, len({*word} - {*decided(state)}))


# ---------------------------------------------------------------------------------------------------------------------
# The same in Agda's notation

def bit(b: bool) -> str:
    return "true" if b else "false"


def row_text(row: Row) -> str:
    return f"({' , '.join([*map(bit, row), 'tt'])})"


def key_text(key: Key) -> str:
    return agda_list([bit(b) for b in key])


def word_text(word: Word) -> str:
    return f"({' , '.join([*map(key_text, word), 'tt'])})"


def state_text(state: State) -> str:
    return agda_list([f"({key_text(key)} , {bit(b)})" for key, b in state])


def rows_text(rows: tuple[Row, ...]) -> str:
    return agda_list([row_text(row) for row in rows])


def term_text(term: Term) -> str:
    if isinstance(term, bool):
        return f"bit {bit(term)}"
    return f"var ({'inr (' * term}inl tt{')' * term})"


def guards_text(guards: Guards) -> str:
    return agda_list([f"({term_text(g.left)}) {'≐' if g.equal else '≠'} ({term_text(g.right)})" for g in guards])


HEAD: Final = OPTIONS + """

-- Written by agda/ca18d/draws.py.
module %s where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word
open import CA18D.Order
open import CA18D.Keyed

row : {A : Set} → A → A
row ρ = ρ

"""


def outcome(rows: tuple[Row, ...], enough: bool) -> str:
    return f"outcome {rows_text(rows)} exhausted" if enough else "outcome [] cut"


def searches(name: str, word: Word, state: State, guards: list[Guards], fuel: int, given: Account) -> str:
    """One equation for all the guards in the list `name`."""
    outcomes = agda_list([outcome(tuple(row for row in given.rows if passes(row, g)), given.need <= fuel) for g in guards])
    return equation(f"map (λ gs → search {fuel} {state_text(state)} (program {len(word)} {word_text(word)} gs row)) {name}", outcomes)


# ---------------------------------------------------------------------------------------------------------------------
# The review's finite experiment, every case (doc/REVIEW-AGDA-THROUGH-621.md, "A check on extending the draw theorem")

TWO: Final[tuple[Key, Key]] = ((False,), (True,))


def one_guard(size: int) -> list[Guards]:
    """A constant, a test of one bit, or an equality or disequality of two."""
    constants = [Atom(True, value, True) for value in (True, False)]
    tests = [Atom(place, value, True) for place in range(size) for value in (False, True)]
    pairs = [Atom(i, j, equal) for i, j in combinations(range(size), 2) for equal in (True, False)]
    return [(atom,) for atom in constants + tests + pairs]


def states() -> Iterator[State]:
    for bits in product((None, False, True), repeat=2):
        yield tuple((key, b) for key, b in zip(TWO, bits, strict=True) if b is not None)


def experiment(root: Path) -> list[str]:
    cases = repeated = cuts = hidden = 0
    text = HEAD % "Experiment"
    for size in range(5):
        guards = one_guard(size)
        name = f"guards{size}"
        text += f"{name} : List (Guards {size})\n{name} = {agda_list([guards_text(g) for g in guards])}\n"
        for word, state, fuel in product(product(TWO, repeat=size), states(), range(3)):
            given = account(word, state)
            text += searches(name, word, state, guards, fuel, given)
            cases += len(guards)
            repeated += len(guards) * (len({*word}) < size)
            if fuel < given.need:
                cuts += len(guards)
                hidden += sum(not any(passes(row, g) for row in given.rows) for g in guards)
    (root / "made" / "Experiment.agda").write_text(text)
    accept(root, "made/Experiment.agda")
    figures = (cases, repeated, cuts, hidden)
    ensure(figures == (13662, 12960, 2736, 624), f"other figures than the review's: {figures}")
    return [f"the review's experiment: {cases} searches, {repeated} with a repeated key, {cuts} cut, {hidden} of them without a row, no disagreement"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger words, more guards, older decisions

@dataclass(frozen=True)
class Sample:
    word: Word
    state: State
    guards: Guards


def described(sample: Sample, given: Account) -> str:
    n, word, state = len(sample.word), word_text(sample.word), state_text(sample.state)
    here = f"{n} {state} {word}"
    return "".join([equation(f"need {here}", str(given.need)),
                    equation(f"fitting {here}", rows_text(given.rows)),
                    equation(f"map (spread {here}) (rows {given.need})", rows_text(given.rows)),
                    *(searches(agda_list([guards_text(sample.guards)]), sample.word, sample.state, [sample.guards], fuel, given)
                      for fuel in range(given.need + 2))])


def drawn(random_: random.Random) -> Sample:
    size = random_.randrange(LARGEST + 1)
    pool: list[Key] = [key for length in range(3) for key in product((False, True), repeat=length)]
    few = random_.sample(pool, 3)

    def term() -> Term:
        return random_.randrange(size) if size and random_.random() < 0.85 else random_.random() < 0.5
    return Sample(tuple(random_.choice(few) for _ in range(size)),
                  tuple((random_.choice(few if random_.random() < 0.8 else pool), random_.random() < 0.5) for _ in range(random_.randrange(4))),
                  tuple(Atom(term(), term(), random_.random() < 0.5) for _ in range(random_.choice((0, 1, 1, 2, 2, 3)))))


def sampled(root: Path) -> list[str]:
    random_ = random.Random(SEED)
    samples = [drawn(random_) for _ in range(SAMPLES)]
    shapes = {
        "no position": sum(not s.word for s in samples),
        "a repeated key": sum(len({*s.word}) < len(s.word) for s in samples),
        "a key that was decided before": sum(any(key in s.word for key, _ in s.state) for s in samples),
        "two decisions on one key of the word": sum(any([k for k, _ in s.state].count(key) > 1 for key in s.word) for s in samples),
        "models and no consistent one": sum(any(passes(row, s.guards) for row in product((False, True), repeat=len(s.word)))
                                            and not any(passes(row, s.guards) for row in account(s.word, s.state).rows) for s in samples),
    }
    for name, number in shapes.items():
        ensure(number > 0, f"no sample has {name}")
    lines = [described(sample, account(sample.word, sample.state)) for sample in samples]
    (root / "made" / "Compared.agda").write_text(HEAD % "Compared" + "".join(lines))
    accept(root, "made/Compared.agda")
    said = [f"compared: {len(samples)} random programs, {sum(line.count('refl') for line in lines)} equations"]
    said += [f"  programs with {name}: {number}" for name, number in shapes.items()]

    # An account that is wrong in one respect must be refused.
    x, y = TWO
    word, state = (y, x, y, x), ((x, True), (x, False))
    every = tuple(product((False, True), repeat=4))
    free, begun = account(word, ()), account(word, state)
    faults: dict[str, tuple[State, Account, Account]] = {
        "the cost is the length of the word": ((), free, Account(free.rows, len(word))),
        "repeated keys may differ": ((), free, Account(every, free.need)),
        "an earlier decision costs a unit": (state, begun, Account(begun.rows, begun.need + 1)),
        "an earlier decision is forgotten": (state, begun, Account(free.rows, begun.need)),
        "the oldest decision counts": (state, begun, account(word, state[::-1])),
        "the rows are listed by the name of the key": ((), free, Account(tuple(sorted(free.rows, key=lambda row: (row[1], row[0]))), free.need)),
    }
    for name, (before, right, wrong) in faults.items():
        ensure(wrong != right, f"no fault: {name}")
        for given in (right, wrong):
            (root / "made" / "Compared.agda").write_text(
                HEAD % "Compared" + "".join(searches("([] ∷ [])", word, before, [()], fuel, given) for fuel in range(4)))
            accepted, out = agda(root, "made/Compared.agda")
            ensure(accepted == (given == right) and (accepted or "[UnequalTerms]" in out), f"not as expected: {name}: {out}")
        said.append(f"noticed: {name}")
    return said


# ---------------------------------------------------------------------------------------------------------------------
# The modules

def copy(root: Path) -> None:
    shutil.copytree(HERE / "src", root / "src", ignore=shutil.ignore_patterns("_build"))
    shutil.rmtree(root / "src" / "Univalence")
    (root / "src" / "Smoke.agda").unlink()
    for step in ("CA14C", "CA18D"):
        shutil.copytree(HERE / "clients" / step, root / "clients" / step, ignore=shutil.ignore_patterns("_build"))
    shutil.copytree(HERE / "test" / "refused" / "CA18D", root / "refused" / "CA18D")
    (root / "made").mkdir()
    (root / "ca18d.agda-lib").write_text("name: ca18d\ninclude: src clients refused made\nflags: --safe -W error\n")


def roots(root: Path, record: bool) -> list[str]:
    said: list[str] = []
    closure: list[str] = []
    for name in ROOTS:
        accept(root, "--dependency-graph=graph.dot", f"clients/CA18D/{name}.agda")
        graph = (root / "graph.dot").read_text()
        reached = sorted({line.split('"')[1] for line in graph.splitlines() if '[label="' in line})
        ensure(f"CA18D.{name}" in reached, f"the graph of {name} doesn't show {name}")
        ours = [module for module in reached if not module.startswith("Agda.")]
        for module in ours:
            files = [file for part in ("src", "clients") if (file := root / part / (module.replace(".", "/") + ".agda")).exists()]
            ensure(len(files) == 1, f"{name} reaches {module}, which is in {len(files)} files")
            options = [line for line in files[0].read_text().splitlines() if "OPTIONS" in line]
            ensure(options == [OPTIONS], f"{name} reaches {module}, whose options are {options}")
        closure += [f"{name} {module}" for module in reached]
        said.append(f"{name}: accepted, reaches {len(ours)} modules of ours, all --safe --cubical-compatible, "
                    f"and {len(reached) - len(ours)} builtin ones")
    recorded = HERE / "ca18d" / "closure.txt"
    if record:
        recorded.write_text("\n".join(closure) + "\n")
    ensure(recorded.read_text().splitlines() == closure, "a root reaches other modules than closure.txt records")

    files = sorted((root / "refused" / "CA18D").glob("*.agda"))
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
    word = root / "clients" / "CA18D" / "Word.agda"
    given = word.read_text()
    changes = {
        "the cost is the length of the word": ("Order", "need n δ ks = length (open-keys n (shut δ) ks)", "need n δ ks = n"),
        "a key that was drawn costs again": ("Order", "i ∷ open-keys n (λ j → sameID j i || s j) is", "i ∷ open-keys n s is"),
        "repeated keys are forgotten": ("Paths", "consistent n δ ks ρ = presets n δ ks ρ && aliases n ks ρ", "consistent n δ ks ρ = presets n δ ks ρ"),
        "earlier decisions are forgotten": ("Paths", "consistent n δ ks ρ = presets n δ ks ρ && aliases n ks ρ", "consistent n δ ks ρ = aliases n ks ρ"),
    }
    said: list[str] = []
    for name, (module, old, new) in changes.items():
        ensure(given.count(old) == 1, f"no place for the change: {name}")
        word.write_text(given.replace(old, new))
        files = ["clients/CA18D/Word.agda", f"clients/CA18D/{module}.agda"]
        refused = [(file, out) for file in files for accepted, out in [agda(root, file)] if not accepted]
        # The changed definition itself may stand. What fails is the first proof that needs the right one.
        ensure(len(refused) > 0 and all("[UnequalTerms]" in out for _, out in refused), f"not refused as expected: {name}: {refused}")
        said.append(f"changed in Word.agda, {name}: {refused[0][0].rsplit('/', 1)[1]} is refused")
    word.write_text(given)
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
        jobs += [experiment, sampled]
    if asked in ("all", "mutants"):
        jobs.append(mutants)
    if asked in ("all", "roots", "record"):
        jobs.append(lambda root: roots(root, asked == "record"))
    with ThreadPoolExecutor() as pool:
        for lines in pool.map(isolated, jobs):
            print("\n".join(lines), flush=True)
    print("ca18d: passed")


if __name__ == "__main__":
    main()
