#!/usr/bin/env python3
"""Step CA14C: its modules from no interface files, and its programs against a truth table
(doc/reports/REPORT-CA14C.md). Run by hand; the study's check covers agda/clients/CA14C and agda/test/refused/CA14C only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca14c/models.py'            everything, the parts at once
    nix-shell agda/toolchain.nix --run 'python3 agda/ca14c/models.py compare'    the comparison and the wrong accounts
    nix-shell agda/toolchain.nix --run 'python3 agda/ca14c/models.py roots'      the modules, what they reach, the refusals
    nix-shell agda/toolchain.nix --run 'python3 agda/ca14c/models.py record'     as `roots`, but write agda/ca14c/closure.txt

The account here has no tree and no search. It writes the truth table, keeps the rows that satisfy the conjunction, and
counts. For keys that are repeated or already decided it keeps the rows that agree with the decisions, and says how much
fuel is needed: one unit for each different key that is still open. Works on copies without the Cubical library. Needs
`agda` of the study's pin on the PATH.
"""
import random
import shutil
import sys
import tempfile
from collections import Counter
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "ca11e"))
sys.dont_write_bytecode = True
from prices import OPTIONS, agda, agda_list, equation  # noqa: E402

ROOTS: Final = ("Program", "Paths", "Order", "Project", "Contract", "Controls")
SEED: Final = 14
SAMPLES: Final = 60
LARGEST: Final = 4                                       # the most bits in one program


def fail(message: str) -> NoReturn:
    raise SystemExit(f"ca14c: {message}")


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
Term = bool | int                                        # a bit, or a place in the row


@dataclass(frozen=True)
class Atom:
    left: Term
    right: Term
    equal: bool


@dataclass(frozen=True)
class Program:
    size: int
    guards: tuple[Atom, ...]
    mask: Row                                            # the places that are returned


@dataclass(frozen=True)
class Table:
    models: tuple[Row, ...]
    copies: tuple[tuple[Row, int], ...]                  # each visible row, and how often it is returned


def at(row: Row, term: Term) -> bool:
    return term if isinstance(term, bool) else row[term]


def seen(row: Row, mask: Row) -> Row:
    return tuple(b for b, visible in zip(row, mask, strict=True) if visible)


def table(program: Program) -> Table:
    models = tuple(row for row in product((False, True), repeat=program.size)
                   if all((at(row, g.left) == at(row, g.right)) == g.equal for g in program.guards))
    copies = Counter(seen(row, program.mask) for row in models)
    return Table(models, tuple((v, copies[v]) for v in product((False, True), repeat=sum(program.mask))))


def fitting(models: tuple[Row, ...], keys: tuple[Key, ...], state: dict[Key, bool]) -> tuple[Row, ...]:
    """The models in which equal keys have equal bits, and decided keys the decided bit."""
    return tuple(row for row in models if len({*zip(keys, row, strict=True), *state.items()}) == len({*keys, *state}))


# ---------------------------------------------------------------------------------------------------------------------
# The same in Agda's notation

def bit(b: bool) -> str:
    return "true" if b else "false"


def row_text(row: Row) -> str:
    return f"({' , '.join([*map(bit, row), 'tt'])})"


def key_text(key: Key) -> str:
    return agda_list([bit(b) for b in key])


def term_text(term: Term) -> str:
    if isinstance(term, bool):
        return f"bit {bit(term)}"
    return f"var ({'inr (' * term}inl tt{')' * term})"


def guards_text(guards: tuple[Atom, ...]) -> str:
    return agda_list([f"({term_text(g.left)}) {'≐' if g.equal else '≠'} ({term_text(g.right)})" for g in guards])


def outcome(rows: tuple[Row, ...], enough: bool) -> str:
    return f"outcome {agda_list([row_text(row) for row in rows])} exhausted" if enough else "outcome [] cut"


HEAD: Final = OPTIONS + """

-- Written by agda/ca14c/models.py.
module Compared where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA14C.Project

row : {A : Set} → A → A
row ρ = ρ

"""


@dataclass(frozen=True)
class Sample:
    program: Program
    keys: tuple[Key, ...]                                # distinct
    others: tuple[Key, ...]                              # any keys
    state: tuple[tuple[Key, bool], ...]                  # decided before, each key once


def equations(sample: Sample, given: Table) -> str:
    program = sample.program
    n, guards = program.size, guards_text(program.guards)

    def keys(some: tuple[Key, ...]) -> str:
        return f"({' , '.join([*map(key_text, some), 'tt'])})"
    lines = [equation(f"models {n} {guards}", agda_list([row_text(row) for row in given.models]))]
    for fuel in {max(n - 1, 0), n, n + 2}:
        lines += [equation(f"search {fuel} [] (program {n} {keys(sample.keys)} {guards} row)", outcome(given.models, n <= fuel)),
                  equation(f"search {fuel} [] (program {n} {keys(sample.keys)} {guards} (see {n} {row_text(program.mask)}))",
                           outcome(tuple(seen(row, program.mask) for row in given.models), n <= fuel))]
    lines += [equation(f"completions {n} {row_text(program.mask)} {guards} {row_text(v)}", str(count)) for v, count in given.copies]
    state = dict(sample.state)
    left = fitting(given.models, sample.others, state)
    need = len({*sample.others} - {*state})
    begun = agda_list([f"({key_text(key)} , {bit(b)})" for key, b in sample.state])
    for fuel in {max(need - 1, 0), need}:
        lines.append(equation(f"search {fuel} {begun} (program {n} {keys(sample.others)} {guards} row)", outcome(left, need <= fuel)))
    return "".join(lines)


def drawn(random_: random.Random) -> Sample:
    size = random_.randrange(LARGEST + 1)
    pool: list[Key] = [key for length in range(3) for key in product((False, True), repeat=length)]

    def term() -> Term:
        return random_.randrange(size) if size and random_.random() < 0.85 else random_.random() < 0.5
    guards = tuple(Atom(term(), term(), random_.random() < 0.5) for _ in range(random_.choice((0, 1, 1, 2, 2, 3))))
    program = Program(size, guards, tuple(random_.random() < 0.5 for _ in range(size)))
    few = random_.sample(pool, 3)
    return Sample(program, tuple(random_.sample(pool, size)), tuple(random_.choice(few) for _ in range(size)),
                  tuple((key, random_.random() < 0.5) for key in random_.sample(pool, random_.randrange(3))))


def shapes(samples: list[Sample]) -> list[tuple[str, int]]:
    """What the brief names must occur, or comparing the samples shows little."""
    tables = [(s, table(s.program)) for s in samples]
    return [
        ("no variable", sum(s.program.size == 0 for s, _ in tables)),
        ("no model", sum(not t.models for _, t in tables)),
        ("a visible row returned more than once", sum(any(count > 1 for _, count in t.copies) for _, t in tables)),
        ("a repeated key", sum(len({*s.others}) < len(s.others) for s, _ in tables)),
        ("a key that was decided before", sum(any(key in s.others for key, _ in s.state) for s, _ in tables)),
        ("models lost to repeated or decided keys", sum(len(fitting(t.models, s.others, dict(s.state))) < len(t.models) for s, t in tables)),
    ]


def compare(root: Path) -> list[str]:
    random_ = random.Random(SEED)
    samples = [drawn(random_) for _ in range(SAMPLES)]
    lines = [equations(sample, table(sample.program)) for sample in samples]
    seen_shapes = shapes(samples)
    for name, number in seen_shapes:
        ensure(number > 0, f"no sample has {name}")
    (root / "made" / "Compared.agda").write_text(HEAD + "".join(lines))
    accept(root, "made/Compared.agda")
    said = [f"compared: {len(samples)} programs, {sum(line.count('refl') for line in lines)} equations"]
    said += [f"  programs with {name}: {number}" for name, number in seen_shapes]

    # An account that is wrong in one respect must be refused. Three bits, the first two unequal, the last one hidden.
    program = Program(3, (Atom(0, 1, False),), (True, True, False))
    keys: tuple[Key, ...] = ((), (False,), (True,))
    sample = Sample(program, keys, keys, ())
    right = table(program)
    faults = {
        "a disequality is read as an equality": table(replace(program, guards=(Atom(0, 1, True),))),
        "the rows come in the other order": replace(right, models=right.models[::-1]),
        "a hidden bit has one value only": replace(right, models=right.models[::2]),
        "equal visible rows are counted once": replace(right, copies=tuple((v, min(count, 1)) for v, count in right.copies)),
    }
    (root / "made" / "Compared.agda").write_text(HEAD + equations(sample, right))
    accept(root, "made/Compared.agda")
    for name, wrong in faults.items():
        ensure(wrong != right, f"no fault: {name}")
        (root / "made" / "Compared.agda").write_text(HEAD + equations(sample, wrong))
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
    shutil.copytree(HERE / "clients" / "CA14C", root / "clients" / "CA14C", ignore=shutil.ignore_patterns("_build"))
    shutil.copytree(HERE / "test" / "refused" / "CA14C", root / "refused" / "CA14C")
    (root / "made").mkdir()
    (root / "ca14c.agda-lib").write_text("name: ca14c\ninclude: src clients refused made\nflags: --safe -W error\n")


def roots(root: Path, record: bool) -> list[str]:
    said: list[str] = []
    closure: list[str] = []
    for name in ROOTS:
        accept(root, "--dependency-graph=graph.dot", f"clients/CA14C/{name}.agda")
        graph = (root / "graph.dot").read_text()
        reached = sorted({line.split('"')[1] for line in graph.splitlines() if '[label="' in line})
        ensure(f"CA14C.{name}" in reached, f"the graph of {name} doesn't show {name}")
        ours = [module for module in reached if not module.startswith("Agda.")]
        for module in ours:
            files = [file for part in ("src", "clients") if (file := root / part / (module.replace(".", "/") + ".agda")).exists()]
            ensure(len(files) == 1, f"{name} reaches {module}, which is in {len(files)} files")
            options = [line for line in files[0].read_text().splitlines() if "OPTIONS" in line]
            ensure(options == [OPTIONS], f"{name} reaches {module}, whose options are {options}")
        closure += [f"{name} {module}" for module in reached]
        said.append(f"{name}: accepted, reaches {len(ours)} modules of ours, all --safe --cubical-compatible, "
                    f"and {len(reached) - len(ours)} builtin ones")
    recorded = HERE / "ca14c" / "closure.txt"
    if record:
        recorded.write_text("\n".join(closure) + "\n")
    ensure(recorded.read_text().splitlines() == closure, "a root reaches other modules than closure.txt records")

    files = sorted((root / "refused" / "CA14C").glob("*.agda"))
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
    if asked in ("all", "roots", "record"):
        jobs.append(lambda root: roots(root, asked == "record"))
    with ThreadPoolExecutor() as pool:
        for lines in pool.map(isolated, jobs):
            print("\n".join(lines), flush=True)
    print("ca14c: passed")


if __name__ == "__main__":
    main()
