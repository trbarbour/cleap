#!/usr/bin/env python3
"""Step CA15B: its modules from no interface files, and its paths against an account made from the rows alone
(doc/reports/REPORT-CA15B.md). Run by hand; the study's check covers agda/clients/CA15B and agda/test/refused/CA15B only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca15b/regions.py'            everything, the parts at once
    nix-shell agda/toolchain.nix --run 'python3 agda/ca15b/regions.py compare'    the comparison and the wrong accounts
    nix-shell agda/toolchain.nix --run 'python3 agda/ca15b/regions.py roots'      the modules, what they reach, the refusals
    nix-shell agda/toolchain.nix --run 'python3 agda/ca15b/regions.py record'     as `roots`, but write agda/ca15b/closure.txt

The account here has no search. It runs the program under every whole row, notes which bits that run reads for the first
time, and stops the note where the fuel ends. Rows with the same note are one path: their number is the size of its region,
and the note is what it has read. Works on copies without the Cubical library. Needs `agda` of the study's pin on the PATH.
"""
import random
import shutil
import sys
import tempfile
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from itertools import product
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "ca11e"))
sys.dont_write_bytecode = True
from prices import OPTIONS, agda, agda_list, equation  # noqa: E402

ROOTS: Final = ("Program", "Regions", "Count", "Link", "Later", "Controls")
SEED: Final = 15
SAMPLES: Final = 60
LARGEST: Final = 4                                       # the most bits in one program
DEEPEST: Final = 5                                       # the most reads on one way down, more than there are bits


def fail(message: str) -> NoReturn:
    raise SystemExit(f"ca15b: {message}")


def ensure(holds: bool, message: str) -> None:
    if not holds:
        fail(message)


def accept(root: Path, *arguments: str) -> None:
    accepted, said = agda(root, *arguments)
    ensure(accepted, f"{arguments[-1]} is not accepted: {said[-3000:]}")


# ---------------------------------------------------------------------------------------------------------------------
# The account

@dataclass(frozen=True)
class Leaf:
    value: int


@dataclass(frozen=True)
class Dead:
    pass


@dataclass(frozen=True)
class Read:
    place: int
    left: "Lazy"
    right: "Lazy"


Lazy = Leaf | Dead | Read
Row = tuple[bool, ...]
Known = tuple[bool | None, ...]
Note = tuple[tuple[int, bool], ...]                      # the bits read for the first time, in order
End = int | Literal["failure", "waiting"]


@dataclass(frozen=True)
class Region:
    known: Known
    end: End
    size: int
    zeros: int                                           # its rows under which the whole program returns 0


def result(program: Lazy, row: Row) -> int | None:
    while isinstance(program, Read):
        program = program.right if row[program.place] else program.left
    return program.value if isinstance(program, Leaf) else None


def note(program: Lazy, row: Row, start: Known, fuel: int) -> tuple[Note, End]:
    """What the run under this row reads that `start` doesn't have, up to the first such read without fuel."""
    read: dict[int, bool] = {}
    while isinstance(program, Read):
        if start[program.place] is None and program.place not in read:
            if len(read) == fuel:
                return tuple(read.items()), "waiting"
            read[program.place] = row[program.place]
        program = program.right if row[program.place] else program.left
    return tuple(read.items()), program.value if isinstance(program, Leaf) else "failure"


def account(program: Lazy, start: Known, fuel: int) -> tuple[Region, ...]:
    groups: dict[tuple[Note, End], list[Row]] = {}
    for row in product((False, True), repeat=len(start)):
        if all(k is None or k == b for k, b in zip(start, row, strict=True)):
            groups.setdefault(note(program, row, start, fuel), []).append(row)
    ordered = sorted(groups.items(), key=lambda item: [b for _, b in item[0][0]])        # `false` first at each read
    return tuple(Region(tuple(dict(read).get(i, k) for i, k in enumerate(start)), end, len(rows),
                        sum(result(program, row) == 0 for row in rows)) for (read, end), rows in ordered)


# ---------------------------------------------------------------------------------------------------------------------
# The same in Agda's notation

Key = tuple[bool, ...]


def bit(b: bool) -> str:
    return "true" if b else "false"


def key_text(key: Key) -> str:
    return agda_list([bit(b) for b in key])


def known_text(known: Known) -> str:
    return f"({' , '.join([*('nothing' if k is None else f'just {bit(k)}' for k in known), 'tt'])})"


def place_text(place: int) -> str:
    return f"({'inr (' * place}inl tt{')' * place})"


def program_text(program: Lazy) -> str:
    match program:
        case Leaf(value):
            return f"(leaf {value})"
        case Dead():
            return "dead"
        case Read(place, left, right):
            return f"(read {place_text(place)} {program_text(left)} {program_text(right)})"


def end_text(end: End) -> str:
    return end if isinstance(end, str) else f"answer {end}"


HEAD: Final = OPTIONS + """

-- Written by agda/ca15b/regions.py.
module Compared where

open import Kics.Base
open import Kics.Runtime hiding (run ; _≤_)
open import CA15B.Program
open import CA15B.Regions
open import CA15B.Count
open import CA15B.Link

data Kind : Set where
  answer          : Nat → Kind
  failure waiting : Kind

kind : {n : Nat} → End n Nat → Kind
kind (answer a)  = answer a
kind failure     = failure
kind (waiting _) = waiting

seen : {n : Nat} → List (Path n Nat) → List (Partial n × Kind)
seen = map λ { (σ , x) → σ , kind x }

-- So that `dead` alone has a type
numbers : {n : Nat} → Lazy n Nat → Lazy n Nat
numbers t = t

is-zero : Nat → Bool
is-zero zero    = true
is-zero (suc _) = false

"""


@dataclass(frozen=True)
class Sample:
    program: Lazy
    start: Known
    keys: tuple[Key, ...]                                # distinct, and none is the stranger's


STRANGER: Final[Key] = (True, True, True)                # a key of no bit, decided before the search


def equations(sample: Sample, fuel: int, given: tuple[Region, ...], name: str) -> str:
    n, program, start = len(sample.start), f"(numbers {program_text(sample.program)})", known_text(sample.start)
    clauses = [f"{name} {place_text(i)} = {key_text(key)}\n" for i, key in enumerate(sample.keys)] or [f"{name} ()\n"]
    state = agda_list([f"({key_text(key)} , {bit(b)})" for key, b in
                       [(STRANGER, True), *((key, k) for key, k in zip(sample.keys, sample.start, strict=True) if k is not None)]])
    here = f"(paths {n} {fuel} {start} {program})"
    answers = agda_list([str(region.end) for region in given if isinstance(region.end, int)])
    status = "cut" if any(region.end == "waiting" for region in given) else "exhausted"
    return "".join([f"{name} : Keys {n}\n", *clauses,
                    equation(f"seen {here}", agda_list([f"({known_text(r.known)} , {end_text(r.end)})" for r in given])),
                    equation(f"map (size-of {n}) {here}", agda_list([str(r.size) for r in given])),
                    equation(f"map (share {n} is-zero) {here}", agda_list([str(r.zeros) for r in given])),
                    equation(f"count {n} (passing {n} is-zero {program}) {start}", str(sum(r.zeros for r in given))),
                    equation(f"search {fuel} {state} (tree {n} {name} {program})", f"outcome {answers} {status}")])


def drawn(random_: random.Random) -> Sample:
    size = random_.randrange(LARGEST + 1)
    pool: list[Key] = [key for length in range(3) for key in product((False, True), repeat=length)]

    def lazy(depth: int) -> Lazy:
        if size == 0 or depth == 0 or random_.random() < 0.2:
            return Dead() if random_.random() < 0.25 else Leaf(random_.randrange(3))
        return Read(random_.randrange(size), lazy(depth - 1), lazy(depth - 1))
    return Sample(lazy(random_.randrange(1, DEEPEST + 1)), tuple(random_.choice((None, None, None, False, True)) for _ in range(size)),
                  tuple(random_.sample(pool, size)))


def repeats(program: Lazy, above: frozenset[int] = frozenset()) -> bool:
    return isinstance(program, Read) and (program.place in above or any(
        repeats(side, above | {program.place}) for side in (program.left, program.right)))


def compare(root: Path) -> list[str]:
    random_ = random.Random(SEED)
    samples = [drawn(random_) for _ in range(SAMPLES)]
    accounts = [(sample, fuel, account(sample.program, sample.start, fuel))
                for sample in samples for fuel in range(sample.start.count(None) + 1)]
    shapes = {
        "no bit": sum(not s.start for s in samples),
        "a bit read twice on one way": sum(repeats(s.program) for s in samples),
        "a bit known at the start": sum(any(k is not None for k in s.start) for s in samples),
    }
    ends = {
        "a failure": sum(any(r.end == "failure" for r in given) for _, _, given in accounts),
        "a path that was stopped": sum(any(r.end == "waiting" for r in given) for _, _, given in accounts),
        "a region of several rows": sum(any(r.size > 1 for r in given) for _, _, given in accounts),
        "more rows than occurrences for the value 0": sum(sum(r.zeros for r in given) > sum(r.end == 0 for r in given) for _, _, given in accounts),
    }
    for name, number in (shapes | ends).items():
        ensure(number > 0, f"nothing was drawn with {name}")
    ensure(all(r.end != "waiting" for s, fuel, given in accounts if fuel == s.start.count(None) for r in given), "enough fuel isn't enough")
    lines = [equations(sample, fuel, given, f"key{i}") for i, (sample, fuel, given) in enumerate(accounts)]
    (root / "made" / "Compared.agda").write_text(HEAD + "".join(lines))
    accept(root, "made/Compared.agda")
    said = [f"compared: {len(samples)} programs, {len(accounts)} searches, {sum(line.count('refl') for line in lines)} equations"]
    said += [f"  programs with {name}: {number}" for name, number in shapes.items()]
    said += [f"  searches with {name}: {number}" for name, number in ends.items()]

    # An account that is wrong in one respect must be refused. `x` is read twice on one way, and `y` on the other only.
    program = Read(0, Read(0, Leaf(0), Leaf(1)), Read(1, Dead(), Leaf(0)))
    sample = Sample(program, (None, None), ((), (False,)))
    right, short = account(program, sample.start, 2), account(program, sample.start, 1)
    faults: dict[str, tuple[int, tuple[Region, ...], tuple[Region, ...]]] = {
        "an unread bit is taken as `false`": (2, right, tuple(replace(r, known=tuple(k or False for k in r.known)) for r in right)),
        "each path counts as one row": (2, right, tuple(replace(r, size=1) for r in right)),
        "a failure is left out": (2, right, tuple(r for r in right if r.end != "failure")),
        "a path that was stopped is left out": (1, short, tuple(r for r in short if r.end != "waiting")),
        "a path that was stopped counts as a failure": (1, short, tuple(replace(r, end="failure") if r.end == "waiting" else r for r in short)),
        "the paths come in the other order": (2, right, right[::-1]),
        "the second read of a bit goes both ways": (2, right, (right[0], replace(right[0], end=1), *right[1:])),
    }
    for name, (fuel, true, wrong) in faults.items():
        ensure(wrong != true, f"no fault: {name}")
        (root / "made" / "Compared.agda").write_text(HEAD + equations(sample, fuel, true, "key"))
        accept(root, "made/Compared.agda")
        (root / "made" / "Compared.agda").write_text(HEAD + equations(sample, fuel, wrong, "key"))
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
    shutil.copytree(HERE / "clients" / "CA15B", root / "clients" / "CA15B", ignore=shutil.ignore_patterns("_build"))
    shutil.copytree(HERE / "test" / "refused" / "CA15B", root / "refused" / "CA15B")
    (root / "made").mkdir()
    (root / "ca15b.agda-lib").write_text("name: ca15b\ninclude: src clients refused made\nflags: --safe -W error\n")


def roots(root: Path, record: bool) -> list[str]:
    said: list[str] = []
    closure: list[str] = []
    for name in ROOTS:
        accept(root, "--dependency-graph=graph.dot", f"clients/CA15B/{name}.agda")
        graph = (root / "graph.dot").read_text()
        reached = sorted({line.split('"')[1] for line in graph.splitlines() if '[label="' in line})
        ensure(f"CA15B.{name}" in reached, f"the graph of {name} doesn't show {name}")
        ours = [module for module in reached if not module.startswith("Agda.")]
        for module in ours:
            files = [file for part in ("src", "clients") if (file := root / part / (module.replace(".", "/") + ".agda")).exists()]
            ensure(len(files) == 1, f"{name} reaches {module}, which is in {len(files)} files")
            options = [line for line in files[0].read_text().splitlines() if "OPTIONS" in line]
            ensure(options == [OPTIONS], f"{name} reaches {module}, whose options are {options}")
        closure += [f"{name} {module}" for module in reached]
        said.append(f"{name}: accepted, reaches {len(ours)} modules of ours, all --safe --cubical-compatible, "
                    f"and {len(reached) - len(ours)} builtin ones")
    recorded = HERE / "ca15b" / "closure.txt"
    if record:
        recorded.write_text("\n".join(closure) + "\n")
    ensure(recorded.read_text().splitlines() == closure, "a root reaches other modules than closure.txt records")

    files = sorted((root / "refused" / "CA15B").glob("*.agda"))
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
    print("ca15b: passed")


if __name__ == "__main__":
    main()
