#!/usr/bin/env python3
"""Step CA38G: what the direct count pays for, compiled (doc/reports/REPORT-CA38G.md). Run by hand; the study's check covers agda/clients/CA38G and
agda/test/refused/CA38G.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38g/run.py check'      the lists of paid choices, against a model and the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38g/run.py record'     the same, but write agda/ca38g/recorded.txt

The requests are explained in agda/clients/CA38G/Program.agda. The model is CA37G's, in Python: it knows the tuples of each block and notes for which set of
blocks each solve is. The number of tuples that a set shares is counted here from the tuples again. In the model the newest block is 0, in Agda the oldest one.
"""
import random
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator, Sequence
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn, Protocol

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca38g" / "recorded.txt"
type Members = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38g: {message}")


class Family(Protocol):
    @property
    def positions(self) -> int: ...
    @property
    def blocks(self) -> tuple[object, ...]: ...


class Account(Protocol):
    family: Family
    everyone: range
    shared: Callable[[Members], int]
    union: int


class Model(Protocol):
    paid: list[Members]
    members: list[Members]
    low: int
    high: int
    number: int | None
    def turn(self, budget: int) -> None: ...
    def told(self) -> list[int]: ...


class Program(Protocol):
    path: Path
    def ask(self, requests: list[str], counts: Path) -> list[str]: ...


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
_step = landed("ca37g")
new_account: Final[Callable[[Family, bool], Account]] = _step.new_account
held_out: Final[Callable[[random.Random, int], Iterator[Account]]] = _step.held_out
small: Final[Callable[[random.Random], Iterator[Family]]] = _step.small
with_more: Final[Callable[[random.Random, Account], Account]] = _step.with_more
new_model: Final[Callable[[Account], Model]] = _step.Model
asked_all: Final[Callable[[Program, Sequence[str]], list[str]]] = _step.asked_all
request: Final[Callable[[str, Family, Sequence[int]], str]] = _step.request
new_block: Final[Callable[[int, Members, tuple[object, ...]], object]] = _step.new_block
new_family: Final[Callable[[int, tuple[object, ...]], Family]] = _step.new_family
fixed: Final[Callable[[int, int], object]] = _step.fixed


# ---------------------------------------------------------------------------------------------------------------------
# What is asked

def few_tuples(draw: random.Random, many: int) -> Iterator[Account]:
    """Three to six blocks on one or two bits, so that the limits often meet early, and blocks are often equal"""
    for _ in range(many):
        width = draw.choice((1, 2))
        ones = [new_block(width, tuple(range(width)), tuple(fixed(x, draw.randrange(2)) for x in range(width) if draw.random() < .6)) for _ in range(draw.randrange(3, 7))]
        yield new_account(new_family(width, tuple(ones)), True)


def divided(draw: random.Random) -> list[int]:
    return [draw.choice((0, 1, 1, 2, 3, 5, 20, 1000)) for _ in range(draw.randrange(1, 9))]


# ---------------------------------------------------------------------------------------------------------------------
# Compared

COLUMNS: Final = ("families", "solves of one turn", "that find nothing", "solves of the turns", "families whose turns pay less")


def compared(program: Program) -> list[str]:
    draw = random.Random(3801)
    later = list(held_out(random.Random(3802), 1000))
    groups = (("CA35F's comparison", [new_account(f, True) for f in small(random.Random(3803))]), ("3 to 6 blocks on one or two bits", list(few_tuples(random.Random(3804), 2000))),
              ("5 to 9 blocks, of which some four share a tuple", later), ("the same, with repeated blocks and an empty one", [with_more(draw, of) for of in later[:500]]))
    lines = ["the model pays for the same choices of blocks in the same order, and each has the number of tuples that the model counts; no choice comes twice",
             "the credit in turns never pays more than at once, its limits are never wider, and if it pays less, they have met",
             " | ".join(["families of", *COLUMNS])]
    seen = Counter[str]()
    for title, asked in groups:
        turns = [divided(draw) for _ in asked]
        counts = Counter[str]()
        for of, gs, line in zip(asked, turns, asked_all(program, [request("T", of.family, gs) for of, gs in zip(asked, turns, strict=True)]), strict=True):
            got = [int(n) for n in line.split()]
            parts, whole = new_model(of), new_model(of)
            for g in gs:
                parts.turn(g)
            whole.turn(sum(gs))
            count = len(of.everyone)
            log = [n for p in whole.paid for n in (sum(1 << (count - 1 - m) for m in p), of.shared(p))]
            # The log doesn't ask whether the limits meet at the beginning.
            if whole.low == whole.high and not whole.paid:
                seen["limits that meet at the beginning"] += 1
                log = got[8:]
            if got != [*parts.told(), *whole.told(), *log]:
                fail(f"{request('T', of.family, gs)}: {got}, and the model says {[*parts.told(), *whole.told(), *log]}")
            choices = got[8::2]
            if len(set(choices)) != len(choices) or any(c.bit_count() < 2 for c in choices):
                fail(f"{request('T', of.family, gs)}: a choice comes twice, or has one block only: {choices}")
            if parts.paid != whole.paid[:len(parts.paid)] or parts.low < whole.low or parts.high > whole.high or len(parts.paid) < len(whole.paid) and parts.low != parts.high:
                fail(f"{request('T', of.family, gs)}: {parts.told()} in turns, and {whole.told()} at once")
            seen["entries for four blocks or more"] += sum(c.bit_count() > 3 for c in choices)
            seen["budgets that end before the work"] += whole.number is None
            for name, amount in zip(COLUMNS, (1, len(whole.paid), whole.told()[3], len(parts.paid), len(parts.paid) < len(whole.paid)), strict=True):
                counts[name] += amount
        lines.append(" | ".join([title, *(str(counts[c]) for c in COLUMNS)]))
    if not all(seen.values()) or len(seen) != 3:
        fail(f"the cases are too weak: {seen}")
    wrong = ["T", "T 0", "T 0 0 0 0", "T 0 0 0 1 5 1 1 1 0 0", "D 0 0 0 0 1 1 1 0 0"]
    if refused := [r for r in program.ask(wrong, program.path.parent / "wrong.tix") if r != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [*lines, *(f"{name}: {n}" for name, n in seen.items()), f"refused: {len(wrong)} malformed requests"]


def build(root: Path) -> Program:
    for part in ("src", "clients", "ca38g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "--ghc-flag=-fhpc", "Main.agda"], cwd=root / "ca38g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    made: Program = _step.new_program(root / "out" / "Main", root / "ca38g" / ".hpc")
    return made


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                report = "\n".join(compared(build(Path(name)))) + "\n"
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says: {report}")
            print("ca38g: ok")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
