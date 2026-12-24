#!/usr/bin/env python3
"""Step CA12D: the direct solver and its reference compiled, compared with an independent account
(doc/reports/REPORT-CA12D.md). Run by hand; the study's check covers agda/clients/CA12D and agda/test/refused/CA12D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca12d/run.py check'     everything below, against the recorded table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca12d/run.py record'    the same, but write agda/ca12d/recorded.txt

The account here walks the two draws itself and tests each pair, with t, b and c in a small grid and at every fuel. The
program must print the same for the reference, the replay and the mathematical interface. Four faulty accounts must each
differ from it somewhere. Then the pairs tried and the bytes allocated are tabulated. No time is measured.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import shutil
import subprocess
import sys
import tempfile
from ast import literal_eval
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca12d" / "recorded.txt"
BOUND: Final = 6                   # the grid: b and c from 0 to this, t from 0 to b + 2c + 1, fuel from 0 to b + c + 1
NAMED: Final = ((120, 120, 60, 90), (120, 120, 60, 121), (120, 120, 60, 180), (241, 120, 60, 90), (241, 120, 60, 180))

Pair = tuple[int, int]


def fail(message: str) -> NoReturn:
    raise SystemExit(f"ca12d: {message}")


@dataclass(frozen=True)
class Query:
    t: int
    b: int
    c: int
    fuel: int


@dataclass(frozen=True)
class Seen:
    """What a search with this fuel returns, and how many pairs it tests."""
    status: str
    answers: tuple[Pair, ...]
    tested: int


# ---------------------------------------------------------------------------------------------------------------------
# The independent account. It draws: a bound of 0 is free, any other choice costs 1 whichever way it goes.

def draw(bound: int, fuel: int) -> tuple[list[tuple[int, int]], bool]:
    """The numbers drawn, each with the fuel that is left, and whether the draw came to its end."""
    drawn: list[tuple[int, int]] = []
    while bound > 0:
        if fuel == 0:
            return drawn, False
        fuel -= 1
        drawn.append((bound, fuel))
        bound -= 1
    return [*drawn, (0, fuel)], True


def walked(q: Query, pays: Callable[[int, int, int], bool] = lambda t, x, y: x + 2 * y == t) -> Seen:
    firsts, whole = draw(q.b, q.fuel)
    answers: list[Pair] = []
    tested = 0
    for x, left in firsts:
        seconds, ended = draw(q.c, left)
        whole = whole and ended
        tested += len(seconds)
        answers += [(x, y) for y, _ in seconds if pays(q.t, x, y)]
    return Seen("exhausted" if whole else "cut", tuple(answers), tested)


# Accounts that are wrong in one thing each. The grid has to notice them.

def lenient(q: Query) -> Seen:
    return walked(q, lambda t, x, y: max(t - (x + 2 * y), 0) == 0)


def reversed_order(q: Query) -> Seen:
    seen = walked(q)
    return Seen(seen.status, seen.answers[::-1], seen.tested)


def free_zeros(q: Query) -> Seen:
    seen = walked(q)
    every = walked(Query(q.t, q.b, q.c, q.b + q.c)).answers
    return Seen(seen.status, tuple(v for v in every if q.b + q.c - q.t + v[1] <= q.fuel), seen.tested)


def finished_early(q: Query) -> Seen:
    seen = walked(q)
    every = walked(Query(q.t, q.b, q.c, q.b + q.c)).answers
    return Seen("exhausted" if seen.answers == every else "cut", seen.answers, seen.tested)


FAULTS: Final = {"a truncated test": lenient, "the other order": reversed_order,
                 "a price without its two last terms": free_zeros, "finished when all solutions are there": finished_early}


# ---------------------------------------------------------------------------------------------------------------------
# Building and running

def build(root: Path) -> Path:
    for part in ("src", "clients", "ca12d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca12d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return root / "out" / "Main"


def ask(program: Path, requests: list[str]) -> tuple[list[str], int]:
    """One line for each request, and the bytes allocated by the whole run."""
    with tempfile.TemporaryDirectory() as name:
        numbers = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", "-M2g", f"-t{numbers}", "--machine-readable", "-RTS"],
                              input="\n".join(requests), capture_output=True, text=True, timeout=60)
        if done.returncode != 0:
            fail(f"the program stopped: {done.stderr}")
        table: dict[str, str] = dict(literal_eval("\n".join(numbers.read_text().splitlines()[1:])))
    printed = done.stdout.splitlines()
    if len(printed) != len(requests):
        fail(f"{len(requests)} requests, {len(printed)} lines")
    return printed, int(table["bytes allocated"])


def rendered(head: str, answers: tuple[Pair, ...]) -> str:
    return " ".join([head, *(f"({x},{y})" for x, y in answers)])


def grid() -> Iterator[Query]:
    for b in range(BOUND + 1):
        for c in range(BOUND + 1):
            for t in range(b + 2 * c + 2):
                for fuel in range(b + c + 2):
                    yield Query(t, b, c, fuel)


def compare(program: Path) -> str:
    queries = [*grid(), *(Query(*n) for n in NAMED)]
    requests = [f"{kind} {q.t} {q.b} {q.c}" + ("" if kind == "m" else f" {q.fuel}") for q in queries for kind in "wsmn"]
    printed, _ = ask(program, requests)
    cuts_complete = cuts_impossible = 0
    noticed = dict.fromkeys(FAULTS, 0)
    for index, q in enumerate(queries):
        seen, every = walked(q), walked(Query(q.t, q.b, q.c, q.b + q.c)).answers
        search = rendered(seen.status, seen.answers)
        solved = rendered("solutions", every) if every else "impossible"
        wanted = [search, search, solved, f"{seen.tested} {len(every)}"]
        got = printed[4 * index:4 * index + 4]
        if got != wanted:
            fail(f"{q}: the program prints {got}; expected {wanted}")
        cuts_complete += seen.status == "cut" and bool(every) and seen.answers == every
        cuts_impossible += seen.status == "cut" and not every
        for name, fault in FAULTS.items():
            wrong = fault(q)
            noticed[name] += rendered(wrong.status, wrong.answers) != got[0]
    for name, count in noticed.items():
        if count == 0:
            fail(f"nothing in the grid tells {name} from the program")
    if not cuts_complete or not cuts_impossible:
        fail("the grid lacks a kind of cut")
    return "\n".join([
        f"compared: {len(queries)} queries, in list, order and status, for the reference, the replay and the solver",
        f"cut with every solution returned: {cuts_complete}; cut with no solution to return: {cuts_impossible}",
        *(f"noticed: {name}, in {count} queries" for name, count in noticed.items())])


def tabulate(program: Path) -> str:
    """Allocation, less that of a run which refuses its only request. Two runs have to agree."""
    def allocated(request: str) -> int:
        first, second = ask(program, [request])[1], ask(program, [request])[1]
        if abs(first - second) > 1000:
            fail(f"{request}: {first} and {second} bytes allocated")
        return first
    idle = allocated("-")
    rows = [f"{'t':>4} {'b':>4} {'c':>4} {'fuel':>5}  {'status':<9} {'answers':>7} {'tested':>7} {'looked at':>9} {'draws, kB':>10} {'interval, kB':>12}"]
    for t, b, c, fuel in NAMED:
        seen = walked(Query(t, b, c, fuel))
        tried, candidates = ask(program, [f"n {t} {b} {c} {fuel}"])[0][0].split()
        draws, direct = (round((allocated(f"{kind} {t} {b} {c} {fuel}") - idle) / 1000) for kind in "ws")
        rows.append(f"{t:>4} {b:>4} {c:>4} {fuel:>5}  {seen.status:<9} {len(seen.answers):>7} {tried:>7} {candidates:>9} {draws:>10} {direct:>12}")
    return "\n".join(rows)


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name))
        report = compare(program) + "\n\n" + tabulate(program) + "\n"
    print(report, end="")
    if command == "record":
        RECORDED.write_text(report)
    elif report != RECORDED.read_text():
        fail(f"this isn't what {RECORDED.name} says")


if __name__ == "__main__":
    main()
