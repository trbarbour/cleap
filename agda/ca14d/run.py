#!/usr/bin/env python3
"""Step CA14D: the direct answer and its reference compiled, compared with an account that shares no code with them
(doc/reports/REPORT-CA14D.md). Run by hand; the study's check covers agda/clients/CA14D and agda/test/refused/CA14D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca14d/run.py check'     everything below, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca14d/run.py record'    the same, but write agda/ca14d/recorded.txt

The account spends the fuel unit by unit over both draws, for b and c up to 6, every t up to one past b + c and every fuel up
to b + c + 1, and for a few greater numbers. It knows no price and no interval. Four faulty accounts must each be noticed. No
time is measured. Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca14d" / "recorded.txt"
BOUND: Final = 6
GREATER: Final = tuple((t, 40, 30, fuel) for t in (0, 1, 30, 31, 40, 41, 69, 70, 71) for fuel in (0, 29, 30, 31, 39, 40, 41, 42, 69, 70))

Pair = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca14d: {message}")


@dataclass(frozen=True)
class Query:
    t: int
    b: int
    c: int
    fuel: int


@dataclass(frozen=True)
class Seen:
    ended: bool
    pairs: list[Pair]

    def printed(self) -> str:
        return " ".join(["exhausted" if self.ended else "cut", *(f"({x},{y})" for x, y in self.pairs)])


def draw(bound: int, fuel: int) -> Iterator[Pair | None]:
    """The numbers from `bound` down to 0, each with the fuel that is left; None where it runs out. 0 comes free after 1."""
    for n in range(bound, 0, -1):
        if fuel == 0:
            yield None
            return
        fuel -= 1
        yield n, fuel
    yield 0, fuel


def look(q: Query) -> Seen:
    ended, pairs = True, list[Pair]()
    for first in draw(q.b, q.fuel):
        if first is None:
            ended = False
            continue
        x, left = first
        for second in draw(q.c, left):
            if second is None:
                ended = False
            elif x + second[0] == q.t:
                pairs.append((x, second[0]))
    return Seen(ended, pairs)


def shape(q: Query, pairs: list[Pair]) -> str:
    """The shape that these answers should have. It is read off the answers, and says nothing about how to find them."""
    ys = [y for _, y in pairs]
    if not ys:
        return "none = 0"
    if len(ys) == 1:
        return f"one {ys[0]} = 1"
    if ys == list(range(ys[0], ys[-1] + 1)):
        return f"span {ys[0]} {ys[-1]} = {len(ys)}"
    if ys == [0, q.t]:
        return f"ends {q.t} = 2"
    fail(f"{q}: no shape for {ys}")


# ---------------------------------------------------------------------------------------------------------------------
# Accounts with a fault each

def every(q: Query) -> list[Pair]:
    return look(Query(q.t, q.b, q.c, q.b + q.c)).pairs


def stops_early(q: Query, seen: Seen) -> list[Pair]:
    kept = list[Pair]()
    for pair in every(q):
        if pair not in seen.pairs:
            break
        kept.append(pair)
    return kept


def fills_the_gap(q: Query, seen: Seen) -> list[Pair]:
    ys = [y for _, y in seen.pairs]
    return [(x, y) for x, y in every(q) if ys and ys[0] <= y <= ys[-1]]


def both_ends_at_zero(q: Query, seen: Seen) -> list[Pair]:
    return seen.pairs * 2 if q.t == 0 else seen.pairs


FAULTS: Final[dict[str, Callable[[Query, Seen], list[Pair]]]] = {
    "stopping at the first payment that is too dear": stops_early,
    "all between two affordable ends": fills_the_gap,
    "both ends counted at t = 0": both_ends_at_zero}


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path) -> Path:
    for part in ("src", "clients", "ca14d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "Main.agda"], cwd=root / "ca14d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return root / "out" / "Main"


def ask(program: Path, requests: list[str]) -> list[str]:
    done = subprocess.run([str(program)], input="\n".join(requests), capture_output=True, text=True, timeout=100)
    lines = done.stdout.splitlines()
    if done.returncode != 0 or len(lines) != len(requests):
        fail(f"{len(requests)} requests, {len(lines)} lines: {done.stderr}")
    return lines


def compare(program: Path) -> str:
    queries = [Query(t, b, c, fuel) for b in range(BOUND + 1) for c in range(BOUND + 1) for t in range(b + c + 2) for fuel in range(b + c + 2)]
    queries += [Query(*numbers) for numbers in GREATER]
    printed = ask(program, [f"{kind} {q.t} {q.b} {q.c} {q.fuel}" for q in queries for kind in "rdn"])
    shapes, noticed = Counter[str](), Counter[str]()
    complete = vacant = 0
    for index, q in enumerate(queries):
        seen = look(q)
        want = [seen.printed(), seen.printed(), shape(q, seen.pairs)]
        got = printed[3 * index:3 * index + 3]
        if got != want:
            fail(f"{q}: the program prints {got}; expected {want}")
        shapes[want[2].split()[0]] += 1
        complete += not seen.ended and bool(seen.pairs) and seen.pairs == every(q)
        vacant += not seen.ended and not every(q)
        for name, fault in FAULTS.items():
            noticed[name] += fault(q, seen) != seen.pairs
        noticed["ended as soon as all payments are there"] += (seen.pairs == every(q)) != seen.ended
    if len(shapes) != 4 or not complete or not vacant or any(noticed[name] == 0 for name in [*FAULTS, "ended as soon as all payments are there"]):
        fail(f"the queries leave something out: {shapes}, {noticed}")
    malformed = ["r 1 1 1", "d 1 1 1 1 1", "x 1 1 1 1", "n -1 1 1 1"]
    if set(ask(program, malformed)) != {"not a request"}:
        fail("a malformed request is taken")
    return "\n".join([
        f"compared: {len(queries)} queries, in list, order, status, shape and count, for the draws and the direct answer",
        "shapes: " + ", ".join(f"{name} {shapes[name]}" for name in ("none", "one", "span", "ends")),
        f"cut with every payment returned: {complete}; cut with no payment to return: {vacant}",
        *(f"noticed: {name}, in {count} queries" for name, count in noticed.items()),
        f"refused: {len(malformed)} malformed requests"]) + "\n"


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in ("check", "record"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        report = compare(build(Path(name)))
    print(report, end="")
    if sys.argv[1] == "record":
        RECORDED.write_text(report)
    elif report != RECORDED.read_text():
        fail(f"this isn't what {RECORDED.name} says")


if __name__ == "__main__":
    main()
