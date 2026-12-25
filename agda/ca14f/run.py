#!/usr/bin/env python3
"""Step CA14F: the selection by rank and the labelled reference compiled, compared with an account that shares no code with
them (doc/reports/REPORT-CA14F.md). Run by hand; the study's check covers agda/clients/CA14F and agda/test/refused/CA14F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca14f/run.py check'     everything below, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca14f/run.py record'    the same, but write agda/ca14f/recorded.txt

The account spends the fuel unit by unit over both draws and writes down each decision. A rank is a place in its list without
a budget, and the charge is t and the fuel that it saw being spent. It knows no interval, no formula for a charge and none for
a label. The grid has b and c up to 5, every t up to one past b + 2c, every fuel up to b + c + 1, and every rank up to one
past the last. Four faulty accounts must each be noticed. No time is measured. Needs `agda` of the study's pin on the PATH,
and works on a copy.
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
RECORDED: Final = HERE / "ca14f" / "recorded.txt"
BOUND: Final = 5
GREATER: Final = tuple((t, 40, 20, fuel) for t in (0, 1, 39, 40, 41, 79, 80, 81) for fuel in (0, 20, 21, 40, 41, 42, 59, 60))
MALFORMED: Final = ("s 1 1 1 1", "l 1 1 1 1 1", "g 1 1 1", "x 1 1 1 1")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca14f: {message}")


@dataclass(frozen=True)
class Query:
    t: int
    b: int
    c: int
    fuel: int


@dataclass(frozen=True)
class Occurrence:
    x: int
    y: int
    label: str
    spent: int

    def printed(self) -> str:
        return f"({self.x},{self.y}):{self.label}"


@dataclass(frozen=True)
class Seen:
    ended: bool
    found: list[Occurrence]

    def printed(self, show: Callable[[Occurrence], str]) -> str:
        return " ".join(["exhausted" if self.ended else "cut", *map(show, self.found)])


def draw(bound: int, fuel: int) -> Iterator[tuple[int, str, int] | None]:
    """Each number from `bound` down to 0 with its decisions and the fuel that is left; None where the fuel runs out."""
    label = ""
    for n in range(bound, 0, -1):
        if fuel == 0:
            yield None
            return
        fuel -= 1
        yield n, label + "0", fuel
        label += "1"
    yield 0, label, fuel


def walked(q: Query) -> Seen:
    ended, found = True, []
    for first in draw(q.b, q.fuel):
        if first is None:
            ended = False
            continue
        x, one, left = first
        for second in draw(q.c, left):
            if second is None:
                ended = False
                continue
            y, two, rest = second
            if x + 2 * y == q.t:
                found.append(Occurrence(x, y, one + two, q.fuel - rest))
    return Seen(ended, found)


def selected(q: Query, whole: list[Occurrence], rank: int) -> str:
    if rank >= len(whole):
        return "beyond"
    o = whole[rank]
    if o.spent > q.fuel:
        return f"dear {o.spent - q.fuel}"
    return f"chosen {q.t + o.spent} {o.printed()}"


# Accounts that are wrong in one thing each. The grid has to notice them.

def from_one(q: Query, whole: list[Occurrence], rank: int) -> str:
    return selected(q, whole, rank - 1) if rank > 0 else "beyond"


def dear_is_absent(q: Query, whole: list[Occurrence], rank: int) -> str:
    said = selected(q, whole, rank)
    return "beyond" if said.startswith("dear") else said


def other_end(q: Query, whole: list[Occurrence], rank: int) -> str:
    return selected(q, whole[::-1], rank)


def paid_zero(q: Query, whole: list[Occurrence], rank: int) -> str:
    """0 costs one unit more, as if it had to be taken."""
    dearer = [Occurrence(o.x, o.y, o.label, o.spent + (o.x == 0) + (o.y == 0)) for o in whole]
    return selected(q, dearer, rank)


FAULTS: Final = {"ranks counted from 1": from_one, "above budget told as out of range": dear_is_absent,
                 "ranks counted from the other end": other_end, "a zero that isn't free": paid_zero}


def grid() -> Iterator[Query]:
    for b in range(BOUND + 1):
        for c in range(BOUND + 1):
            for t in range(b + 2 * c + 2):
                for fuel in range(b + c + 2):
                    yield Query(t, b, c, fuel)
    for numbers in GREATER:
        yield Query(*numbers)


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca14f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "Main.agda"], cwd=root / "ca14f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return root / "out" / "Main"


def ask(program: Path, requests: list[str]) -> list[str]:
    done = subprocess.run([str(program)], input="\n".join(requests), capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"the program stopped: {done.stderr}")
    printed = done.stdout.splitlines()
    if len(printed) != len(requests):
        fail(f"{len(requests)} requests, {len(printed)} lines")
    return printed


def compare(program: Path) -> str:
    requests: list[str] = []
    wanted: list[str] = []
    said, noticed = Counter[str](), Counter[str]()
    queries = complete = 0
    for q in grid():
        queries += 1
        seen, whole = walked(q), walked(Query(q.t, q.b, q.c, q.b + q.c)).found
        complete += not seen.ended and bool(whole) and len(seen.found) == len(whole)
        numbers = f"{q.t} {q.b} {q.c} {q.fuel}"
        requests += [f"l {numbers}", f"g {numbers}"]
        wanted += [seen.printed(Occurrence.printed), seen.printed(lambda o: f"({o.x},{o.y})")]
        for rank in range(len(whole) + 2):
            requests.append(f"s {numbers} {rank}")
            wanted.append(selected(q, whole, rank))
            said[wanted[-1].split()[0]] += 1
            # The same occurrence has the same place in the list under the budget.
            if wanted[-1].startswith("chosen") and seen.found[rank].printed() != whole[rank].printed():
                fail(f"{q}: rank {rank} has another place under the budget")
            for name, fault in FAULTS.items():
                noticed[name] += fault(q, whole, rank) != wanted[-1]
    for request, got, want in zip(requests, ask(program, requests), wanted, strict=True):
        if got != want:
            fail(f"{request}: the program prints {got}; expected {want}")
    if refused := [line for line in ask(program, list(MALFORMED)) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    for name in FAULTS:
        if noticed[name] == 0:
            fail(f"nothing in the grid tells {name} from the program")
    if not complete:
        fail("the grid lacks a complete list under a cut")
    return "\n".join([
        f"compared: {queries} queries, in payment, label, order and status, for the labelled reference and the generated program",
        f"selected: {said.total()} ranks: chosen {said['chosen']}, dear {said['dear']}, beyond {said['beyond']}",
        f"cut with every payment returned: {complete}",
        *(f"noticed: {name}, at {noticed[name]} ranks" for name in FAULTS),
        f"refused: {len(MALFORMED)} malformed requests"]) + "\n"


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        report = compare(build(Path(name)))
    print(report, end="")
    if command == "record":
        RECORDED.write_text(report)
    elif report != RECORDED.read_text():
        fail(f"this isn't what {RECORDED.name} says")


if __name__ == "__main__":
    main()
