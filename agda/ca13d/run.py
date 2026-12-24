#!/usr/bin/env python3
"""Step CA13D: the affordable interval, compiled and compared with an enumeration that shares no code with it
(doc/reports/REPORT-CA13D.md). Run by hand; the study's check covers agda/clients/CA13D and agda/test/refused/CA13D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca13d/run.py check'

Needs `agda` of the study's pin on the PATH, and works on a copy. It takes no times: the operations that it prints are counted
by CA13D.Cost.
"""
import os
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
BATCH: Final = 2000             # requests for one run of the program
Pair = tuple[int, int]
Priced = tuple[int, Pair]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca13d: {message}")


@dataclass(frozen=True)
class Case:
    worth: int
    t: int
    b: int
    c: int
    fuel: int

    def __post_init__(self) -> None:
        if self.worth < 1 or min(self.t, self.b, self.c, self.fuel) < 0:
            fail(f"not a request: {self}")

    def request(self, what: str) -> str:
        return f"{what} {self.worth - 2} {self.t} {self.b} {self.c} {self.fuel}"


# ---------------------------------------------------------------------------------------------------------------------
# The enumeration. It spends the budget unit by unit over both bounds, and neither solves for x nor uses a formula for prices.

def draw(bound: int) -> Iterator[Pair]:
    """The numbers from `bound` down to 0, each with the units spent before it."""
    spent = 0
    for n in range(bound, 0, -1):
        spent += 1
        yield n, spent
    yield 0, spent


def paths(worth: int, t: int, b: int, c: int) -> list[tuple[int, Pair | None]]:
    """Every path in the order of the search: the units it spends, and its pair or None if the test rejects it."""
    return [(p + r, (x, y) if x + worth * y == t else None) for x, p in draw(b) for y, r in draw(c)]


@dataclass(frozen=True)
class Seen:
    """What the enumeration found for one request."""
    ended: bool
    bought: list[Pair]
    every: list[Priced]

    def printed(self) -> str:
        return "".join(["exhausted" if self.ended else "cut", *(f" ({x},{y})" for x, y in self.bought)])

    def span(self) -> str:
        ys = [y for _, y in self.bought]
        if ys != list(range(ys[0], ys[0] + len(ys)) if ys else []):
            fail(f"not an interval: {ys}")
        return f"{ys[0]} {ys[-1]} {len(ys)}" if ys else "none"


def look(case: Case, found: list[tuple[int, Pair | None]]) -> Seen:
    every = [(price, pair) for price, pair in found if pair is not None]
    return Seen(all(price <= case.fuel for price, _ in found), [pair for price, pair in every if price <= case.fuel], every)


# ---------------------------------------------------------------------------------------------------------------------
# Accounts with a fault each, to see that the comparison would notice

def linear_only(case: Case, seen: Seen) -> str:
    """The end by division alone, without the units for the numbers that aren't 0."""
    left = case.t + case.fuel - case.b - case.c
    ys = [y for _, (_, y) in seen.every if y * (case.worth - 1) <= left]
    return f"{ys[0]} {ys[-1]} {len(ys)}" if ys else "none"


def without_ties(case: Case, seen: Seen) -> str:
    """One solution for each price."""
    ys: list[int] = []
    before = -1
    for price, (_, y) in seen.every:
        if before < price <= case.fuel:
            ys.append(y)
        before = price
    return f"{ys[0]} {ys[-1]} {len(ys)}" if ys else "none"


def rounded_down(case: Case, seen: Seen) -> str:
    """The first solution by a quotient that is rounded down."""
    if not seen.bought:
        return "none"
    first, last = max(0, case.t - case.b) // case.worth, seen.bought[-1][1]
    return f"{first} {last} {last - first + 1}"


def ended_by_count(case: Case, seen: Seen) -> str:
    """Called finished as soon as every solution is there."""
    return Seen(len(seen.bought) == len(seen.every), seen.bought, seen.every).printed()


SPAN_FAULTS: Final[dict[str, Callable[[Case, Seen], str]]] = {
    "the end by division alone": linear_only, "one of two equal prices": without_ties, "the first rounded down": rounded_down}


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path) -> Path:
    for part in ("src", "clients", "ca13d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    command = ["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"]
    done = subprocess.run(command, cwd=root / "ca13d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return root / "out" / "Main"


def ask(program: Path, requests: list[str]) -> list[str]:
    def batch(start: int) -> list[str]:
        some = requests[start:start + BATCH]
        done = subprocess.run([program], input="".join(f"{r}\n" for r in some), capture_output=True, text=True, timeout=300)
        lines = done.stdout.splitlines()
        if done.returncode != 0 or len(lines) != len(some):
            fail(f"{len(some)} requests from '{some[0]}' on give {len(lines)} lines: {done.stderr[:300]}")
        return lines
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        return [line for lines in pool.map(batch, range(0, len(requests), BATCH)) for line in lines]


def small_cases() -> dict[Case, Seen]:
    found: dict[Case, Seen] = {}
    for worth in range(2, 7):
        size = 6 if worth == 2 else 4
        for b in range(size + 1):
            for c in range(size + 1):
                for t in range(b + worth * c + 2):
                    every = paths(worth, t, b, c)
                    for fuel in range(b + c + 2):
                        case = Case(worth, t, b, c, fuel)
                        found[case] = look(case, every)
    for t in (0, 1, 119, 120, 121, 239, 240, 241):
        every = paths(2, t, 120, 60)
        for fuel in (0, 1, 59, 60, 61, 62, 90, 119, 120, 121, 179, 180, 181):
            case = Case(2, t, 120, 60, fuel)
            found[case] = look(case, every)
    return found


def compare(program: Path, found: dict[Case, Seen]) -> int:
    """The compiled program against the enumeration. Returns the most operations that a span took."""
    cases = list(found)
    most = 0
    for case, line in zip(cases, ask(program, [case.request("i") for case in cases])):
        span, _, ticks = line.partition(" in ")
        if span != found[case].span():
            fail(f"{case}: the span is '{span}'; the enumeration finds '{found[case].span()}'")
        most = max(most, int(ticks))
    for what in "amg":
        some = [case for case in cases if what != "g" or case.worth == 2]
        if what == "g":         # the generated program's guard is slow, so of the great bounds it gets four
            some = [case for case in some if case.b < 120 or (case.t, case.fuel) in ((120, 90), (120, 120), (120, 121), (241, 180))]
        for case, line in zip(some, ask(program, [case.request(what) for case in some])):
            if line != found[case].printed():
                fail(f"'{case.request(what)}' prints '{line[:200]}'; the enumeration finds '{found[case].printed()[:200]}'")
        print(f"check: {len(some)} outcomes as enumerated, from {dict(a='the span', m='the two draws', g='the generated change')[what]}")
    return most


def great(program: Path) -> int:
    """Numbers of 20 to 40 digits. Nothing is enumerated: the ends are tested for being ends."""
    cases = [Case(worth, 10 ** e + 7, 10 ** e // 3 + k, 10 ** e // 2 + 1, 10 ** e * f // 4)
             for worth in (2, 3, 10) for e in (20, 40) for k in (0, 1, 2) for f in range(5)]

    def bought(case: Case, y: int) -> bool:
        x = case.t - case.worth * y
        if not (0 <= x <= case.b and 0 <= y <= case.c):
            return False
        return (case.b - x + (x > 0)) + (case.c - y + (y > 0)) <= case.fuel

    most = spans = 0
    for case, line in zip(cases, ask(program, [case.request("i") for case in cases])):
        span, _, ticks = line.partition(" in ")
        most = max(most, int(ticks))
        first = max(0, -((case.b - case.t) // case.worth))
        if span == "none":
            if bought(case, first):
                fail(f"{case}: no span, but {first} coins are affordable")
            continue
        spans += 1
        a, last, count = map(int, span.split())
        if a != first or not bought(case, a) or not bought(case, last) or bought(case, last + 1) or count != last - a + 1:
            fail(f"{case}: wrong ends in '{line}'")
    if not 0 < spans < len(cases):
        fail("the great numbers don't have both kinds")
    print(f"check: {len(cases)} requests with numbers of 20 to 40 digits: {spans} spans with both ends right, and {len(cases) - spans} without a first")
    return most


def tallies(found: dict[Case, Seen]) -> None:
    two = [(case, seen) for case, seen in found.items() if case.worth == 2]
    complete = [case for case, seen in two if not seen.ended and seen.bought and len(seen.bought) == len(seen.every)]
    vacant = [case for case, seen in two if not seen.ended and not seen.every]
    print(f"worth 2: {len(two)} requests; {len(complete)} are cut with every solution there, and {len(vacant)} are cut and have none")
    for worth in range(2, 7):
        ties = falls = 0
        for case, seen in found.items():
            if case.worth == worth and case.fuel == 0:
                prices = [price for price, _ in seen.every]
                ties += sum(p == q for p, q in zip(prices, prices[1:]))
                falls += sum(p > q for p, q in zip(prices, prices[1:]))
        if falls or (worth > 2 and ties) or (worth == 2 and not ties):
            fail(f"worth {worth}: {falls} falls and {ties} ties")
        print(f"worth {worth}: the price falls {falls} times from one solution to the next, and stays {ties} times")
    for name, fault in SPAN_FAULTS.items():
        noticed = [case for case, seen in found.items() if fault(case, seen) != seen.span()]
        if not noticed:
            fail(f"nobody notices this fault: {name}")
        print(f"fault noticed: {name}, at {len(noticed)} of {len(found)}, first at {noticed[0]}")
    noticed = [case for case, seen in found.items() if ended_by_count(case, seen) != seen.printed()]
    if not noticed:
        fail("nobody notices a status taken from the count")
    print(f"fault noticed: the status from the count, at {len(noticed)} of {len(found)}, first at {noticed[0]}")


def worth_one() -> None:
    """Where the order of prices fails. The program refuses this worth, so this is about the enumeration alone."""
    seen = look(Case(1, 2, 1, 2, 2), paths(1, 2, 1, 2))
    if seen.every != [(3, (1, 1)), (2, (0, 2))] or seen.bought != [(0, 2)]:
        fail(f"worth 1 at 2 1 2 2: {seen}")
    lost = total = 0
    for b in range(5):
        for c in range(5):
            for t in range(b + c + 1):
                every = paths(1, t, b, c)
                for fuel in range(b + c + 2):
                    prices = [price for price, pair in every if pair is not None]
                    total += 1
                    lost += any(p > fuel >= q for p, q in zip(prices, prices[1:]))
    print(f"worth 1: at t 2, b 1, c 2, fuel 2 the prices are 3 and 2; an affordable solution follows a dearer one at {lost} of {total} requests")


def main() -> None:
    if sys.argv[1:] != ["check"]:
        fail("give `check`")
    found = small_cases()
    tallies(found)
    worth_one()
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name))
        most = max(compare(program, found), great(program))
        print(f"operations for a span: at most {most}, and by proof at most 45")
        if most > 45:
            fail("more operations than CA13D.Cost.cost allows")
        refused = ["", "i", "i 0 1 1 1", "i 0 1 1 1 1 1", "x 0 1 1 1 1", "g 1 1 1 1 1", "i 0 1 1 1 1 ", "i -1 2 1 2 2"]
        if set(ask(program, refused)) != {"not a request"}:
            fail("a malformed request is taken")
        print(f"check: {len(refused)} malformed requests refused")


if __name__ == "__main__":
    main()
