#!/usr/bin/env python3
"""Step CA35P: the installed client without its search for keys in an amount that the caller gives as a number, compiled (doc/reports/REPORT-CA35P.md).
Run by hand; the study's check covers agda/clients/CA35P and agda/test/refused/CA35P.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35p/run.py check'                 the counts and the replies, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35p/run.py record'                the same, but write agda/ca35p/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35p/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35p/run.py live'                  the most live data of one run each
    python3 agda/ca35p/run.py table <raw.csv>                                            the summary, from the raw samples

The questions, the cases and what each should print are those of the accounts in agda/ca32q/run.py and agda/ca30q/run.py. The ways, letters behind a
question's, are explained in agda/clients/CA35P/Program.agda. Every run has a limit for time and heap, those of agda/ca34p/run.py.
"""
import csv
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from random import Random
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca35p" / "recorded.txt"
BIG: Final = 10**9


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35p: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


kept: Final = landed("ca34p")                            # how to run, time and tabulate one process
caps: Final = landed("ca32q")                            # the account
desk: Final = caps.desk


# ---------------------------------------------------------------------------------------------------------------------
# What should be printed

def settled(q: tuple[str, int, int, int], fuel: int) -> str:
    return "".join(desk.truth(caps.Ask(*q, 0, fuel)))


def at_once(q: tuple[str, int, int, int], budget: int, fuel: int) -> str:
    """The installed client's first word: it judges by the keys of all draws. Without a package it is the ordinary search."""
    a = caps.Ask(*q, budget, fuel)
    status, found = desk.truth(a)
    return (status if a.name == "a" else desk.base.pruned(a.query, budget, fuel, True).status) + found


def keys(q: tuple[str, int, int, int]) -> str:
    return "p" if q[0] == "a" else str(desk.keys_of(*q))


def wanted(way: str, q: tuple[str, int, int, int], budget: int, fuel: int) -> str:
    if way in "IJ":
        return keys(q)
    if way in "OP":
        return "p" if q[0] == "a" else "h"
    return at_once(q, budget, fuel) if way in "Uuv" else settled(q, fuel)


def text(way: str, q: tuple[str, int, int, int], budget: int, fuel: int) -> str:
    return f"{q[0]}{way}/ {q[1]} {q[2]} {q[3]} {budget} {fuel} 0 0"


# ---------------------------------------------------------------------------------------------------------------------
# One query, CA30B's `both-after`: two draws up to 4, of which the guard reads one. They can't pay more than 4.

SMALL: Final = (4, 4)
BUDGET, FUEL = 8, 5
WHAT: Final = {"O": "CA19F's route", "P": "CA34P's route", "I": "then the installed gathering", "J": "then this step's gathering", "c": "the installed client", "N": "the installed client with the number kept",
               "T": "this step's client", "u": "the installed client, at once", "U": "this step's client, at once", "o": "the ordinary search"}
WALKS: Final = "OIcNu"                                   # what reads the amount to its end
assert len(set(WHAT.values())) == len(WHAT)
READING: Final = ("Asking.", "CA12D.Program.", "CA34P.Program.", "CA35P.Program.")     # what only reads a request


def due(t: int) -> tuple[str, int, int, int]:
    return "p", t, *SMALL


def expected(way: str, t: int) -> str:
    """All amounts above what the draws can pay have the reply of 9."""
    return wanted(way, due(min(t, 9)), BUDGET, FUEL)


def line_of(way: str, t: int) -> str:
    return text(way, due(t), BUDGET, FUEL)


# ---------------------------------------------------------------------------------------------------------------------
# The counts

def entered(root: Path, line: str, want: str) -> Counter[str]:
    """How often each function was entered"""
    with tempfile.TemporaryDirectory() as name:
        if (got := kept.run(root / "out" / "Main", [line], counts=Path(name) / "one.tix")) != [want]:
            fail(f"{line} prints {got}; expected {want!r}")
        ticked = (Path(name) / "one.tix").read_text()
    found: Counter[str] = Counter()
    for module, ticks in re.findall(r'TixModule "MAlonzo\.Code\.([^"]+)" \d+ \d+ \[([\d,]*)\]', ticked):
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (root / "ca35p" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text())
        for box, n in zip(boxes, ticks.split(","), strict=True):
            if top := re.fullmatch(r'TopLevelBox \["(du?_\S+)_\d+"\]', box):
                found[f"{module}.{kept.readable(top[1])}"] += int(n)
    return found


def grown(root: Path) -> Iterator[str]:
    yield "functions that are entered more often for a larger amount, with both counts; all others are entered equally often"

    def one(way: str) -> str:
        few, many = (1000, 3000) if way in WALKS else (BIG, 3 * BIG)
        first, then = (entered(root, line_of(way, t), expected(way, t)) for t in (few, many))
        rest = ", ".join(f"{f} {first[f]} {then[f]}" for f in sorted(first.keys() | then.keys()) if first[f] != then[f])
        if bool(rest) != (way in WALKS):
            fail(f"{WHAT[way]}: {rest or 'nothing is entered more often'}")
        return f"  {WHAT[way]}, {few:,} and {many:,}: {rest or 'none'}"
    with ThreadPoolExecutor(4) as pool:
        yield from pool.map(one, WHAT)
    # With the same small amount: what this step's client does less than the installed one behind the same route, and what more. Reading a request is left out
    before, now = (entered(root, line_of(way, 3), expected(way, 3)) for way in "NT")
    for what, sign in (("less", 1), ("more", -1)):
        found = {f: sign * (before[f] - now[f]) for f in sorted(before.keys() | now.keys()) if sign * (before[f] - now[f]) > 0 and not f.startswith(READING)}
        yield f"  for an amount of 3 this step's client enters {what} often than the installed one with the number kept: " + ", ".join(f"{f} by {n}" for f, n in found.items())


# ---------------------------------------------------------------------------------------------------------------------
# The replies

def compared(program: Path) -> Iterator[str]:
    asks: list[tuple[str, str]] = []
    counted: Counter[str] = Counter()
    without = [("a", t, b, c) for b in range(3) for c in range(3) for t in range(b * c + 2)]
    for q in (*caps.questions(), *without):
        for way in "IJOP":
            asks.append((text(way, q, 0, 0), wanted(way, q, 0, 0)))
        for budget in (0, 1, 3, 40):
            for fuel in range(desk.keys_of(*q) + 2):
                for way in "TUVvcuN":
                    asks.append((text(way, q, budget, fuel), wanted(way, q, budget, fuel)))
                    counted[way] += 1
                counted["zero" if q[1] == 0 else "no package" if q[0] == "a" else "other"] += 1
                counted["unknown at once"] += at_once(q, budget, fuel).startswith("u")
    parts = 16

    def part(n: int) -> list[str]:
        mine = asks[n::parts]
        return [f"{line}: {got!r}, expected {want!r}" for (line, want), got in zip(mine, kept.run(program, [line for line, _ in mine], counts=program.parent / f"part-{n}.tix"), strict=True) if got != want]
    with ThreadPoolExecutor(4) as pool:
        if bad := [line for some in pool.map(part, range(parts)) for line in some]:
            fail(f"{len(bad)} replies differ, the first for {bad[0]}")
    yield f"compared: {len(asks)} requests with the account in Python, {counted['T']} for each of seven ways and the rest for keys and routes. Of the {counted['T']}, nothing is due in {counted['zero']}, {counted['no package']} have no package, and in {counted['unknown at once']} the status isn't known at once"
    # Amounts that aren't given as numbers. Half of 2t is t. The amount t or 1 has the answers of both, and no hints.
    odd: list[tuple[str, str]] = []
    pairs: list[tuple[str, str]] = []
    for b in range(3):
        for c in range(3):
            for t in range(b + 2 * c + 2):
                q = ("c", t, b, c)
                for fuel in range(5):
                    odd.extend((text(way, ("h", *q[1:]), 3, fuel), at_once(q, 3, fuel) if way in "vu" else settled(q, fuel)) for way in "Vvcuo")
                    pairs.extend((text(way, ("y", *q[1:]), 3, fuel), text("o", ("y", *q[1:]), 3, fuel)) for way in "Vvcu")
                both = sorted((settled(q, 99) + settled(("c", 1, b, c), 99)[1:]).split()[1:])
                got = kept.run(program, [text("V", ("y", *q[1:]), 3, 99)])[0]
                if got[0] != "e" or sorted(got.split()[1:]) != both:
                    fail(f"{t} or 1 due, {b} and {c}: {got!r}, expected {both}")
    if bad := [(line, got, want) for (line, want), got in zip(odd, kept.run(program, [line for line, _ in odd]), strict=True) if got != want]:
        fail(f"{len(bad)} worked out amounts differ: {bad[0]}")
    if (one := kept.run(program, [line for line, _ in pairs])) != (other := kept.run(program, [line for _, line in pairs])):
        fail(f"an open amount: {next(x for x in zip(pairs, one, other) if x[1] != x[2])}")
    yield f"compared: {len(odd)} requests with an amount that is worked out, and {len(pairs)} with one that is a choice, against the ordinary search; its answers are those of both amounts"
    sizes = (0, 4, 5, 9, 1000, BIG - 1, BIG, BIG + 1, 10**30)
    for t in sizes:
        lines = [(line_of(way, t), expected(way, t)) for way in WHAT if way not in WALKS]
        if (got := kept.run(program, [line for line, _ in lines])) != [want for _, want in lines]:
            fail(f"an amount of {t}: {got}")
    yield f"compared: amounts of {', '.join(f'{t:,}' for t in sizes)}, each with {', '.join(WHAT[way] for way in WHAT if way not in WALKS)}"
    wrong = ["p", "pT", "pT/ 1 1 1 1 1 1", "zT/ 1 1 1 1 1 1 1", "yT/ 1 1 1 1 1 1 1", "pZ/ 1 1 1 1 1 1 1", "pT0/ 1 1 1 1 1 1 1"]
    if refused := [line for line in kept.run(program, wrong) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    yield f"refused: {len(wrong)} malformed requests"


# ---------------------------------------------------------------------------------------------------------------------
# Times

type Job = tuple[str, str]
CLIENTS: Final = "cNTuUo"


def jobs() -> dict[Job, tuple[str, str]]:
    """The line of a process, and what it should print"""
    found: dict[Job, tuple[str, str]] = {("nothing", "-"): ("", "")}

    def add(case: str, way: str, line: str, want: str) -> None:
        if (case, WHAT[way]) in found:
            fail(f"{case}, {way} is there twice")
        found[case, WHAT[way]] = line, want
    for t in (0, 1000, 10**6, 10**7, BIG):
        for way in WHAT:
            if t < BIG or way not in WALKS:              # by the smaller ones they would take minutes and tens of GB
                add(f"{t:,} due", way, line_of(way, t), expected(way, t))
    for bound in (100, 1600):                             # a large bound of the draw that the guard reads, and 3 due
        for way in CLIENTS:
            q = "p", 3, bound, 4
            add(f"3 due, a draw up to {bound}", way, text(way, q, BUDGET, FUEL), wanted(way, q, BUDGET, FUEL))
    for case, a in caps.CASES.items():                   # usual questions
        if a.fresh:
            q = a.name, a.t, a.b, a.c
            for way in "cNT":
                add(case, way, text(way, q, a.budget, a.fuel), wanted(way, q, a.budget, a.fuel))
    return found


def measure(program: Path, samples: int, raw: Path) -> None:
    timed = jobs()
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for job, (line, want) in Random(turn).sample(list(timed.items()), len(timed)):
                elapsed, told = kept.once(program, line, want)
                if turn:
                    table.writerow([turn, *job, f"{elapsed:.5f}", f"{int(told['bytes allocated']) / 1e6:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(timed)} jobs, one warm-up and {samples} rounds in mixed order, every output compared, none stopped")
    kept.table_of(raw)


def live(program: Path) -> None:
    """A small nursery and one generation, so that every collection is a major one and sees all live data"""
    print("most live kB that a collection saw, one process each, -A64k -G1")
    for t in (1000, 10**5, BIG):
        for way, what in WHAT.items():
            if t < BIG or way not in WALKS:
                _, told = kept.once(program, line_of(way, t), expected(way, t), "-A64k", "-G1")
                print(f"{t:,} due | {what} | {int(told['max_bytes_used']) / 1e3:.0f}")


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca35p"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca35p", capture_output=True, text=True)
    if done.returncode != 0:
        print(done.stdout[-1500:] + done.stderr[-500:], file=sys.stderr)
        fail("the driver is not compiled")
    return root / "out" / "Main"


def report(root: Path) -> str:
    return "\n".join([*grown(root), "", *compared(root / "out" / "Main")]) + "\n"


def main() -> None:
    sys.dont_write_bytecode = True
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["table", file]:
            kept.table_of(Path(file))
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measure(build(Path(name)), int(number), Path(file).resolve())
        case ["live"]:
            with tempfile.TemporaryDirectory() as name:
                live(build(Path(name)))
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                build(Path(name), "-fhpc")
                text = report(Path(name))
            print(text, end="")
            if command == "record":
                RECORDED.write_text(text)
            elif text != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
