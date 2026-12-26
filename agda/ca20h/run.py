#!/usr/bin/env python3
"""Step CA20H: how often the compiled pruned search is made, before and after the repair of agda/clients/CA15E/Prune.agda
(doc/reports/REPORT-CA20H.md). Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca20h/run.py check'     everything below, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca20h/run.py record'    the same, but write agda/ca20h/recorded.txt

First each demand of each search is compared with step CA18B's account in Python. Then GHC's own counters (`-fhpc`) say how
often the search was entered, as in step CA19H. Neither the Agda sources nor the generated code are changed for it. The search
as it was before the repair is in the same program (CA20H.Unfolded). A copy of the repaired source whose boundary is taken
away is compiled and counted too. No time is measured. Needs `agda` of the study's pin on the PATH,
and works on a copy.
"""
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca20h" / "recorded.txt"
MALFORMED: Final = ("pa 1 1 1 1", "px 1 1 1 1 1", "sw 1 1 1 1 1", "xa 1 1 1 1 1", "p", "pa 1 1 1 1 1 1")
FIELDS: Final = "awkvl"
# The boundary in the repaired source, and the same place without it
BOUNDARY: Final = ("once visit (", "visit (")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca20h: {message}")


def landed(step: str, file: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / file)
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
counting: Final = landed("ca19h", "run.py")              # GHC's counters, and an account of the reference
pruning: Final = counting.pruning                        # step CA18B's account of the pruned search
Query = counting.Query


@dataclass(frozen=True)
class Expected:
    """What each demand prints, and the calls of one pruned search that is made in full."""
    report: dict[str, str]
    outcome: dict[str, str]
    quick: dict[str, str]
    calls: int


def expected(q: counting.Query) -> Expected:
    guard = pruning.payment(q.t, q.b, q.c)
    solver = pruning.Solver(pruning.keys(guard.env[3]) + pruning.keys(guard.env[4]), q.budget)
    short, seen = pruning.go(guard, q.fuel, solver), counting.walked(q)
    told = pruning.told(solver, short)
    found = "".join(f" ({x},{y})" for x, y in short.found)
    one = {"a": found, "w": pruning.status(short.cut), "k": str(len(short.skips)), "v": str(short.visits), "l": str(short.looked)}
    if tuple(short.found) != seen.found or told not in (None, not seen.ended):
        fail(f"{q}: the two accounts differ")
    known = "not-known" if told is None else pruning.status(told)
    # A hint is entered like a node.
    return Expected({**one, "f": " ".join(one[x] for x in "wkvl") + found}, {"a": found, "s": seen.status(), "o": seen.status() + found},
                    {"a": found, "s": known, "o": known + found}, short.visits + short.hints)


def build(root: Path, unfolded: bool = False) -> counting.Program:
    for part in ("src", "clients", "ca20h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    if unfolded:
        source = root / "clients" / "CA15E" / "Prune.agda"
        text, (old, new) = source.read_text(), BOUNDARY
        if text.count(old) != 1:
            fail(f"the boundary isn't in {source.name} exactly once")
        source.write_text(text.replace(old, new))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-fhpc", "Main.agda"], cwd=root / "ca20h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return counting.Program(root / "out" / "Main", root / "ca20h" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: counting.Program) -> list[str]:
    requests: list[str] = []
    wanted: list[str] = []
    queries = 0
    for q in counting.grid():
        queries += 1
        want = expected(q)
        for engines, table in (("pu", want.report), ("sth", want.outcome), ("q", want.quick)):
            for engine in engines:
                requests += [q.text(engine, demand) for demand in table]
                wanted += table.values()
    for request, got, line in zip(requests, program.ask(requests, program.path.parent / "grid.tix"), wanted, strict=True):
        if got != line:
            fail(f"{request}: the program prints {got!r}; expected {line!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "grid.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    return [f"compared: {queries} queries, {len(requests)} requests, every field and every demand", f"refused: {len(MALFORMED)} malformed requests"]


CASES: Final = ((0, 0, 0, 0), (9, 4, 2, 3), (9, 4, 2, 6), (4, 4, 2, 5), (4, 4, 2, 6), (120, 120, 60, 90), (120, 120, 60, 180), (241, 120, 60, 90), (241, 120, 60, 180))


@dataclass(frozen=True)
class Work:
    printed: str
    repaired: int                # calls of the search in CA15E
    before: int                  # calls of the search as it was
    reference: int               # calls of the reference, which only settling makes


def work(program: counting.Program, request: str) -> Work:
    counts = program.path.parent / f"{request.replace(' ', '-')}.tix"
    printed = program.ask([request], counts)[0]
    text = counts.read_text()
    return Work(printed, program.entered(text, "CA15E.Prune", "prune"), program.entered(text, "CA20H.Unfolded", "prune'7489'"),
                program.entered(text, "Kics.Runtime", "search"))


DEMANDS: Final = [(e, d) for e, ds in (("p", FIELDS + "f"), ("u", FIELDS + "f"), ("s", "aso"), ("t", "aso"), ("h", "aso"), ("q", "aso")) for d in ds]


def counted(program: counting.Program) -> Iterator[str]:
    queries = [Query(t, b, c, counting.ENOUGH, fuel) for t, b, c, fuel in CASES]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        jobs = [(q, e, d) for q in queries for e, d in DEMANDS]
        works = dict(zip(jobs, pool.map(lambda job: work(program, job[0].text(*job[1:])), jobs), strict=True))
    yield "calls of the pruned search: first each part of a report alone (answers, status of the walk, skipped, nodes, constraints), then all five"
    yield "t b c fuel | one search | repaired: a w k v l | all | before: a w k v l | all"
    for q in queries:
        one, cells = expected(q).calls, []
        for e in "pu":
            got = {d: works[q, e, d] for d in FIELDS + "f"}
            if any(got[d].printed != expected(q).report[d] for d in got) or any(x.reference for x in got.values()):
                fail(f"{q}: {e} prints something else or walks the reference")
            calls = {d: x.repaired if e == "p" else x.before for d, x in got.items()}
            if any(x.before if e == "p" else x.repaired for x in got.values()):
                fail(f"{q}: {e} enters the other search")
            # The status of the walk is known at the first cut, so it alone may need less than a whole search.
            if e == "p" and (any(calls[d] != one for d in "akvlf") or calls["w"] > one):
                fail(f"{q}: a repaired report is searched {calls}; expected {one}")
            if e == "u" and one > 10 and calls["f"] < 4 * one:
                fail(f"{q}: the control is searched {calls} and should be noticed")
            cells += [" ".join(str(calls[d]) for d in FIELDS), str(calls["f"])]
        yield " | ".join([f"{q.t} {q.b} {q.c} {q.fuel}", str(one), *cells])
    yield "calls of the pruned search, for the answers, the status and both; with the nodes of the reference that settling visits for the status"
    yield "t b c fuel | status | settled, repaired | before | CA19F's whole | CA19F's quick | reference nodes: all but quick"
    for q in queries:
        one, seen = expected(q).calls, counting.walked(q).status()
        guard = pruning.payment(q.t, q.b, q.c)
        solver = pruning.Solver(pruning.keys(guard.env[3]) + pruning.keys(guard.env[4]), q.budget)
        settling, cells = counting.settled(guard, solver, pruning.go(guard, q.fuel, solver)), []
        for e in "sthq":
            got = {d: works[q, e, d] for d in "aso"}
            table = expected(q).quick if e == "q" else expected(q).outcome
            if any(got[d].printed != table[d] for d in got):
                fail(f"{q}: {e} prints something else")
            if [got[d].reference for d in "aso"] != [0, 0 if e == "q" else settling, 0 if e == "q" else settling]:
                fail(f"{q}: {e} walks the reference {[got[d].reference for d in 'aso']} times; expected {settling} for a status")
            calls = {d: x.before if e == "t" else x.repaired for d, x in got.items()}
            if e in "sh" and ((calls["a"], calls["o"]) != (one, one) or calls["s"] > one):
                fail(f"{q}: {e} makes the search {calls}; expected {one}")
            cells.append(" ".join(str(calls[d]) for d in "aso"))
        yield " | ".join([f"{q.t} {q.b} {q.c} {q.fuel}", seen, *cells, str(settling)])


def mutated(root: Path) -> list[str]:
    """The boundary taken out of CA15E itself. What is printed is the same, and the counts have to show it."""
    program, q = build(root, unfolded=True), Query(120, 120, 60, counting.ENOUGH, 180)
    want, lines = expected(q), []
    for name, request, printed in (("all five parts", q.text("p", "f"), want.report["f"]), ("the settled outcome", q.text("s", "o"), want.outcome["o"])):
        got = work(program, request)
        if got.printed != printed:
            fail("without the boundary something else is printed")
        if got.repaired < 2 * want.calls:
            fail(f"without the boundary {name} take {got.repaired} calls, so it isn't needed")
        lines.append(f"CA15E without its boundary, {q.t} {q.b} {q.c} {q.fuel}, {name}: {got.repaired} calls; one search is {want.calls}")
    return lines


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            pass
        case _:
            sys.exit(__doc__)
    sys.setrecursionlimit(100_000)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        with ThreadPoolExecutor(1) as pool:              # the copy is compiled while the program is asked
            copy = pool.submit(mutated, root / "unfolded")
            program = build(root / "repaired")
            lines = [*compared(program), *counted(program)]
            report = "\n".join([*lines, *copy.result()]) + "\n"
    print(report, end="")
    if command == "record":
        RECORDED.write_text(report)
    elif report != RECORDED.read_text():
        fail(f"this isn't what {RECORDED.name} says")


if __name__ == "__main__":
    main()
