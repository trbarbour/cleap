#!/usr/bin/env python3
"""Step CA26C: the lists of visits that the theorems speak of, against an account in Python and against GHC's own counts of what the
landed clients enter (doc/reports/REPORT-CA26C.md). Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26c/run.py check'     both comparisons, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26c/run.py record'    the same, but write agda/ca26c/recorded.txt

The queries, their trees and the account of both searches are step CA24M's. The counts are of `-fhpc`, as in step CA19H, with a process
for each request. No time is measured. Everything runs on a copy.
"""
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca26c" / "recorded.txt"
MALFORMED: Final = ("wsp 1 1 1 1 1", "wsp 1 1 1 1 1 1 1", "xsp 1 1 1 1 1 1", "wxp 1 1 1 1 1 1", "wsk 1 1 1 1 1 1", "wfx 1 1 1 1 1 1", "ws")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26c: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
settling: Final = landed("ca24m")                        # the queries, and the account of the two searches
counting: Final = settling.counting                      # GHC's counters
Query, Seen = settling.Query, settling.Seen
CLIENTS: Final = settling.CLIENTS
WAYS: Final = {"h": "one report", "g": "asked again", "x": "CA23Q", "y": "CA23Q, both indexes"}
COUNTED: Final = {"pruned": ("CA15E.Prune", "prune"), "walked": ("CA22O.Search", "walk"), "reference": ("Kics.Runtime", "search")}


# ---------------------------------------------------------------------------------------------------------------------
# 1. The lists

def lists(program: counting.Program) -> Iterator[str]:
    """How long the lists of `CA26C.Right` are, for each query of CA24M's grid with a package."""
    queries = [q for q in settling.grid() if q.name != "f"]
    accounts = [settling.seen(q) for q in queries]
    pairs = [(q, client, x[client]) for q, x in zip(queries, accounts, strict=True) for client in CLIENTS]
    parts = [pairs[start::16] for start in range(16)]
    with ThreadPoolExecutor(4) as pool:
        printed = list(pool.map(lambda n: program.ask([q.text(client, "p") for q, client, _ in parts[n]], program.path.parent / f"lists-{n}.tix"), range(len(parts))))
    rows: dict[tuple[str, str], Counter[str]] = {}
    for (q, client, x), got in ((pair, line) for part, lines in zip(parts, printed, strict=True) for pair, line in zip(part, lines, strict=True)):
        if got != (want := f"{x.pruned} {x.settling} {x.ordinary}"):
            fail(f"{q.text(client, 'p')}: the lists have {got} nodes; expected {want}")
        both = x.pruned + x.settling
        known = not x.verdict.startswith("unknown")
        case = "nothing skipped" if not x.skips else f"known, {x.verdict}" if known else f"unknown, settled as {x.status}"
        row = rows.setdefault((case, client), Counter())
        row["asked"] += 1
        row["all"] += both == x.ordinary
        row["nodes"] += both
        row["ordinary"] += x.ordinary
        if both > x.ordinary or (known and x.settling) or (not known and x.status == "exhausted" and both != x.ordinary):
            fail(f"{q.text(client, 'p')}: {x} is against the theorems")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "malformed.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"lists: {len(queries)} queries, {len(pairs)} requests; {len(MALFORMED)} malformed requests refused"
    yield "case | client | asked | of these all nodes visited | nodes of both questions | nodes of the ordinary search"
    order = ("nothing skipped", "known, cut", "known, exhausted", "unknown, settled as exhausted", "unknown, settled as cut")
    for (case, client), row in sorted(rows.items(), key=lambda pair: (order.index(pair[0][0]), list(CLIENTS).index(pair[0][1]))):
        yield " | ".join(map(str, (case, CLIENTS[client], *(row[c] for c in ("asked", "all", "nodes", "ordinary")))))


# ---------------------------------------------------------------------------------------------------------------------
# 2. What the compiled clients enter

@dataclass(frozen=True)
class Job:
    query: Query
    client: str
    way: str
    account: Seen


def small() -> Iterator[Query]:
    """Small trees of every kind: with and without an unused or a carried draw, repeated keys, and little and enough fuel."""
    for name, t, u, b, c in (("c", 0, 0, 2, 0), ("c", 0, 0, 1, 1), ("c", 6, 0, 2, 2), ("c", 9, 0, 1, 0), ("c", 4, 2, 4, 2), ("c", 1, 1, 0, 0), ("w", 3, 1, 2, 1), ("w", 4, 2, 4, 2), ("w", 9, 1, 2, 2), ("d", 10, 0, 2, 0), ("d", 11, 0, 4, 0)):
        for fuel in range(u + b + c + 2):
            for budget in (1, settling.ENOUGH):
                yield Query(name, t, u, b, c, budget, fuel)


def expected(job: Job) -> dict[str, int]:
    """`prune` and `walk` are entered for a hint too. A client that asks the landed functions one after the other makes a second report if
    the verdict is unknown, and CA19F makes one for each part of the quick reply."""
    x = job.account
    reports = 1 if job.way == "h" else settling.reports_of(job.client, "g", x)
    entries = reports * (x.pruned + x.hints)
    old = job.way in "hg"
    return {"pruned": entries if old else 0, "walked": 0 if old else entries, "reference": x.settling}


def entered(program: counting.Program, job: Job) -> None:
    request = job.query.text(job.client, job.way)
    counts = program.path.parent / f"{request.replace(' ', '-')}.tix"
    if (got := program.ask([request], counts)[0]) != (want := job.account.printed("g")):
        fail(f"{request}: the program prints {got!r}; expected {want!r}")
    text = counts.read_text()
    counts.unlink()
    if (seen := {what: settling.entered(program, text, *place) for what, place in COUNTED.items()}) != (wanted := expected(job)):
        fail(f"{request}: entered {seen}; expected {wanted}")


def clients(program: counting.Program) -> Iterator[str]:
    jobs = [Job(q, client, way, x[client]) for q in small() for x in (settling.seen(q),) for client in CLIENTS for way in WAYS if client != "f" or way in "hg"]
    with ThreadPoolExecutor(4) as pool:
        for _ in pool.map(lambda job: entered(program, job), jobs):
            pass
    yield f"entries: {len(jobs)} requests, a process for each; the entries of the pruned search and of the settling searches are as expected"
    yield "way | requests | with an unknown verdict | nodes of the lists | nodes that are visited | of the ordinary search | requests above the ordinary search"
    for way, what in WAYS.items():
        some = [(job.account, 1 if way == "h" else settling.reports_of(job.client, "g", job.account)) for job in jobs if job.way == way]
        visited = [n * x.pruned + x.settling for x, n in some]
        yield " | ".join(map(str, (what, len(some), sum(x.verdict.startswith("unknown") for x, _ in some), sum(x.pruned + x.settling for x, _ in some), sum(visited), sum(x.ordinary for x, _ in some),
                                   sum(v > x.ordinary for v, (x, _) in zip(visited, some, strict=True)))))


def build(root: Path) -> counting.Program:
    for part in ("src", "clients", "ca26c"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-fhpc", "Main.agda"], cwd=root / "ca26c", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return counting.Program(root / "out" / "Main", root / "ca26c" / ".hpc")


def main() -> None:
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name))
        report = "\n".join((*clients(program), *lists(program))) + "\n"
    print(report, end="")
    if command == "record":
        RECORDED.write_text(report)
    elif report != RECORDED.read_text():
        fail(f"this isn't what {RECORDED.name} says")


if __name__ == "__main__":
    main()
