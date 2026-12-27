#!/usr/bin/env python3
"""Step CA27H: how often a tree of sessions prices and solves a block, compiled, compared and counted
(doc/reports/REPORT-CA27H.md). Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27h/run.py check'      outputs and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27h/run.py record'     the same, but write agda/ca27h/recorded.txt

What a line of requests prints, prices and solves is step CA24I's account in Python (`served`), which knows only the rows and
the prices. A request in a tree does what it does at the end of its own line. How often the compiled sessions enter the test of
a block and the solver is GHC's own count (`-fhpc`), with a process for each tree. Nothing is timed.
"""
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca27h" / "recorded.txt"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27h: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
paging: Final = landed("ca24i")                          # the queries, the schedules and what they print
Query = paging.Query
Schedule = paging.Schedule
ALL, STATUS = paging.ALL, paging.STATUS
MALFORMED: Final = ("wn 1 1", "wn", "w", "xn 1 1 1 0", "wx 1 1 1 0", "wn 1 1 1 1", "wn 1 1 1 1 0", "wn 1 1 1 1 0 1", "wn 1 1 1 0 0", "wn 1 1 1 0 ")
Tree = tuple["Fork", ...]
Fork = tuple[int, Tree]


@cache
def line(q: Query, schedule: Schedule) -> paging.Served:
    return paging.served(q, schedule)


def requests(tree: Tree, before: Schedule = ()) -> Iterator[Schedule]:
    """Each request with those before it on its line, the first one of a session and all below it first."""
    for request, below in tree:
        yield (*before, request)
        yield from requests(below, (*before, request))


def lines_of(tree: Tree) -> int:
    return sum(max(1, lines_of(below)) for _, below in tree)


def text(q: Query, way: str, tree: Tree) -> str:
    def numbers(tree: Tree) -> str:
        return f" {len(tree)}" + "".join(f" {request + 1}{numbers(below)}" for request, below in tree)
    return f"{q.text(way, ())}{numbers(tree)}"


def printed(q: Query, way: str, tree: Tree) -> str:
    out = []
    for schedule in requests(tree):
        now, old = line(q, schedule), line(q, schedule[:-1])
        out.append(now.printed[len(old.printed):] if way == "n" else "".join(f"{i} " for i in range(old.priced, now.priced)))
    return "".join(out) + "\n"


def expected(q: Query, tree: Tree) -> dict[str, int]:
    steps = [(line(q, s), line(q, s[:-1])) for s in requests(tree)]
    return {"tested": sum(a.priced - b.priced for a, b in steps), "solved": sum(a.dived - b.dived for a, b in steps)}


def ask(program: Path, asked: list[str], counts: Path) -> list[str]:
    counts.unlink(missing_ok=True)
    done = subprocess.run([str(program)], input="\n".join(asked), capture_output=True, text=True, timeout=600, env={"LANG": "C.UTF-8", "HPCTIXFILE": str(counts)}, cwd=program.parent)
    if done.returncode != 0:
        fail(f"the program stopped: {done.stderr}")
    lines = done.stdout.split("\n")
    if len(lines) != len(asked) + 1 or lines[-1]:
        fail(f"{len(asked)} requests, {len(lines) - 1} answers")
    return [f"{said}\n" for said in lines[:-1]]


PARTS: Final = 16


def shapes(n: int) -> Iterator[Tree]:
    """All trees of n requests, each of them the status, one answer or all."""
    if n == 0:
        yield ()
    for k in range(n):
        for request, below, rest in product((STATUS, 1, ALL), shapes(k), shapes(n - 1 - k)):
            yield ((request, below), *rest)


def compared(program: Path) -> Iterator[str]:
    queries, trees = list(paging.grid()), [tree for n in range(4) for tree in shapes(n)]
    pairs = [(text(q, way, tree), printed(q, way, tree)) for q in queries for tree in trees for way in "nk"]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        answers = list(pool.map(lambda k: ask(program, [request for request, _ in parts[k]], program.parent / f"grid-{k}.tix"), range(PARTS)))
    for (request, want), got in ((pair, said) for part, lines in zip(parts, answers, strict=True) for pair, said in zip(part, lines, strict=True)):
        if got != want:
            fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [said for said in ask(program, list(MALFORMED), program.parent / "grid.tix") if said != "not a request\n"]:
        fail(f"a malformed request is answered: {answered}")
    full = twice = 0
    for q, tree in product(queries, trees):
        cost, most = expected(q, tree)["tested"], lines_of(tree) * len(q.blocks())
        if cost > most:
            fail(f"{q}, {tree}: {cost} blocks priced, more than {most}")
        full += cost == most > 0
        twice += cost > max((line(q, s).priced for s in requests(tree)), default=0)
    yield f"compared: {len(queries)} queries with {len(trees)} trees of up to three requests, {len(pairs)} requests; {len(MALFORMED)} malformed requests refused"
    yield f"  in {twice} of {len(queries) * len(trees)} a block is priced more than once; in {full} the bound, blocks times lines, is reached"


def fan(k: int, *schedule: int) -> Tree:
    """The same line k times from one session"""
    tree: Tree = ()
    for request in reversed(schedule):
        tree = ((request, tree),)
    return tree * k


CASES: Final = {"60 blocks with a row and one more": Query("g", 10, 60, 70), "the same, fuel for 30": Query("g", 10, 60, 40)}
TREES: Final[dict[str, Tree]] = {
    "the status": fan(1, STATUS), "10 times the status": fan(10, STATUS), "100 times the status": fan(100, STATUS), "the status, then 100 times": ((STATUS, fan(100, STATUS)),),
    "10 times all rows": fan(10, ALL), "the status, then 10 times all rows": ((STATUS, fan(10, ALL)),), "all rows, then 10 times all rows": ((ALL, fan(10, ALL)),),
    "a page of 20, then 10 times a page of 20": ((20, fan(10, 20)),), "a page of 20 and the status, then 10 times a page of 20": ((20, ((STATUS, fan(10, 20)),)),),
    "10 pages of 2 on one line, the status beside each": ()}
steps: Tree = ()
for _ in range(10):
    steps = ((2, ((STATUS, ()), *steps)),)
TREES["10 pages of 2 on one line, the status beside each"] = steps
COUNTED: Final = {"tested": ("CA24I.Session", "judged"), "solved": ("CA15A.Solve", "store")}


def work(program: paging.counting.Program, number: int, q: Query, tree: Tree) -> dict[str, int]:
    counts = program.path.parent / f"tree-{number}.tix"
    if (got := ask(program.path, [text(q, "n", tree)], counts)) != [printed(q, "n", tree)]:
        fail(f"{text(q, 'n', tree)[:200]}: the program prints {got[0][:200]!r}")
    said = counts.read_text()
    return {what: paging.reading.entered(program, said, *place) for what, place in COUNTED.items()}


def counted(program: paging.counting.Program) -> Iterator[str]:
    jobs = [(case, name) for case in CASES for name in TREES]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(lambda j: work(program, j[0], CASES[j[1][0]], TREES[j[1][1]]), enumerate(jobs)), strict=True))
    yield "query | tree | lines | the bound | blocks priced | blocks solved"
    for case, name in jobs:
        q, tree, got = CASES[case], TREES[name], done[case, name]
        if got != expected(q, tree):
            fail(f"{case}, {name}: {got}; expected {expected(q, tree)}")
        yield f"{case} | {name} | {lines_of(tree)} | {lines_of(tree) * len(q.blocks()):,} | {got['tested']:,} | {got['solved']:,}"


def build(root: Path) -> paging.counting.Program:
    for part in ("src", "clients", "ca27h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-fhpc", "Main.agda"], cwd=root / "ca27h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return paging.counting.Program(root / "out" / "Main", root / "ca27h" / ".hpc")


def main() -> None:
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = build(Path(name))
                report = "\n".join([*compared(program.path), *counted(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
