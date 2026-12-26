#!/usr/bin/env python3
"""Step CA20F: the sum's keys for the hints, and separate evidence for the status, compiled. What is printed is compared with an
account in Python, and then the work is counted (doc/reports/REPORT-CA20F.md). Run by hand; the study's check covers the Agda
modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca20f/run.py check'     everything below, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca20f/run.py record'    the same, but write agda/ca20f/recorded.txt

The account of a search is step CA18B's. The three queries and their numbers are written here once more. The counting is GHC's
own (`-fhpc`), as in step CA19H, with a process for each request. Neither the Agda sources nor the generated code are changed
for it. No time is measured. Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import re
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
RECORDED: Final = HERE / "ca20f" / "recorded.txt"
MALFORMED: Final = ("wsq 1 1 1 1 1", "wsq 1 1 1 1 1 1 1", "xsq 1 1 1 1 1 1", "wxx 1 1 1 1 1 1", "wyq 1 1 1 1 1 1", "ws")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca20f: {message}")


def landed(step: str, file: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / file)
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
counting: Final = landed("ca19h", "run.py")              # GHC's counters
pruning: Final = counting.pruning                        # step CA18B's account of the pruned search
ENOUGH: Final[int] = counting.ENOUGH
Key = tuple[bool, ...]


# ---------------------------------------------------------------------------------------------------------------------
# The queries

@dataclass(frozen=True)
class Query:
    name: str
    t: int
    u: int
    b: int
    c: int
    budget: int
    fuel: int

    def text(self, way: str, demand: str) -> str:
        return f"{self.name}{way}{demand} {self.t} {self.u} {self.b} {self.c} {self.budget} {self.fuel}"


def weighed(x: pruning.Number, whole: pruning.Number) -> pruning.Number:
    """`weigh a (a + 1)`: two for each unit of the second argument, one more, and then `a`, which is read again."""
    match x:
        case pruning.Numeral(value):
            return pruning.More(2 * (value + 1) + 1, whole)
        case pruning.Choice(key, off, on):
            return pruning.Choice(key, weighed(off, whole), weighed(on, whole))
    fail("not a number of `upTo`")


def guard_of(q: Query) -> pruning.Guard:
    draw, Var, Plus = pruning.up_to, pruning.Var, pruning.Plus
    x = draw((False,), q.b)
    if q.name == "d":
        y = weighed(x, x)
        return pruning.Guard(Plus(Var(3), Var(2)), q.t, (*map(pruning.Numeral, (q.b, q.t)), x, y), (x, y))
    w, y = draw((True, False), q.u), draw((True, True), q.c)
    env = (*map(pruning.Numeral, (q.t, q.u, q.b, q.c)), x, w, y)
    return pruning.Guard(Plus(Var(4), Plus(Var(6), Var(6))), q.t, env, (x, y if q.name == "w" else w))


@dataclass(frozen=True)
class Keys:
    """As they are met, and each once: at the place where it is met last."""
    met: tuple[Key, ...]

    def once(self) -> tuple[Key, ...]:
        return tuple(reversed(dict.fromkeys(reversed(self.met))))

    def compared(self) -> int:
        """How many comparisons of two keys it takes to leave out the repeated ones, along the list."""
        done, total = [], 0
        for key in reversed(self.met):
            total += done.index(key) + 1 if key in done else len(done)
            if key not in done:
                done.insert(0, key)
        return total


def sum_keys(guard: pruning.Guard) -> Keys:
    places = [i for i in pruning.items(guard.total) if i is not None]
    return Keys(tuple(k for n, i in enumerate(places) if i not in places[n + 1:] for k in pruning.keys(guard.env[i])))


def draw_keys(guard: pruning.Guard) -> Keys:
    return Keys(tuple(k for a in guard.env for k in pruning.keys(a)))


# ---------------------------------------------------------------------------------------------------------------------
# What each way must print

FUEL: Final = "unknown: too little fuel"
WAYS: Final = {"n": "no evidence", "a": "all draws", "s": "the sum's keys", "f": "CA19F as landed"}


@dataclass(frozen=True)
class Expected:
    answers: str
    status: str
    ways: dict[str, dict[str, str]]                      # by way and demand
    short: str                                           # the verdict with a key forgotten


def verdict(keys: tuple[Key, ...], report: pruning.Report, unknown: str = FUEL) -> str:
    known = pruning.told(pruning.Solver(keys, 0), report)
    return unknown if known is None else pruning.status(known)


def expected(q: Query) -> Expected:
    guard = guard_of(q)
    of_sum, of_all = sum_keys(guard).once(), draw_keys(guard).once()
    whole = pruning.go(guard, q.fuel, None)
    few, many = (pruning.go(guard, q.fuel, pruning.Solver(keys, q.budget)) for keys in (of_sum, of_all))
    if not few.found == many.found == whole.found:
        fail(f"{q}: the accounts find different answers")
    found = "".join(f" ({x},{y})" for x, y in whole.found)
    status = pruning.status(whole.cut)

    def way(report: pruning.Report, solver: tuple[Key, ...], counted: tuple[Key, ...] | None) -> dict[str, str]:
        said = verdict(counted, report) if counted is not None else pruning.status(report.cut) if report.cut or not report.skips else "unknown: no evidence"
        if not said.startswith("unknown") and said != status:
            fail(f"{q}: the account's own verdict is wrong")
        return {"q": said + found, "o": status + found, "j": said, "a": found, "v": str(report.visits), "l": str(report.looked), "k": str(len(solver)),
                "e": "none" if counted is None else str(len(counted))}
    return Expected(found, status, {"n": way(few, of_sum, None), "a": way(few, of_sum, of_all), "s": way(few, of_sum, of_sum), "f": way(many, of_all, of_all)},
                    verdict(of_sum[1:], few))


def grid() -> Iterator[Query]:
    for budget in (0, 1, ENOUGH):
        for name in "wc":
            for u in range(3):
                for b in range(4):
                    for c in range(3):
                        for t in range(b + 2 * c + 2):
                            for fuel in range(b + c + u + 2):
                                yield Query(name, t, u, b, c, budget, fuel)
        for b in range(5):
            for t in range(4 * b + 5):
                for fuel in range(b + 2):
                    yield Query("d", t, 0, b, 0, budget, fuel)


def compared(program: counting.Program) -> Iterator[str]:
    tix = program.path.parent / "grid.tix"
    queries = list(grid())
    accounts = [expected(q) for q in queries]
    pairs = [(q.text(way, demand), line) for q, x in zip(queries, accounts, strict=True) for way, table in x.ways.items() for demand, line in table.items()]
    pairs += [(q.text("x", "j"), x.short) for q, x in zip(queries, accounts, strict=True)]
    pairs += [(q.text("z", "j"), "exhausted" if len(sum_keys(guard_of(q)).once()) <= q.fuel else FUEL) for q in queries]
    for (request, want), got in zip(pairs, program.ask([request for request, _ in pairs], tix), strict=True):
        if got != want:
            fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), tix) if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(queries)} queries, {len(pairs)} requests"
    yield f"refused: {len(MALFORMED)} malformed requests"
    yield "query | asked | status known by: " + " | ".join(WAYS.values()) + " | false: unused keys are free | false: one used key forgotten"
    for name in "wcd":
        some = [(q, x) for q, x in zip(queries, accounts, strict=True) if q.name == name]
        known = Counter(way for _, x in some for way in WAYS if not x.ways[way]["j"].startswith("unknown"))
        free = sum(len(sum_keys(guard_of(q)).once()) <= q.fuel and x.status != "exhausted" for q, x in some)
        short = sum(not x.short.startswith("unknown") and x.short != x.status for _, x in some)
        if short == 0 or (free == 0) != (name != "c"):
            fail(f"the grid doesn't tell the wrong rules apart for {name}: {free}, {short}")
        yield " | ".join(map(str, (name, len(some), *(known[way] for way in WAYS), free, short)))


# ---------------------------------------------------------------------------------------------------------------------
# Counts

CASES: Final = [Query(*case, ENOUGH, fuel) for *case, fuel in (
    ("w", 4, 3, 4, 2, 6), ("w", 40, 20, 40, 20, 60), ("w", 40, 200, 40, 20, 60), ("w", 81, 20, 40, 20, 60),
    ("c", 4, 3, 4, 2, 9), ("c", 40, 20, 40, 20, 80), ("c", 81, 20, 40, 20, 60),
    ("d", 11, 0, 4, 0, 4), ("d", 83, 0, 40, 0, 40), ("d", 164, 0, 40, 0, 40))]
# `among` is entered once for each key that one key is compared with, along a list. `sameID` is entered for each bit of two keys
# that is compared, by whatever compares them.
COUNTED: Final = {"compared": ("CA18B.Hints", "among"), "steps": ("Kics.Runtime", "sameID"), "searched": ("Kics.Runtime", "search")}


def entries(program: counting.Program, counts: str, module: str, function: str) -> int:
    """`Program.entered` of step CA19H, also for a function without erased arguments, which Agda names `d_`."""
    name = f"MAlonzo.Code.{module}"
    boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (program.mixes / f"{name}.mix").read_text())
    ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
    if not ticks or int(ticks[1]) != len(boxes):
        fail(f"the counts of {module} can't be read")
    wanted = {box: int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["du?_{function}_\d+"\]', box)}
    # With both names, the one with the erased arguments only passes on to the other.
    working = [n for box, n in wanted.items() if '"du_' in box] or list(wanted.values())
    if len(working) != 1:
        fail(f"{module} has {len(working)} functions {function}")
    return working[0]


def entered(program: counting.Program, request: str, want: str) -> dict[str, int]:
    counts = program.path.parent / f"{request.replace(' ', '-')}.tix"
    if (got := program.ask([request], counts)[0]) != want:
        fail(f"{request}: the program prints {got!r}; expected {want!r}")
    text = counts.read_text()
    return {what: entries(program, text, *place) for what, place in COUNTED.items()}


def counted(program: counting.Program) -> Iterator[str]:
    accounts = {q: expected(q) for q in CASES}
    jobs = [(q, way, demand) for q in CASES for way in "saf" for demand in "kalo"]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        works = dict(zip(jobs, pool.map(lambda job: entered(program, job[0].text(*job[1:]), accounts[job[0]].ways[job[1]][job[2]]), jobs), strict=True))
    yield "with the sum's keys, then as CA19F landed: keys met, keys kept, comparisons of keys to keep each once"
    yield "then the nodes, the constraints, and in the whole request for the answers the bits of keys that are compared"
    yield "query t u b c fuel | met | kept | compared | nodes | constraints | bits || met | kept | compared | nodes | constraints | bits"
    for q in CASES:
        guard = guard_of(q)
        cells = []
        for way, keys in (("s", sum_keys(guard)), ("f", draw_keys(guard))):
            first = works[q, way, "k"]["compared"]
            if first != keys.compared():
                fail(f"{q}: {first} comparisons to keep each key once; expected {keys.compared()}")
            row = accounts[q].ways[way]
            cells.append(" | ".join(map(str, (len(keys.met), row["k"], first, row["v"], row["l"], works[q, way, "a"]["steps"]))))
        yield f"{q.name} {q.t} {q.u} {q.b} {q.c} {q.fuel} | " + " || ".join(cells)
    yield "the status: what is known at once, and the nodes of the reference that settling walks"
    yield "query t u b c fuel | the reference | " + " | ".join(f"{WAYS[way]}: known, nodes" for way in "saf")
    for q in CASES:
        yield f"{q.name} {q.t} {q.u} {q.b} {q.c} {q.fuel} | {accounts[q].status} | " + " | ".join(f"{accounts[q].ways[way]['j']}, {works[q, way, 'o']['searched']}" for way in "saf")


def build(root: Path) -> counting.Program:
    for part in ("src", "clients", "ca20f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-fhpc", "Main.agda"], cwd=root / "ca20f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return counting.Program(root / "out" / "Main", root / "ca20f" / ".hpc")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            pass
        case _:
            sys.exit(__doc__)
    sys.setrecursionlimit(100_000)
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name))
        report = "\n".join([*compared(program), *counted(program)]) + "\n"
    print(report, end="")
    if command == "record":
        RECORDED.write_text(report)
    elif report != RECORDED.read_text():
        fail(f"this isn't what {RECORDED.name} says")


if __name__ == "__main__":
    main()
