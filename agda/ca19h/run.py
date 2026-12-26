#!/usr/bin/env python3
"""Step CA19H: the payment query's status by a rule, compiled. What is printed is compared with an account that shares no code
with it, and what the program does is counted (doc/reports/REPORT-CA19H.md). Run by hand; the study's check covers
agda/clients/CA19H and agda/test/refused/CA19H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca19h/run.py check'     everything below, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca19h/run.py record'    the same, but write agda/ca20h/ca19h.txt

The counting is GHC's own (`-fhpc`): each process writes down how often each function was entered. The Agda sources and the
code that Agda generates are not changed for it. A call of `Kics.Runtime.search` is a node of the reference, and a call of
`CA15E.Prune.prune` a node of the pruned search. The expected number of the first kind comes from step CA18B's account. The
control `w` walks the reference and prints the same as `d`, so only the counts tell them apart. No time is measured. Needs
`agda` of the study's pin on the PATH, and works on a copy.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca20h" / "ca19h.txt"        # ca19h/recorded.txt is of the search before step CA20H's repair
ENOUGH: Final = 10 ** 6                                  # more than any query here asks of the solver
MALFORMED: Final = ("da 1 1 1 1", "dx 1 1 1 1 1", "xa 1 1 1 1 1", "d", "da 1 1 1 1 1 1")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca19h: {message}")


def landed(step: str, file: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / file)
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
pruning: Final = landed("ca18b", "replay.py")


@dataclass(frozen=True)
class Query:
    t: int
    b: int
    c: int
    budget: int
    fuel: int

    def text(self, engine: str, demand: str) -> str:
        return f"{engine}{demand} {self.t} {self.b} {self.c} {self.budget} {self.fuel}"


@dataclass(frozen=True)
class Seen:
    ended: bool
    found: tuple[tuple[int, int], ...]

    def status(self) -> str:
        return "exhausted" if self.ended else "cut"

    def printed(self) -> str:
        return " ".join([self.status(), *(f"({x},{y})" for x, y in self.found)])


# ---------------------------------------------------------------------------------------------------------------------
# The account: two draws, unit by unit. It has no rule for the status.

def draw(bound: int, fuel: int) -> Iterator[tuple[int, int] | None]:
    """Each number from `bound` down to 0 with the fuel that is left; None where the fuel runs out."""
    for n in range(bound, 0, -1):
        if fuel == 0:
            yield None
            return
        fuel -= 1
        yield n, fuel
    yield 0, fuel


def walked(q: Query, early: bool = False) -> Seen:
    ended, found = True, []
    for first in draw(q.b, q.fuel):
        if first is None:
            ended = False
            continue
        x, left = first
        if early and not 0 <= q.t - x <= 2 * q.c:
            continue
        for second in draw(q.c, left):
            if second is None:
                ended = False
            elif x + 2 * second[0] == q.t:
                found.append((x, second[0]))
    return Seen(ended, tuple(found))


# Rules that are wrong in one thing each. The grid has to notice them.
FAULTS: Final[dict[str, Callable[[Query], bool]]] = {
    "one unit too few is enough": lambda q: q.b + q.c <= q.fuel + 1,
    "one unit too many is asked for": lambda q: q.b + q.c < q.fuel,
    "a coin of two costs two units": lambda q: q.b + 2 * q.c <= q.fuel,
    "only the ones are paid for": lambda q: q.b <= q.fuel,
    "the target is enough": lambda q: q.t <= q.fuel,
}


def grid() -> Iterator[Query]:
    for b in range(5):
        for c in range(4):
            for t in range(b + 2 * c + 2):
                for fuel in range(b + c + 2):
                    for budget in (0, 1, ENOUGH):
                        yield Query(t, b, c, budget, fuel)


# ---------------------------------------------------------------------------------------------------------------------
# The program, and what one run of it does

@dataclass(frozen=True)
class Work:
    printed: str
    reference: int
    pruned: int


@dataclass(frozen=True)
class Program:
    path: Path
    mixes: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]:
        counts.unlink(missing_ok=True)
        done = subprocess.run([str(self.path)], input="\n".join(requests), capture_output=True, text=True, timeout=600,
                              env={**os.environ, "HPCTIXFILE": str(counts)}, cwd=self.path.parent)
        if done.returncode != 0:
            fail(f"the program stopped: {done.stderr}")
        printed = done.stdout.splitlines()
        if len(printed) != len(requests):
            fail(f"{len(requests)} requests, {len(printed)} lines")
        return printed

    def entered(self, counts: str, module: str, function: str) -> int:
        """How often the function of that name in the generated module was entered."""
        name = f"MAlonzo.Code.{module}"
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.mixes / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["du_{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]

    def work(self, request: str) -> Work:
        counts = self.path.parent / f"{request.replace(' ', '-')}.tix"
        printed = self.ask([request], counts)[0]
        text = counts.read_text()
        return Work(printed, self.entered(text, "Kics.Runtime", "search"), self.entered(text, "CA15E.Prune", "prune"))


def build(root: Path) -> Program:
    for part in ("src", "clients", "ca19h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-fhpc", "Main.agda"], cwd=root / "ca19h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca19h" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    requests: list[str] = []
    wanted: list[str] = []
    said, noticed = Counter[str](), Counter[str]()
    queries = apart = 0
    for q in grid():
        queries += 1
        seen, early = walked(q), walked(q, early=True)
        said[seen.status()] += 1
        said["cut, with every payment"] += not seen.ended and bool(seen.found) and seen.found == walked(Query(q.t, q.b, q.c, 0, q.b + q.c)).found
        apart += seen.ended != early.ended
        for name, fault in FAULTS.items():
            noticed[name] += fault(q) != seen.ended
        for engine in "dwsr":
            requests += [q.text(engine, "a"), q.text(engine, "s")]
            wanted += [seen.printed(), seen.status()]
        requests.append(q.text("e", "a"))
        wanted.append(early.printed())
    for request, got, want in zip(requests, program.ask(requests, program.path.parent / "grid.tix"), wanted, strict=True):
        if got != want:
            fail(f"{request}: the program prints {got}; expected {want}")
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "grid.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    for name, amount in {**said, **noticed, "the query outside the rule": apart}.items():
        if amount == 0:
            fail(f"the grid has nothing for: {name}")
    return [f"compared: {queries} queries, {len(requests)} requests, in payments, order and status",
            *(f"  {name}: {amount}" for name, amount in said.items()),
            *(f"noticed: {name}, at {noticed[name]} queries" for name in FAULTS),
            f"the query that rejects early has another status at {apart} queries",
            f"refused: {len(MALFORMED)} malformed requests"]


def settled(guard: pruning.Guard, solver: pruning.Solver, short: pruning.Report) -> int:
    """The nodes that settling visits: every subtree whose status the cheap test leaves open, in order, until one is cut.
    No key comes twice, so the reference reads one decided choice for each decision on its way to the subtree."""
    visits = 0
    if not short.cut:
        for s in short.skips:
            if pruning.told(solver, pruning.Report(skips=[s])) is None:
                part = pruning.go(guard, s.fuel, None, s.state)
                visits += part.visits - len(s.state)
                if part.cut:
                    break
    return visits


CASES: Final = ((0, 0, 0, 0), (4, 4, 2, 5), (4, 4, 2, 6), (9, 4, 2, 3), (9, 4, 2, 6), (120, 120, 60, 180),
                (241, 120, 60, 90), (241, 120, 60, 179), (241, 120, 60, 180))


def counted(program: Program) -> list[str]:
    lines = ["calls of the reference search by the reference r, the walking control w, CA18B's settling s and the direct d; then of the pruned search",
             "t b c fuel | status | payments | r | w | s | d | pruned: d and w | s | for the status alone: d and w | s"]
    queries = [Query(t, b, c, ENOUGH, fuel) for t, b, c, fuel in CASES]
    requests = [q.text(engine, demand) for q in queries for engine in "rdsw" for demand in "as"]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        works = dict(zip(requests, pool.map(program.work, requests), strict=True))
    for q in queries:
        t, b, c, fuel = q.t, q.b, q.c, q.fuel
        seen = walked(q)
        guard = pruning.payment(t, b, c)
        solver = pruning.Solver(pruning.keys(guard.env[3]) + pruning.keys(guard.env[4]), ENOUGH)
        full, short = pruning.go(guard, fuel, None).visits, pruning.go(guard, fuel, solver)
        settling = settled(guard, solver, short)
        whole = {engine: works[q.text(engine, "a")] for engine in "rdsw"}
        alone = {engine: works[q.text(engine, "s")] for engine in "rdsw"}
        for engine in "rdsw":
            if (whole[engine].printed, alone[engine].printed) != (seen.printed(), seen.status()):
                fail(f"{q}: {engine} prints something else")
        expected = {"r": full, "d": 0, "s": settling, "w": full}
        for runs in (whole, alone):
            if (got := {engine: run.reference for engine, run in runs.items()}) != expected:
                fail(f"{q}: the reference is entered {got} times; expected {expected}")
        # A hint is entered like a node, so the walk that `found` needs is the nodes and the hints that are looked at.
        if whole["d"].pruned != short.visits + short.hints or whole["w"].pruned != whole["d"].pruned:
            fail(f"{q}: the pruned search is entered {whole['d'].pruned} times; expected {short.visits + short.hints}")
        # Since step CA20H's repair, settling searches no more than the direct version does.
        if whole["s"].pruned != whole["d"].pruned or alone["s"].pruned > whole["s"].pruned:
            fail(f"{q}: settling makes the pruned search {whole['s'].pruned} times, and {alone['s'].pruned} for the status alone")
        if whole["r"].pruned or alone["d"].pruned or alone["w"].pruned:
            fail(f"{q}: the pruned search is entered where no answer is asked for")
        lines.append(" | ".join([f"{t} {b} {c} {fuel}", seen.status(), *map(str, (len(seen.found), full, full, settling, 0, whole["d"].pruned, whole["s"].pruned,
                                 0, alone["s"].pruned))]))
    return lines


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
