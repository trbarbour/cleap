#!/usr/bin/env python3
"""Step CA20A: a payment client with indexed answers and a direct status, compiled, compared, counted and measured
(doc/reports/REPORT-CA20A.md). Run by hand; the study's check covers agda/clients/CA20A and agda/test/refused/CA20A only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca20a/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca20a/run.py record'                the same, but write agda/ca20a/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca20a/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca20a/run.py memory'                live data, not timed
    python3 agda/ca20a/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected results are step CA11H's account, which solves the equation, and the expected calls step CA18B's. Calls are counted by
GHC (`-fhpc`) in a program of its own, built with -O0; no source is changed for it. Times come from GHC's runtime, which
tells the program's own time and that of collections apart from the start of the process.
"""
import csv
import os
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca20a" / "recorded.txt"
PLENTY: Final = 10 ** 6                                  # more than any query here asks of the solver
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca20a: {message}")


def landed(step: str, file: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / file)
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
paid: Final = landed("ca11h", "run.py")
pruning: Final = landed("ca18b", "replay.py")

ENGINES: Final = {"r": "reference", "u": "CA19G, no index, settled", "i": "CA19G, index, settled", "d": "CA19H's direct", "f": "the client",
                  "w": "reference first", "x": "settled status first", "a": "walk again first"}


@dataclass(frozen=True)
class Case:
    t: int
    b: int
    c: int
    fuel: int

    def text(self, variant: str, budget: int = PLENTY) -> str:
        return f"{variant} {self.t} {self.b} {self.c} {budget} {self.fuel}"

    def expected(self, demand: str) -> str:
        status, found = solved(self)
        numbers = f"{len(found)} {sum(x + y for x, y in found)}"
        return {"a": numbers, "v": f"{numbers} {status}", "s": status, "l": "".join(f"{x},{y} " for x, y in found) + status}[demand]


@cache
def solved(x: Case) -> tuple[str, list[tuple[int, int]]]:
    status, found = paid.predicted("t", x.t, x.b, x.c, x.fuel)
    return status, found


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca20a"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca20a", capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")

    def printed(self, name: str, requests: list[str], counts: Path) -> list[str]:
        counts.unlink(missing_ok=True)
        done = subprocess.run([str(self.root / name / "Main")], input="".join(r + "\n" for r in requests), capture_output=True, text=True, timeout=600,
                              env={**os.environ, "LANG": "C.UTF-8", "HPCTIXFILE": str(counts)}, cwd=self.root)
        if done.returncode != 0:
            fail(f"the program stopped: {done.stderr}")
        return done.stdout.splitlines()

    def entered(self, counts: str, module: str, function: str) -> int:
        """How often the function of that name in the generated module was entered, read as in step CA19H."""
        name = f"MAlonzo.Code.{module}"
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca20a" / ".hpc" / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


def grid() -> Iterator[Case]:
    for b in range(5):
        for c in range(4):
            for t in range(b + 2 * c + 2):
                for fuel in range(b + c + 2):
                    yield Case(t, b, c, fuel)


LARGE: Final = [Case(t, 120, 60, fuel) for t in (0, 120, 240, 241) for fuel in (0, 90, 179, 180)] + [Case(120, 120, 1, 121)]
MALFORMED: Final = ("fa 1 1 1 1", "fx 1 1 1 1 1", "zv 1 1 1 1 1", "f", "fv 1 1 1 1 1 1")


def compared(programs: Programs) -> list[str]:
    small = list(grid())
    work = [(x.text(e + d, k), x.expected(d)) for x in small for e in ENGINES for d in "ls" for k in ((PLENTY,) if e == "r" else (0, 1, PLENTY))]
    work += [(x.text(e + "l"), x.expected("l")) for x in LARGE for e in "rdfa"]
    work += [(request, "not a request") for request in MALFORMED]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [r for r, _ in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (request, want), line in zip(part, got, strict=True):
                if line != want:
                    fail(f"'{request}' prints {line[:200]!r}; expected {want[:200]!r}")
    # Rules for the status that are wrong in one thing each. The grid has to notice them.
    faults = {"one unit too few is enough": lambda x: x.b + x.c <= x.fuel + 1, "one unit too many is asked for": lambda x: x.b + x.c < x.fuel,
              "the walked part tells": lambda x: not pruned(x).cut}
    lines = [f"compared: {len(small)} small payments and {len(LARGE)} large ones, {len(work)} requests, all payments in order and the status"]
    for name, fault in faults.items():
        wrong = sum(fault(x) != (solved(x)[0] == "exhausted") for x in small)
        if not wrong:
            fail(f"the grid doesn't notice: {name}")
        lines.append(f"  a wrong rule, {name}: noticed at {wrong} small payments")
    return lines


@cache
def pruned(x: Case) -> pruning.Report:
    guard = pruning.payment(x.t, x.b, x.c)
    return pruning.go(guard, x.fuel, pruning.Solver(pruning.keys(guard.env[3]) + pruning.keys(guard.env[4]), PLENTY))


COUNTED: Final = [Case(0, 0, 0, 0), Case(4, 4, 2, 5), Case(4, 4, 2, 6), Case(120, 120, 1, 121), Case(120, 120, 60, 0)] + [Case(t, 120, 60, fuel) for t in (120, 240, 241) for fuel in (90, 180)]
FUNCTIONS: Final = {"reference": ("Kics.Runtime", "du_search"), "walk": ("CA19G.Tools", "du_walk"), "prune": ("CA15E.Prune", "du_prune"),
                    "settled": ("CA19G.Tools", "du_settled'45'by"), "opens": ("CA15E.Prune", "d_opens")}


def counted(programs: Programs) -> list[str]:
    """Exact expectations for the reference, the walk and what settling is made of. Each request is a process of its own."""
    def one(request: str) -> tuple[str, dict[str, int]]:
        tix = programs.root / f"{request.replace(' ', '-')}.tix"
        printed = programs.printed("counting", [request], tix)
        text = tix.read_text()
        return "\n".join(printed), {what: programs.entered(text, *where) for what, where in FUNCTIONS.items()}

    requests = {(x, e, d): x.text(e + d) for x in COUNTED for e in ENGINES for d in "vs"}
    with ThreadPoolExecutor(4) as pool:
        seen = dict(zip(requests, pool.map(one, requests.values()), strict=True))
    lines = ["calls, when the payments and the status are asked for", "t b c fuel | reference nodes | nodes of the walk: d, f, i, u | again first | skipped subtrees settled: i, u | reference nodes for these | steps along the unknowns for these | by the client"]
    for x in COUNTED:
        guard = pruning.payment(x.t, x.b, x.c)
        full, short = pruning.go(guard, x.fuel, None).visits, pruned(x)
        once = short.visits + short.hints
        for e in ENGINES:
            for d in "vs":
                printed, got = seen[x, e, d]
                if printed != x.expected(d):
                    fail(f"{x.text(e + d)} prints {printed!r}")
                payments = d == "v"
                want = {"reference": full if e in "rw" else 0, "walk": once * {"f": payments, "w": payments, "i": 1, "u": 1, "x": 1 + payments, "a": 1 + payments}.get(e, 0),
                        "prune": once * (payments and e == "d"), "settled": 0, "opens": 0}
                if e in "iux":                           # these settle: the same for each of them, whatever else is asked
                    want |= {what: seen[x, "i", "v"][1][what] for what in ("reference", "settled", "opens")}
                if got != want:
                    fail(f"{x.text(e + d)}: calls {got}; expected {want}")
        settled = seen[x, "i", "v"][1]
        if short.skips and not settled["settled"]:
            fail(f"{x}: nothing is settled, so the control shows nothing")
        lines.append(f"{x.t} {x.b} {x.c} {x.fuel} | {full} | {once} | {2 * once} | {settled['settled']} | {settled['reference']} | {settled['opens']} | 0, 0 and 0")
    return [*lines, "for the status alone the client enters none of these functions"]


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

VARIANTS: Final = {"rv": "reference", "uv": "no index, settled", "iv": "index, settled", "dv": "no index, rule", "fv": "**client**",
                   "ia": "index, no status", "wv": "client after a reference walk", "av": "client after another walk"}


@dataclass(frozen=True)
class Timed:
    name: str
    case: Case
    often: int                                           # how often the request stands in one input
    single: str                                          # but once for these engines, which are slow here


TIMED: Final = [
    Timed("61 ways", Case(120, 120, 60, 180), 1, ""), Timed("one way", Case(240, 120, 60, 180), 50, "rw"), Timed("no way", Case(241, 120, 60, 180), 50, "rw"),
    Timed("many ways, cut", Case(120, 120, 60, 90), 1, ""), Timed("one way, cut", Case(240, 120, 60, 90), 50, "rwiu"), Timed("no way, cut", Case(241, 120, 60, 90), 50, "rwiu"),
    Timed("weak guard", Case(120, 120, 1, 121), 10, "iu"), Timed("target zero", Case(0, 120, 60, 180), 5, "rwiu"),
    Timed("small", Case(4, 4, 2, 6), 1000, ""), Timed("no coins", Case(0, 0, 0, 0), 10000, ""), Timed("no fuel", Case(120, 120, 60, 0), 50, "")]


def times(x: Timed, variant: str) -> int:
    return 1 if variant != "ia" and variant[0] in x.single else x.often


def run(program: Path, x: Case, variant: str, often: int, *options: str) -> dict[str, float]:
    """What GHC's runtime says of one process, after its output was compared."""
    with tempfile.TemporaryDirectory() as name:
        numbers = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{MEMORY_LIMIT}", f"-t{numbers}", "--machine-readable", *options, "-RTS"], input=(x.text(variant) + "\n") * often,
                              capture_output=True, text=True, timeout=TIME_LIMIT, env={**os.environ, "LANG": "C.UTF-8"})
        if done.returncode != 0 or done.stdout != (x.expected(variant[1]) + "\n") * often:
            fail(f"'{x.text(variant)}' prints {done.stdout[:200]!r}")
        return {key: float(value) for key, value in re.findall(r'\("([^"]+)", "([\d.e+-]+)"\)', numbers.read_text())}


def measure(program: Path, rounds: int, raw: Path) -> None:
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; limits {TIME_LIMIT:.0f} s, heap {MEMORY_LIMIT}; "
          f"one warm-up, then {rounds} rounds; GHC's flags: Agda's own and -rtsopts", flush=True)
    jobs = [(x, v) for x in TIMED for v in VARIANTS]
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "often in one process", "own s", "collections s", "start s", "allocated MB"])
        for turn in range(rounds + 1):                   # the first round is a warm-up
            for x, v in jobs if turn % 2 else reversed(jobs):
                got = run(program, x.case, v, times(x, v))
                if turn:
                    table.writerow([turn, x.case.text(v), times(x, v), got["mut_wall_seconds"], got["GC_wall_seconds"], got["init_wall_seconds"], f"{got['bytes allocated'] / 1e6:.3f}"])
    print(f"measured: {len(jobs)} requests, {rounds} times each, every output compared; none stopped or skipped")
    table_of(raw)


def spread(values: list[float]) -> str:
    middle = statistics.median(values)
    digits = 0 if middle >= 100 else 1 if middle >= 10 else 2 if middle >= 0.1 else 4
    return f"{middle:,.{digits}f} ({min(values):,.{digits}f}-{max(values):,.{digits}f})"


def table_of(raw: Path) -> None:
    """From the raw samples alone. All figures are for one request."""
    groups: dict[str, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault(row["request"], []).append(row)
    for title, columns, scale in (("ms, collections included, median (range)", ("own s", "collections s"), 1000), ("of these in collections, ms", ("collections s",), 1000), ("allocated MB", ("allocated MB",), 1)):
        print(f"{title}\npayment | " + " | ".join(VARIANTS.values()))
        for x in TIMED:
            cells = [spread([scale * sum(float(row[c]) for c in columns) / int(row["often in one process"]) for row in groups[x.case.text(v)]]) for v in VARIANTS]
            print(f"{x.name}: {x.case.t}, {x.case.b}, {x.case.c}; {x.case.fuel} | " + " | ".join(cells if columns != ("allocated MB",) else [cell.split(" ")[0] for cell in cells]))
    print(f"start of a process, ms: {spread([1000 * float(row['start s']) for rows in groups.values() for row in rows])}")


def memory(program: Path) -> None:
    """The most that a collection found in use, for one request. Every collection is a full one: after each megabyte of
    allocation in the long runs, and after each 64 kB in the others."""
    variants = [v for v in VARIANTS if v[0] not in "wa"]
    jobs = [(x, v) for x in TIMED if x.name != "no coins" for v in variants]

    def live(job: tuple[Timed, str]) -> str:
        x, v = job
        long = x.case.c == 60 and x.case.fuel > 0
        return f"{run(program, x.case, v, 1, '-G1', '-A1m' if long else '-A64k')['max_live_bytes'] / 1e6:.2f}"
    with ThreadPoolExecutor(3) as pool:                  # nothing is timed here
        found = dict(zip(jobs, pool.map(live, jobs), strict=True))
    print("live MB, the most that a collection found\npayment | " + " | ".join(VARIANTS[v] for v in variants))
    for x in TIMED:
        if x.name != "no coins":
            print(f"{x.name}: {x.case.t}, {x.case.b}, {x.case.c}; {x.case.fuel} | " + " | ".join(found[x, v] for v in variants))


def main() -> None:
    sys.setrecursionlimit(100_000)
    rounds, raw, command = 0, Path(), ""
    match sys.argv[1:]:
        case ["check" | "record" | "memory" as command]:
            pass
        case ["table", file]:
            table_of(Path(file))
            return
        case ["measure" as command, number, file] if number.isdigit() and int(number) >= 7:
            rounds, raw = int(number), Path(file).resolve()
        case _:
            sys.exit(__doc__)
    if shutil.which("agda") is None:
        fail("needs `agda` of the study's pin on the PATH")
    with tempfile.TemporaryDirectory() as name:
        programs = Programs(Path(name))
        usual = programs.root / "usual" / "Main"
        if command in ("check", "record"):
            with ThreadPoolExecutor(2) as pool:
                list(pool.map(programs.build, ("usual", "counting")))
            report = "\n".join([*compared(programs), *counted(programs)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
            return
        programs.build("usual")
        if command == "measure":
            measure(usual, rounds, raw)
        else:
            memory(usual)


if __name__ == "__main__":
    main()
