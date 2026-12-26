#!/usr/bin/env python3
"""Step CA23M: the direct list of payments with the fee, compiled, compared, counted and measured
(doc/reports/REPORT-CA23M.md). Run by hand; the study's check covers agda/clients/CA23M and agda/test/refused/CA23M only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca23m/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23m/run.py record'                the same, but write agda/ca23m/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23m/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23m/run.py memory'                live data, not timed
    python3 agda/ca23m/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected results are step CA20M's account, which draws number by number and knows no rule for the status. Calls are counted by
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
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca23m" / "recorded.txt"
PLENTY: Final = 10 ** 6                                  # more than any query here asks of the solver
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca23m: {message}")


def landed(step: str, file: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / file)
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
fees: Final = landed("ca20m", "run.py")
Case: Final = fees.Case                                 # guard, t, b, c, fuel
FEE: Final = fees.FEE

ENGINES: Final = "dghr"                                 # the arithmetic, CA20M's pruned client, the lazy search without pruning, the reference
ALL: Final = 10 ** 6


@dataclass(frozen=True)
class Page:
    skip: int
    size: int
    case: fees.Case

    def text(self, variant: str, budget: int = PLENTY) -> str:
        x = self.case
        return f"{variant} {self.skip} {self.size} {x.t} {x.b} {x.c} {budget} {x.fuel}"

    def expected(self, demand: str) -> str:
        status, found = solved(self.case)
        page = found[self.skip:self.skip + self.size]
        numbers = f"{len(page)} {sum(x + y for x, y in page)}"
        return {"a": numbers, "v": f"{numbers} {status}", "l": "".join(f"{x},{y} " for x, y in page) + status}[demand]


@cache
def solved(x: fees.Case) -> tuple[str, list[tuple[int, int]]]:
    if x in HUGE:                                        # too large to draw number by number. Every y is tried in turn.
        return "exhausted", [(x.t - 1 - 2 * y, y) for y in range(x.c, -1, -1) if 0 <= x.t - 1 - 2 * y <= x.b]
    found, complete, _ = fees.searched(x)
    return "exhausted" if complete else "cut", found


HUGE: Final = (Case(FEE, 12_001, 12_000, 6_000, 18_000), Case(FEE, 24_001, 12_000, 6_000, 18_000))


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca23m"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca23m", capture_output=True, text=True)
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
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca23m" / ".hpc" / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


LARGE: Final = [Case(FEE, t, 120, 60, fuel) for t in (0, 1, 61, 121, 181, 241, 242) for fuel in (0, 60, 90, 120, 178, 179, 180)]
MALFORMED: Final = ("da 1 1 1 1 1 1", "dx 1 1 1 1 1 1 1", "zv 1 1 1 1 1 1 1", "dfv 1 1 1 1 1 1 1", "d", "")
Fault = Callable[[Case, list[tuple[int, int]]], list[tuple[int, int]]]
FAULTS: Final[dict[str, Fault]] = {
    "the most ones first": lambda x, found: found[::-1],
    "the equation without the fee": lambda x, found: solved(replace(x, t=x.t + 1))[1],
    "the fuel left out": lambda x, found: solved(replace(x, fuel=x.b + x.c))[1],
    "the fuel taken as a number of payments": lambda x, found: solved(replace(x, fuel=x.b + x.c))[1][:x.fuel]}


def compared(programs: Programs) -> list[str]:
    cases = [x for x in fees.grid() if x.guard == FEE]
    small = [Page(i, n, x) for x in cases for i, n in ((0, 0), (0, 1), (1, 1), (1, 2), (0, ALL))]
    large = [Page(i, n, x) for x in LARGE for i, n in ((0, 0), (0, 1), (30, 10), (0, ALL))]
    huge = [Page(i, n, x) for x in HUGE for i, n in ((0, 1), (3_000, 10), (0, ALL))]
    work = [(p.text(e + d, k), p.expected(d)) for p in small for e in ENGINES for d in "lv" for k in ((0, 1, PLENTY) if e == "g" else (PLENTY,))]
    work += [(p.text(e + "l"), p.expected("l")) for p in large for e in ENGINES] + [(p.text("d" + d), p.expected(d)) for p in huge for d in "lv"]
    work += [(request, "not a request") for request in MALFORMED]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [r for r, _ in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (request, want), line in zip(part, got, strict=True):
                if line != want:
                    fail(f"'{request}' prints {line[:200]!r}; expected {want[:200]!r}")
    if any((x.b + x.c <= x.fuel) != (solved(x)[0] == "exhausted") for x in [*cases, *LARGE]):
        fail("the account doesn't have the rule")
    sizes = [min(len(solved(x)[1]), 2) for x in cases]
    lines = [f"compared: {len(small)} pages of {len(cases)} small searches ({sizes.count(0)} without a payment, {sizes.count(1)} with one, {sizes.count(2)} with more), "
             f"{len(large)} pages of large ones, {len(huge)} of huge ones, {len(work)} requests"]
    for name, faulty in FAULTS.items():                  # the small searches have to notice each of them
        wrong = [x for x in cases if faulty(x, solved(x)[1]) != solved(x)[1]]
        members = sum(sorted(faulty(x, solved(x)[1])) != sorted(solved(x)[1]) for x in wrong)
        if not wrong:
            fail(f"the grid doesn't notice: {name}")
        lines.append(f"  a faulty list, {name}: wrong for {len(wrong)} of {len(cases)} searches, by its members for {members}")
    return lines


PAGES: Final = {"none": (0, 0), "first": (0, 1), "middle": (30, 10), "all": (0, ALL)}
COUNTED: Final = [Case(FEE, 5, 4, 2, 6), Case(FEE, 5, 4, 2, 4)] + [Case(FEE, t, 120, 60, fuel) for t in (121, 0, 1, 241, 242) for fuel in (180, 100)]
FUNCTIONS: Final = {"payments": ("CA23M.Direct", "d_goes"), "tries": ("CA23M.Direct", "d_tries"), "plain": ("CA23M.Client", "du_plain"),
                    "walk": ("CA19G.Tools", "du_walk"), "reference": ("Kics.Runtime", "du_search")}
OWN: Final = {"d": ("payments", "tries"), "g": ("walk",), "h": ("plain",), "r": ("reference",)}


def counted(programs: Programs) -> list[str]:
    """How many steps or nodes each request enters. Each request is a process of its own."""
    def one(request: str) -> tuple[str, dict[str, int]]:
        tix = programs.root / f"{request.replace(' ', '-')}.tix"
        printed = programs.printed("counting", [request], tix)
        text = tix.read_text()
        return "\n".join(printed), {what: programs.entered(text, *where) for what, where in FUNCTIONS.items()}

    requests = {(x, name, e, d): Page(*page, x).text(e + d) for x in COUNTED for name, page in PAGES.items() for e in ENGINES for d in "av"}
    with ThreadPoolExecutor(4) as pool:
        seen = dict(zip(requests, pool.map(one, requests.values()), strict=True))
    lines = ["entered: for the arithmetic, steps of the list and tries for its start; for the others, nodes",
             "t b c fuel | page | arithmetic | CA20M's client | unpruned, one after the other | reference"]
    for x in COUNTED:
        for name, page in PAGES.items():
            cells = []
            for e in ENGINES:
                (said, got), (told, again) = seen[x, name, e, "a"], seen[x, name, e, "v"]
                if said != Page(*page, x).expected("a") or told != Page(*page, x).expected("v"):
                    fail(f"{x}, {name}, {e} prints {said!r} and {told!r}")
                if any(n for what, n in got.items() if what not in OWN[e]):
                    fail(f"{x}, {name}, {e}: enters another search: {got}")
                if e != "r" and again != got:
                    fail(f"{x}, {name}, {e}: the status makes work: {got}, {again}")
                if e == "d" and (got["tries"] > 3 or got["payments"] > min(page[0] + page[1], len(solved(x)[1]) + 1)):
                    fail(f"{x}, {name}: the arithmetic makes too many steps: {got}")
                cells.append(", ".join(str(got[what]) for what in OWN[e]) + (f" / {again['reference']}" if again != got else ""))
            lines.append(f"{x.t} {x.b} {x.c} {x.fuel} | {name} | " + " | ".join(cells))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

VARIANTS: Final = {"da": "**arithmetic**", "dv": "**arithmetic**, status", "gv": "CA20M's client, status", "hv": "unpruned, one after the other, rule", "ra": "reference", "rv": "reference, status"}


@dataclass(frozen=True)
class Timed:
    name: str
    case: fees.Case
    pages: tuple[str, ...]
    pruned: int                                          # how often one process does a pruned walk


TIMED: Final = [
    Timed("61 ways", Case(FEE, 121, 120, 60, 180), ("none", "first", "middle", "all"), 3), Timed("61 ways, less fuel", Case(FEE, 121, 120, 60, 100), ("first", "all"), 3),
    Timed("highest", Case(FEE, 241, 120, 60, 180), ("first", "all"), 30), Timed("too high", Case(FEE, 242, 120, 60, 180), ("first",), 30),
    Timed("below the fee", Case(FEE, 0, 120, 60, 180), ("first",), 30), Timed("the fee alone", Case(FEE, 1, 120, 60, 180), ("first",), 10),
    Timed("6,001 ways", HUGE[0], ("first", "all"), 0), Timed("the highest of 24,001", HUGE[1], ("first", "all"), 0)]


def engines(x: fees.Case) -> str:
    return "d" if x in HUGE else ENGINES                 # a search would open 72 million nodes


JOBS: Final = [(x, name, v) for x in TIMED for name in x.pages for v in VARIANTS if v[0] in engines(x.case)]


def times(x: Timed, page: str, variant: str) -> int:
    """Requests that are quick for this engine are repeated within one process."""
    if variant[0] == "d":
        return 50 if x.case in HUGE and page == "all" else 2000
    if page == "none" and variant != "rv":
        return 2000
    return x.pruned if variant[0] == "g" else 100 if variant[0] == "h" and page == "first" and len(solved(x.case)[1]) and x.case.t > 1 else 3


def run(program: Path, x: Page, variant: str, often: int, *options: str) -> dict[str, float]:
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
    jobs = JOBS
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "often in one process", "own s", "collections s", "start s", "allocated MB"])
        for turn in range(rounds + 1):                   # the first round is a warm-up
            for x, page, v in jobs if turn % 2 else reversed(jobs):
                request = Page(*PAGES[page], x.case)
                got = run(program, request, v, times(x, page, v))
                if turn:
                    table.writerow([turn, request.text(v), times(x, page, v), got["mut_wall_seconds"], got["GC_wall_seconds"], got["init_wall_seconds"], f"{got['bytes allocated'] / 1e6:.3f}"])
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
        print(f"{title}\npayment | page | " + " | ".join(VARIANTS.values()))
        for x, page in ((x, page) for x in TIMED for page in x.pages):
            cells = [spread([scale * sum(float(row[c]) for c in columns) / int(row["often in one process"]) for row in groups[Page(*PAGES[page], x.case).text(v)]]) if v[0] in engines(x.case) else "-" for v in VARIANTS]
            print(f"{x.name}: {x.case.t}, {x.case.b}, {x.case.c}; {x.case.fuel} | {page} | " + " | ".join(cells if columns != ("allocated MB",) else [cell.split(" ")[0] for cell in cells]))
    print(f"start of a process, ms: {spread([1000 * float(row['start s']) for rows in groups.values() for row in rows])}")


def memory(program: Path) -> None:
    """The most that a collection found in use, for one request. Every collection is a full one: after each 256 kB of
    allocation."""
    variants = [v for v in VARIANTS if v in ("dv", "gv", "hv", "rv")]
    jobs = [(x, page, v) for x in TIMED for page in x.pages for v in variants if v[0] in engines(x.case)]

    def live(job: tuple[Timed, str, str]) -> str:
        x, page, v = job
        return f"{run(program, Page(*PAGES[page], x.case), v, 1, '-G1', '-A256k')['max_live_bytes'] / 1e6:.2f}"
    with ThreadPoolExecutor(3) as pool:                  # nothing is timed here
        found = dict(zip(jobs, pool.map(live, jobs), strict=True))
    print("live MB, the most that a collection found\npayment | page | " + " | ".join(VARIANTS[v] for v in variants))
    for x, page in ((x, page) for x in TIMED for page in x.pages):
        print(f"{x.name}: {x.case.t}, {x.case.b}, {x.case.c}; {x.case.fuel} | {page} | " + " | ".join(found.get((x, page, v), "-") for v in variants))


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
