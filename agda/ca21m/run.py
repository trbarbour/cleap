#!/usr/bin/env python3
"""Step CA21M: some of the payments, with a direct status, compiled, compared, counted and measured
(doc/reports/REPORT-CA21M.md). Run by hand; the study's check covers agda/clients/CA21M and agda/test/refused/CA21M only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca21m/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca21m/run.py record'                the same, but write agda/ca21m/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca21m/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca21m/run.py memory'                live data, not timed
    python3 agda/ca21m/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected results are step CA11H's account, which solves the equation. Calls are counted by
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
RECORDED: Final = HERE / "ca21m" / "recorded.txt"
PLENTY: Final = 10 ** 6                                  # more than any query here asks of the solver
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca21m: {message}")


def landed(step: str, file: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / file)
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
paid: Final = landed("ca11h", "run.py")

ENGINES: Final = {"p": "the client", "s": "strict control", "g": "CA19G's walk, rule", "r": "reference", "q": "reference, rule", "h": "unpruned, one after the other, rule"}
ALL: Final = 10 ** 6


@dataclass(frozen=True)
class Case:
    t: int
    b: int
    c: int
    fuel: int


@dataclass(frozen=True)
class Page:
    skip: int
    size: int
    case: Case

    def text(self, variant: str, budget: int = PLENTY) -> str:
        x = self.case
        return f"{variant} {self.skip} {self.size} {x.t} {x.b} {x.c} {budget} {x.fuel}"

    def expected(self, demand: str) -> str:
        status, found = solved(self.case)
        page = found[self.skip:self.skip + self.size]
        numbers = f"{len(page)} {sum(x + y for x, y in page)}"
        return {"a": numbers, "v": f"{numbers} {status}", "l": "".join(f"{x},{y} " for x, y in page) + status}[demand]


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
        for part in ("src", "clients", "ca21m"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca21m", capture_output=True, text=True)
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
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca21m" / ".hpc" / f"{name}.mix").read_text())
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


LARGE: Final = [Case(t, 120, 60, fuel) for t in (0, 120, 240, 241) for fuel in (0, 90, 180)] + [Case(120, 120, 1, 121)]
MALFORMED: Final = ("pa 1 1 1 1 1 1", "px 1 1 1 1 1 1 1", "zv 1 1 1 1 1 1 1", "p", "")


def compared(programs: Programs) -> list[str]:
    small = [Page(i, n, x) for x in grid() for i, n in ((0, 0), (0, 1), (1, 1), (1, 2), (0, ALL))]
    work = [(p.text(e + d, k), p.expected(d)) for p in small for e in ENGINES for d in "lv" for k in ((PLENTY,) if e in "rqh" or d == "v" else (0, 1, PLENTY))]
    large = [Page(i, n, x) for x in LARGE for i, n in ((0, 0), (0, 1), (30, 10), (0, ALL))]
    work += [(p.text(e + "l"), p.expected("l")) for p in large for e in "pgrh"]
    work += [(request, "not a request") for request in MALFORMED]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [r for r, _ in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (request, want), line in zip(part, got, strict=True):
                if line != want:
                    fail(f"'{request}' prints {line[:200]!r}; expected {want[:200]!r}")
    # Faulty replies. The grid has to notice them.
    faults = {"the status of the page alone": lambda p: "exhausted" if p.size <= len(solved(p.case)[1][p.skip:]) else solved(p.case)[0],
              "one unit too few is enough": lambda p: "exhausted" if p.case.b + p.case.c <= p.case.fuel + 1 else "cut"}
    lines = [f"compared: {len(small)} pages of small payments and {len(large)} of large ones, {len(work)} requests"]
    for name, fault in faults.items():
        wrong = sum(fault(p) != solved(p.case)[0] for p in small)
        if not wrong:
            fail(f"the grid doesn't notice: {name}")
        lines.append(f"  a faulty status, {name}: noticed at {wrong} pages")
    return lines


PAGES: Final = {"none": (0, 0), "first": (0, 1), "middle": (30, 10), "all": (0, ALL)}
COUNTED: Final = [Case(4, 4, 2, 6), Case(120, 120, 60, 180), Case(120, 120, 60, 90), Case(240, 120, 60, 180), Case(241, 120, 60, 180), Case(241, 120, 60, 90), Case(0, 120, 60, 180),
                  Case(120, 120, 1, 121)]
FUNCTIONS: Final = {"client": ("CA21M.Client", "du_list"), "tails": ("CA21M.Client", "du__then_"), "plain": ("CA21M.Client", "du_plain"), "walk": ("CA19G.Tools", "du_walk"), "reference": ("Kics.Runtime", "du_search")}


def counted(programs: Programs) -> list[str]:
    """How many nodes each request enters, and how many list cells the client joins. Each request is a process of its own."""
    def one(request: str) -> tuple[str, dict[str, int]]:
        tix = programs.root / f"{request.replace(' ', '-')}.tix"
        printed = programs.printed("counting", [request], tix)
        text = tix.read_text()
        return "\n".join(printed), {what: programs.entered(text, *where) for what, where in FUNCTIONS.items()}

    # The reference is slow here. For the large payments it answers the two shortest pages.
    requests = {(x, name, e, d): Page(*page, x).text(e + d) for x in COUNTED for name, page in PAGES.items() for e in ENGINES for d in "av"
                if e not in "rq" or x.c < 60 or name in ("none", "first")}
    with ThreadPoolExecutor(4) as pool:
        seen = dict(zip(requests, pool.map(one, requests.values()), strict=True))
    lines = ["nodes entered, and for the client and the control also joined cells. With the status the counts are the same, but for the reference",
             "t b c fuel | page | client | strict control | CA19G's walk | unpruned, one after the other: nodes, joined cells | reference | reference, with its status"]
    for x in COUNTED:
        whole = seen[x, "all", "p", "a"][1]
        for name, page in PAGES.items():
            for e in ENGINES:
                for d in "av":
                    if (x, name, e, d) not in seen:
                        continue
                    printed, got = seen[x, name, e, d]
                    if printed != Page(*page, x).expected(d):
                        fail(f"{x}, {name}, {e + d} prints {printed!r}")
                    if d == "v" and e != "r" and got != seen[x, name, e, "a"][1]:
                        fail(f"{x}, {name}, {e}: the rule makes work: {got}")
                    if e in "rqh" and (got["client"] or got["walk"]) or e in "psgh" and got["reference"]:
                        fail(f"{x}, {name}, {e}: enters another search: {got}")
            at = {e: seen[x, name, e, "a"][1] for e in ENGINES if (x, name, e, "a") in seen}
            if at["s"]["client"] != whole["client"] or at["g"]["walk"] != (whole["client"] if page[1] else 0):
                fail(f"{x}, {name}: the control has {at['s']}, the walk {at['g']}, and the client's whole list {whole}")
            if not page[1] and any(any(at[e].values()) for e in "pgrqh"):
                fail(f"{x}: an empty page makes work: {at}")
            if at.get("q") != at.get("r"):
                fail(f"{x}, {name}: the reference's payments make {at['r']} or {at['q']}")
            lines.append(f"{x.t} {x.b} {x.c} {x.fuel} | {name} | {at['p']['client']}, {at['p']['tails']} | {at['s']['client']}, {at['s']['tails']} | {at['g']['walk']} | {at['h']['plain']}, {at['h']['tails']} | "
                         + (f"{at['r']['reference']} | {seen[x, name, 'r', 'v'][1]['reference']}" if "r" in at else "not run | not run"))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

VARIANTS: Final = {"pa": "**client**", "pv": "**client**, status", "sv": "strict control, status", "ga": "CA19G's walk", "gv": "CA19G's walk, status",
                   "ra": "reference", "rv": "reference, status", "qv": "reference, status by the rule", "ha": "unpruned, one after the other"}


@dataclass(frozen=True)
class Timed:
    name: str
    case: Case
    pages: tuple[str, ...]
    often: int                                           # how often the client's request stands in one input


TIMED: Final = [
    Timed("61 ways", Case(120, 120, 60, 180), ("none", "first", "middle", "all"), 4), Timed("one way", Case(240, 120, 60, 180), ("first", "all"), 50),
    Timed("no way", Case(241, 120, 60, 180), ("first",), 50), Timed("61 ways, cut", Case(120, 120, 60, 90), ("first", "middle", "all"), 4),
    Timed("weak guard", Case(120, 120, 1, 121), ("first", "all"), 20), Timed("target zero", Case(0, 120, 60, 180), ("first",), 5)]
JOBS: Final = [(x, name, v) for x in TIMED for name in x.pages for v in VARIANTS]


def times(x: Timed, page: str, variant: str) -> int:
    """Requests that are quick for this engine are repeated within one process."""
    if page == "none" and variant not in ("rv", "sv"):
        return 2000
    if variant == "ha" and page == "first" and x.name in ("61 ways", "61 ways, cut", "one way"):
        return 50
    return 1 if variant[0] in "rqh" and x.name != "weak guard" else x.often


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
            cells = [spread([scale * sum(float(row[c]) for c in columns) / int(row["often in one process"]) for row in groups[Page(*PAGES[page], x.case).text(v)]]) for v in VARIANTS]
            print(f"{x.name}: {x.case.t}, {x.case.b}, {x.case.c}; {x.case.fuel} | {page} | " + " | ".join(cells if columns != ("allocated MB",) else [cell.split(" ")[0] for cell in cells]))
    print(f"start of a process, ms: {spread([1000 * float(row['start s']) for rows in groups.values() for row in rows])}")


def memory(program: Path) -> None:
    """The most that a collection found in use, for one request. Every collection is a full one: after each megabyte of
    allocation in the long runs, and after each 64 kB in the others."""
    variants = [v for v in VARIANTS if v in ("pv", "sv", "gv", "rv", "ha")]
    jobs = [(x, page, v) for x in TIMED for page in x.pages for v in variants]

    def live(job: tuple[Timed, str, str]) -> str:
        x, page, v = job
        return f"{run(program, Page(*PAGES[page], x.case), v, 1, '-G1', '-A1m' if x.case.c == 60 else '-A64k')['max_live_bytes'] / 1e6:.2f}"
    with ThreadPoolExecutor(3) as pool:                  # nothing is timed here
        found = dict(zip(jobs, pool.map(live, jobs), strict=True))
    print("live MB, the most that a collection found\npayment | page | " + " | ".join(VARIANTS[v] for v in variants))
    for x, page in ((x, page) for x in TIMED for page in x.pages):
        print(f"{x.name}: {x.case.t}, {x.case.b}, {x.case.c}; {x.case.fuel} | {page} | " + " | ".join(found[x, page, v] for v in variants))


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
