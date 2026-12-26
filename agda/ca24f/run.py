#!/usr/bin/env python3
"""Step CA24F: a page of payments computed at its place, compiled, compared, counted and measured
(doc/reports/REPORT-CA24F.md). Run by hand; the study's check covers agda/clients/CA24F and agda/test/refused/CA24F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca24f/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24f/run.py record'                the same, but write agda/ca24f/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24f/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24f/run.py memory'                live data, not timed
    python3 agda/ca24f/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected results are step CA20M's account, which draws number by number and knows no formula; for targets that are too large
for it, every number of twos is tried in turn. Calls are counted by GHC (`-fhpc`) in a program of its own, built with -O0.
Times come from GHC's runtime, which tells the program's own time and that of collections apart from the start of the process.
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
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca24f" / "recorded.txt"
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"
Pairs = list[tuple[int, int]]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca24f: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
fees: Final = landed("ca20m")


@dataclass(frozen=True)
class Query:
    t: int
    b: int
    c: int
    fuel: int


MILLION: Final = Query(2_000_001, 2_000_000, 1_000_000, 3_000_000)      # 1,000,001 payments
SCARCE: Final = Query(2_000_001, 2_000_000, 1_000_000, 1_500_000)       # the same target, not all of them paid for


@cache
def solved(q: Query) -> tuple[str, Pairs]:
    """Status and payments, in the order of the search."""
    if q.t > 1000:
        found = [(q.t - 1 - 2 * y, y) for y in range(q.c, -1, -1) if 0 <= q.t - 1 - 2 * y <= q.b]
        return ("exhausted" if q.b + q.c <= q.fuel else "cut"), [(x, y) for x, y in found if price(q, x, y) <= q.fuel]
    found, complete, _ = fees.searched(fees.Case(fees.FEE, q.t, q.b, q.c, q.fuel))
    return "exhausted" if complete else "cut", found


def price(q: Query, x: int, y: int) -> int:
    """What the draw of x among 0 to b and of y among 0 to c costs. Compared with the search on every small case."""
    return min(q.b - x + 1, q.b) + min(q.c - y + 1, q.c)


@dataclass(frozen=True)
class Page:
    skip: int
    size: int
    query: Query

    def text(self, variant: str) -> str:
        q = self.query
        return f"{variant} {self.skip} {self.size} {q.t} {q.b} {q.c} {q.fuel}"

    def expected(self, demand: str) -> str:
        status, found = solved(self.query)
        page = found[self.skip:self.skip + self.size]
        numbers = f"{len(page)} {sum(x + y for x, y in page)}"
        return {"a": numbers, "v": f"{numbers} {status}", "l": "".join(f"{x},{y} " for x, y in page) + status, "k": str(len(found))}[demand]


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca24f"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca24f", capture_output=True, text=True)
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
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca24f" / ".hpc" / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


ALL: Final = 10 ** 6
SMALL: Final = [Query(t, b, c, m) for t in range(9) for b in range(5) for c in range(4) for m in range(b + c + 2)]
LARGE: Final = [Query(t, 120, 60, m) for t in (0, 1, 61, 121, 181, 241, 242) for m in (0, 60, 90, 120, 178, 179, 180)]
FAR: Final = (0, 1, 999_990, 1_000_000, 1_000_001, 10 ** 30)
MALFORMED: Final = ("ja 1 1 1 1 1", "jx 1 1 1 1 1 1", "zv 1 1 1 1 1 1", "zk 1 1 1 1 1 1", "jv 1 1 1 1 1 1 1", "j", "")
FAULTS: Final = {
    "no test for the end": lambda q, i, n, y, x: [(x + 2 * i + 2 * k, y - i - k) if k <= y - i else (x + 2 * i + 2 * k, 0) for k in range(n if y >= i else min(n, 1)) if x + 2 * i + 2 * k <= q.b and (k <= y - i or y < i)],
    "one more one for each place": lambda q, i, n, y, x: [(x + i + 2 * k, y - i - k) for k in range(n) if k <= y - i and x + i + 2 * k <= q.b],
    "the offset one too large": lambda q, i, n, y, x: solved(q)[1][i + 1:i + 1 + n],
    "the start of plenty of fuel": lambda q, i, n, y, x: solved(Query(q.t, q.b, q.c, q.b + q.c))[1][i:i + n]}


def compared(programs: Programs) -> list[str]:
    small = [Page(i, n, q) for q in SMALL for i in range(len(solved(q)[1]) + 2) for n in (0, 1, 2, ALL)]
    large = [Page(i, n, q) for q in LARGE for k in (len(solved(q)[1]),) for i in {0, 1, k // 2, max(k - 1, 0), k, k + 1, 10 ** 30} for n in (0, 1, 10, ALL)]
    huge = [Page(i, 10, q) for q in (MILLION, SCARCE) for i in FAR]
    work = [(p.text(e + d), p.expected(d)) for p in (*small, *large) for e in "js" for d in "lv"]
    work += [(p.text("j" + d), p.expected(d)) for p in huge for d in "lav"]
    work += [(Page(0, 0, q).text(e + "k"), Page(0, 0, q).expected("k")) for q in (*SMALL, *LARGE, MILLION, SCARCE) for e in "js"]
    work += [(request, "not a request") for request in MALFORMED]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [r for r, _ in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (request, want), line in zip(part, got, strict=True):
                if line != want:
                    fail(f"'{request}' prints {line[:200]!r}; expected {want[:200]!r}")
    for q in (*SMALL, *LARGE):                           # the formula for large targets, against the search
        ways = [(q.t - 1 - 2 * y, y) for y in range(q.c, -1, -1) if 0 <= q.t - 1 - 2 * y <= q.b]
        if solved(q) != ("exhausted" if q.b + q.c <= q.fuel else "cut", [w for w in ways if price(q, *w) <= q.fuel]):
            fail(f"the account of prices is wrong for {q}")
    empty = [p for p in small if not solved(p.query)[1][p.skip:p.skip + p.size]]
    lines = [f"compared: {len(small)} pages of {len(SMALL)} small searches ({len(empty)} pages without a payment, {sum(solved(p.query)[0] == 'cut' for p in empty)} of them cut), "
             f"{len(large)} of {len(LARGE)} larger ones, {len(huge)} of two with up to 1,000,001 payments, {len(work)} requests"]
    for name, faulty in FAULTS.items():
        pages = [p for p in small if solved(p.query)[1]]
        wrong = sum(faulty(p.query, p.skip, min(p.size, 20), *solved(p.query)[1][0][::-1]) != solved(p.query)[1][p.skip:p.skip + min(p.size, 20)] for p in pages)
        if not wrong:
            fail(f"the grid doesn't notice: {name}")
        lines.append(f"  a faulty page, {name}: wrong for {wrong} of {len(pages)}")
    return lines


ENTERED: Final = {"steps of the list": ("CA23M.Direct", "d_goes"), "tries of the slice": ("CA23M.Direct", "d_tries"), "tries of the jump": ("CA24F.Jump", "d_try'45'start")}
OFFSETS: Final = (0, 10, 100, 1000, 10_000, 100_000, 999_990, 1_000_000, 1_000_001)


def counted(programs: Programs) -> list[str]:
    """How many steps each request enters. Each request is a process of its own."""
    def one(request: str) -> tuple[str, list[int]]:
        tix = programs.root / f"{request.replace(' ', '-')}.tix"
        printed = programs.printed("counting", [request], tix)
        text = tix.read_text()
        return "\n".join(printed), [programs.entered(text, *where) for where in ENTERED.values()]

    pages = [Page(i, 10, q) for q in (MILLION, SCARCE) for i in OFFSETS]
    requests = {(p, e, d): p.text(e + d) for p in pages for e in "js" for d in "av"} | {(Page(0, 0, q), e, "k"): Page(0, 0, q).text(e + "k") for q in (MILLION, SCARCE) for e in "js"}
    with ThreadPoolExecutor(4) as pool:
        seen = dict(zip(requests, pool.map(one, requests.values()), strict=True))
    lines = ["entered, for ten payments at an offset: steps of the list / tries for the start", "t b c fuel | offset | computed at its place | slice of the list"]
    for (p, e, d), (said, got) in seen.items():
        if said != p.expected(d):
            fail(f"{p.text(e + d)} prints {said!r}")
        if d == "v" and got != seen[p, e, "a"][1]:
            fail(f"{p.text(e + d)}: the status makes work")
        if e == "j" and (got[0] > min(p.size, len(p.expected("l").split())) or got[1] or got[2] > 3):
            fail(f"{p.text(e + d)}: too many steps: {got}")
    for p in pages:
        j, s = seen[p, "j", "a"][1], seen[p, "s", "a"][1]
        lines.append(f"{p.query.t} {p.query.b} {p.query.c} {p.query.fuel} | {p.skip} | {j[0]} / {j[2]} | {s[0]} / {s[1]}")
    for q in (MILLION, SCARCE):
        j, s = seen[Page(0, 0, q), "j", "k"][1], seen[Page(0, 0, q), "s", "k"][1]
        lines.append(f"{q.t} {q.b} {q.c} {q.fuel} | the number of payments | {j[0]} / {j[2]} | {s[0]} / {s[1]}")
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

ENGINES: Final = {"j": "**at its place**", "s": "slice of the list"}
TIMED: Final = [(i, "v") for i in OFFSETS] + [(0, "k")]
JOBS: Final = [(i, d, e) for i, d in TIMED for e in ENGINES]


def label(i: int, d: str) -> str:
    return "the number of payments" if d == "k" else f"ten from {i:,}"


def times(i: int, d: str, e: str) -> int:
    """Requests that are quick are repeated within one process."""
    return 5000 if e == "j" or (d == "v" and i <= 10) else 5 if d == "k" or i > 100_000 else max(20, 200_000 // i)


def run(program: Path, i: int, d: str, e: str, often: int, *options: str) -> dict[str, float]:
    """What GHC's runtime says of one process, after its output was compared."""
    page = Page(i, 10, MILLION)
    with tempfile.TemporaryDirectory() as name:
        numbers = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{MEMORY_LIMIT}", f"-t{numbers}", "--machine-readable", *options, "-RTS"], input=(page.text(e + d) + "\n") * often,
                              capture_output=True, text=True, timeout=TIME_LIMIT, env={**os.environ, "LANG": "C.UTF-8"})
        if done.returncode != 0 or done.stdout != (page.expected(d) + "\n") * often:
            fail(f"'{page.text(e + d)}' prints {done.stdout[:200]!r}")
        return {key: float(value) for key, value in re.findall(r'\("([^"]+)", "([\d.e+-]+)"\)', numbers.read_text())}


def measure(program: Path, rounds: int, raw: Path) -> None:
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; limits {TIME_LIMIT:.0f} s, heap {MEMORY_LIMIT}; "
          f"one warm-up, then {rounds} rounds; GHC's flags: Agda's own and -rtsopts", flush=True)
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "often in one process", "own s", "collections s", "start s", "allocated MB"])
        for turn in range(rounds + 1):                   # the first round is a warm-up
            for i, d, e in JOBS if turn % 2 else reversed(JOBS):
                got = run(program, i, d, e, times(i, d, e))
                if turn:
                    table.writerow([turn, Page(i, 10, MILLION).text(e + d), times(i, d, e), got["mut_wall_seconds"], got["GC_wall_seconds"], got["init_wall_seconds"], f"{got['bytes allocated'] / 1e6:.3f}"])
    print(f"measured: {len(JOBS)} requests, {rounds} times each, every output compared; none stopped or skipped")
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
    print(f"of the payments for {MILLION.t}, {MILLION.b}, {MILLION.c}; fuel {MILLION.fuel}")
    for title, columns, scale in (("ms, collections included, median (range)", ("own s", "collections s"), 1000), ("allocated MB", ("allocated MB",), 1)):
        print(f"{title}\nrequest | " + " | ".join(ENGINES.values()))
        for i, d in TIMED:
            print(f"{label(i, d)} | " + " | ".join(spread([scale * sum(float(row[c]) for c in columns) / int(row["often in one process"]) for row in groups[Page(i, 10, MILLION).text(e + d)]]) for e in ENGINES))
    print(f"start of a process, ms: {spread([1000 * float(row['start s']) for rows in groups.values() for row in rows])}")


def memory(program: Path) -> None:
    """The most that a collection found in use, for one request. Every collection is a full one: after each 256 kB of
    allocation."""
    print("live MB, the most that a collection found\nrequest | " + " | ".join(ENGINES.values()))
    for i, d in TIMED:
        print(f"{label(i, d)} | " + " | ".join(f"{run(program, i, d, e, 1, '-G1', '-A256k')['max_live_bytes'] / 1e6:.2f}" for e in ENGINES))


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
