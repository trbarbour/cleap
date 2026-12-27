#!/usr/bin/env python3
"""Step CA29B: a handle for the improved client, beside that client asked again for each demand, compiled, compared, counted and measured (doc/reports/REPORT-CA29B.md).
Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29b/run.py check'                 outputs and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29b/run.py record'                the same, but write agda/ca29b/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29b/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the live memory
    python3 agda/ca29b/run.py table <raw.csv>                                            the summary, from the raw samples

What the two clients must answer comes from the accounts of steps CA27O and CA24P in Python, which have searches of their own. How often a
function was entered is GHC's own count (`-fhpc`), with a process for each line. The times are of a build without it. Works on a copy.
"""
import csv
import re
import shutil
import statistics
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
RECORDED: Final = HERE / "ca29b" / "recorded.txt"
MALFORMED: Final = ("whqo 1 1 1 1 1", "whqo 1 1 1 1 1 1 1", "xhqo 1 1 1 1 1 1", "wxqo 1 1 1 1 1 1", "whqx 1 1 1 1 1 1", "whqo", "wh")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29b: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
both: Final = landed("ca27o")                            # the queries, and what each client tells
wide: Final = both.wide                                  # GHC's counters and the clock
unpackaged: Final = landed("ca24p")                      # `area`, which has no package
ENOUGH: Final[int] = both.ENOUGH
Query = both.Query
WAYS: Final = {"h": "one handle", "i": "asked again", "d": "a new handle each time", "s": "default client's handle", "p": "two values"}


@dataclass(frozen=True)
class Seen:
    found: tuple[tuple[int, int], ...]
    status: str
    told: dict[str, str]                                 # by the improved client, and by the default one
    skips: int

    def printed(self, way: str, demands: str) -> str:
        listed = "".join(f" ({x},{y})" for x, y in self.found)
        replies = {"q": f" {self.told['default' if way == 's' else 'improved']}{listed}", "o": f" {self.status}{listed}"}
        return "".join(replies[d] + " |" for d in demands) + "."


def seen(q: Query) -> Seen:
    if q.name == "n":
        x = unpackaged.seen(unpackaged.queries.Query("f", q.t, 0, q.b, q.c, q.budget, q.fuel))["f"]
        return Seen(tuple(x.found), x.status, {"improved": x.status, "default": x.status}, 0)
    y = both.seen(q)
    return Seen(y.found, y.status, {"improved": y.verdicts["s"].split(":")[0], "default": y.verdicts["i"]}, y.skips)


def line_of(q: Query, way: str, demands: str) -> str:
    return f"{q.name}{way}{demands} {q.t} {q.u} {q.b} {q.c} {q.budget} {q.fuel}"


# ---------------------------------------------------------------------------------------------------------------------
# Outputs

def grid() -> Iterator[Query]:
    yield from both.grid()
    yield from (Query("n", t, 0, b, c, budget, fuel) for budget in (0, ENOUGH) for b in range(3) for c in range(3) for t in range(5) for fuel in range(b + c + 2))


ORDERS: Final = {"h": ("", "q", "qo", "oq", "ooq", "oqoq"), "s": ("qo", "oq"), "i": ("qo",), "d": ("oq",), "p": ("oq",)}
PARTS: Final = 32


def compared(program: wide.counting.Program) -> Iterator[str]:
    queries = list(grid())
    accounts = [seen(q) for q in queries]
    pairs = [(line_of(q, way, order), x.printed(way, order)) for q, x in zip(queries, accounts, strict=True) for way, orders in ORDERS.items() for order in orders]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        lines = list(pool.map(lambda n: program.ask([line for line, _ in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    for (line, want), got in ((pair, line) for part, some in zip(parts, lines, strict=True) for pair, line in zip(part, some, strict=True)):
        if got != want:
            fail(f"{line}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "malformed.tix") if line != "not a request"]:
        fail(f"a malformed line is answered: {answered}")
    replies = len(queries) * sum(len(order) for orders in ORDERS.values() for order in orders)
    unknown = {who: sum(x.told[who] == "unknown" for x in accounts) for who in ("improved", "default")}
    yield f"compared: {len(queries)} queries, {len(pairs)} lines, {replies} replies; {len(MALFORMED)} malformed lines refused"
    yield f"of the queries, {sum(x.skips > 0 for x in accounts)} have skipped subtrees, and {sum(q.name == 'n' for q in queries)} have no package"
    yield f"the status isn't told by the default client in {unknown['default']} and by the improved one in {unknown['improved']}"


# ---------------------------------------------------------------------------------------------------------------------
# Counts

CASES: Final = {
    "only improved knows": Query("w", 40, 20, 40, 20, ENOUGH, 60), "neither knows": Query("w", 40, 20, 40, 20, ENOUGH, 59), "neither, large frontier": Query("w", 100, 20, 100, 50, ENOUGH, 149),
    "neither, refuted at once": Query("w", 81, 20, 40, 20, ENOUGH, 59), "cut is told": Query("c", 40, 20, 40, 20, ENOUGH, 60), "small": Query("w", 4, 3, 4, 2, ENOUGH, 6),
    "no package": Query("n", 30, 0, 30, 15, ENOUGH, 45)}
COUNTED: Final = {"made": ("CA22O.Use", "made'45'with"), "walked": ("CA22O.Search", "walk"), "ordinary": ("Kics.Runtime", "search"), "tested": ("CA22L.Judge", "has'45'fuel")}
COUNTED_ORDERS: Final = ("", "q", "o", "qo", "oq", "ooq", "oqoq")
Work = dict[str, int]


def work(program: wide.counting.Program, line: str, want: str) -> Work:
    counts = program.path.parent / f"{line.replace(' ', '-')}.tix"
    if (got := program.ask([line], counts)[0]) != want:
        fail(f"{line}: the program prints {got!r}; expected {want!r}")
    text = counts.read_text()
    counts.unlink()
    return {what: wide.entered(program, text, *place) for what, place in COUNTED.items()}


def counted(program: wide.counting.Program) -> Iterator[str]:
    accounts = {case: seen(q) for case, q in CASES.items()}
    jobs = [(case, way, order) for case in CASES for way in WAYS for order in COUNTED_ORDERS]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(lambda j: work(program, line_of(CASES[j[0]], *j[1:]), accounts[j[0]].printed(*j[1:])), jobs), strict=True))
    yield "reports made / nodes of the pruned search / nodes of the ordinary search / tests of the evidence"
    yield "query | skipped | told | way | " + " | ".join(order or "nothing" for order in COUNTED_ORDERS)
    for case, account in accounts.items():
        for way in WAYS:
            asker = "s" if way == "s" else "i"
            first, last = (done[case, "h" if asker == "i" else "s", order] for order in "qo")
            told = account.told["default" if way == "s" else "improved"]
            settling = last["ordinary"] - first["ordinary"]
            if first["made"] != int(CASES[case].name != "n") or (told == "unknown") != (settling > 0):
                fail(f"{case}, {way}: {first}, {last}, {told}")
            for order in COUNTED_ORDERS:
                times, finals = (len(order), order.count("o")) if way in "id" else (int(order != ""), int("o" in order))
                want = {**{what: times * amount for what, amount in first.items()}, "ordinary": times * first["ordinary"] + settling * finals}
                if done[case, way, order] != want:
                    fail(f"{case}, {order}, {WAYS[way]}: {done[case, way, order]}; expected {want}")
            yield f"{case} | {account.skips} | {told} | {WAYS[way]} | " + " | ".join(" / ".join(str(done[case, way, order][what]) for what in COUNTED) for order in COUNTED_ORDERS)


# ---------------------------------------------------------------------------------------------------------------------
# Times and memory

TIMED_ORDERS: Final = ("q", "o", "qo", "oq", "oqoq")
TIMED: Final = [(case, way, order) for case in CASES for order in TIMED_ORDERS for way in WAYS]


def measure(program: Path, samples: int, raw: Path) -> None:
    accounts = {case: seen(q) for case, q in CASES.items()}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "demands", "elapsed s", "cpu s", "allocated MB", "live MB"])
        for turn in range(samples + 2):                  # first a warm-up, and last the live memory, which isn't timed
            for case, way, order in TIMED if turn % 2 else reversed(TIMED):
                last = turn == samples + 1
                sample = wide.timing.run(program, line_of(CASES[case], way, order), ("-G1", "-A256k", "-F0.01") if last else ())
                if sample is None or sample.output != accounts[case].printed(way, order) + "\n":
                    fail(f"{case}, {way}{order}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow(["live" if last else turn, case, way, order, *(("", "", "") if last else (f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}")),
                                    f"{sample.live:.3f}" if last else ""])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(TIMED)} lines, one warm-up and {samples} rounds, every output compared, none stopped")
    print("the start of the program is in each time; `small` shows it")
    table_of(raw)
    print("\n" + "\n".join(frontiers(program)))


FRONTIER: Final = "neither, large frontier"
RECORD: Final = 32                                       # bytes of a skipped subtree's record: a header and three fields


def frontiers(program: Path) -> Iterator[str]:
    """How many records of skipped subtrees are alive, by GHC's heap profile (`-hT`) with a sample every 10 ms"""
    account = seen(CASES[FRONTIER])
    yield f"records of skipped subtrees alive, of {account.skips} in a report: the most / after three quarters of the samples"
    yield "demands | " + " | ".join(WAYS.values())
    for order in ("qo", "oq", "oqoq"):
        cells = []
        for way in WAYS:
            with tempfile.TemporaryDirectory() as name:
                done = subprocess.run([str(program), "+RTS", "-hT", "-i0.01", "-RTS"], input=line_of(CASES[FRONTIER], way, order), cwd=name, capture_output=True, text=True, timeout=60)
                if done.stdout != account.printed(way, order) + "\n":
                    fail(f"{way}{order}, with a heap profile: {done.stdout[:200]!r}")
                samples = [re.search(r"Prune\.C_skip_\d+\t(\d+)", sample) for sample in (Path(name) / "Main.hp").read_text().split("BEGIN_SAMPLE")[1:]]
            alive = [int(found[1]) // RECORD if found else 0 for found in samples]
            cells.append(f"{max(alive)} / {alive[3 * len(alive) // 4]}")
        yield f"{order} | " + " | ".join(cells)


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, ...], list[dict[str, str]]] = {}
    live: dict[tuple[str, ...], float] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            place = (row["case"], row["way"], row["demands"])
            if row["round"] == "live":
                live[place] = float(row["live MB"])
            else:
                timed.setdefault(place, []).append(row)
    print("ms: median (range); allocated MB; live MB\nquery | demands | " + " | ".join(WAYS.values()))
    for case in CASES:
        for order in TIMED_ORDERS:
            cells = []
            for way in WAYS:
                rows = timed[case, way, order]
                times = [1000 * float(row["elapsed s"]) for row in rows]
                cells.append(f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}; {live[case, way, order]:.2f}")
            print(f"{case} | {order} | " + " | ".join(cells))


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca29b"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca29b", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def main() -> None:
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measure(build(Path(name), "-rtsopts"), int(number), Path(file).resolve())
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca29b" / ".hpc")
                report = "\n".join([*counted(program), "", *compared(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
