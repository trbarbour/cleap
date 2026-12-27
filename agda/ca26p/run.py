#!/usr/bin/env python3
"""Step CA26P: a handle for the installed client, beside that client asked again for each demand, compiled, compared, counted and measured (doc/reports/REPORT-CA26P.md).
Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26p/run.py check'                 outputs and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26p/run.py record'                the same, but write agda/ca26p/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26p/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then live megabytes
    python3 agda/ca26p/run.py table <raw.csv>                                            the summary, from the raw samples

What a query must answer comes from step CA24P's account in Python, which computes it with a search of its own. How often a function
was entered is GHC's own count (`-fhpc`), with a process for each line. The times are of a build without it. Works on a copy.
"""
import csv
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca26p" / "recorded.txt"
MALFORMED: Final = ("whqo 1 1 1 1 1", "whqo 1 1 1 1 1 1 1", "xhqo 1 1 1 1 1 1", "wxqo 1 1 1 1 1 1", "whqx 1 1 1 1 1 1", "whqo", "wh")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26p: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
copy: Final = landed("ca24p")                            # what the installed client tells
single: Final = copy.queries                             # step CA23Q's queries
counting: Final = copy.counting                          # GHC's counters
timing: Final = copy.timing                              # how a program is run and measured
Query = single.Query
ENOUGH: Final[int] = counting.ENOUGH
WAYS: Final = {"h": "one handle", "i": "installed, asked again", "p": "two values"}


def seen(q: Query) -> copy.Seen:
    account: copy.Seen = copy.seen(q)["f"]
    return account


def line_of(q: Query, way: str, demands: str) -> str:
    return f"{q.name}{way}{demands} {q.t} {q.u} {q.b} {q.c} {q.budget} {q.fuel}"


def printed(account: copy.Seen, demands: str) -> str:
    listed = "".join(f" ({x},{y})" for x, y in account.found)
    replies = {"q": f" {account.verdict.split(':')[0]}{listed}", "o": f" {account.status}{listed}"}
    return "".join(replies[d] + " |" for d in demands)


# ---------------------------------------------------------------------------------------------------------------------
# Outputs, for the grid of step CA23Q

ORDERS: Final = ("q", "qo", "oq", "ooq", "oqoq", "qooqq")
PARTS: Final = 32


def compared(program: counting.Program) -> Iterator[str]:
    queries = list(single.grid())
    accounts = [seen(q) for q in queries]
    pairs = [(line_of(q, way, order), printed(x, order)) for q, x in zip(queries, accounts, strict=True) for way in WAYS for order in ORDERS]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        lines = list(pool.map(lambda n: program.ask([line for line, _ in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    for (line, want), got in ((pair, line) for part, some in zip(parts, lines, strict=True) for pair, line in zip(part, some, strict=True)):
        if got != want:
            fail(f"{line}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "malformed.tix") if line != "not a request"]:
        fail(f"a malformed line is answered: {answered}")
    yield f"compared: {len(queries)} queries, {len(pairs)} lines, {sum(len(order) for order in ORDERS) * len(pairs) // len(ORDERS)} replies; {len(MALFORMED)} malformed lines refused"
    yield f"of the queries, {sum(x.skips > 0 for x in accounts)} have skipped subtrees, {sum(x.unknown for x in accounts)} have a status that isn't told, and {sum(q.name == 'f' for q in queries)} have no package"


# ---------------------------------------------------------------------------------------------------------------------
# Counts

CASES: Final = {
    "partly refuted": Query("w", 40, 20, 40, 20, ENOUGH, 60), "large frontier": Query("w", 100, 20, 100, 50, ENOUGH, 150), "refuted at once": Query("w", 81, 20, 40, 20, ENOUGH, 60),
    "nothing skipped": Query("w", 0, 200, 0, 0, ENOUGH, 60), "no budget": Query("w", 40, 20, 40, 20, 0, 60), "carried, cut": Query("c", 40, 20, 40, 20, ENOUGH, 60),
    "small": Query("w", 4, 2, 4, 2, ENOUGH, 6), "no package": Query("f", 30, 0, 30, 15, ENOUGH, 45)}
COUNTED: Final = {"made": ("CA22O.Use", "made'45'with"), "walked": ("CA22O.Search", "walk"), "ordinary": ("Kics.Runtime", "search"), "tested": ("CA22L.Judge", "has'45'fuel"),
                  "gathered": ("CA22O.Use", "draw'45'keys")}
COUNTED_ORDERS: Final = ("q", "o", "qo", "oq", "ooq", "oqoq")
Work = dict[str, int]


def work(program: counting.Program, line: str, want: str) -> Work:
    counts = program.path.parent / f"{line.replace(' ', '-')}.tix"
    if (got := program.ask([line], counts)[0]) != want:
        fail(f"{line}: the program prints {got!r}; expected {want!r}")
    text = counts.read_text()
    return {what: single.entered(program, text, *place) for what, place in COUNTED.items()}


def counted(program: counting.Program) -> Iterator[str]:
    accounts = {case: seen(q) for case, q in CASES.items()}
    jobs = [(case, way, order) for case in CASES for way in WAYS for order in COUNTED_ORDERS]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(lambda j: work(program, line_of(CASES[j[0]], *j[1:]), printed(accounts[j[0]], j[2])), jobs), strict=True))
    yield "reports made / nodes of the pruned search / nodes of the ordinary search / tests of the evidence / times the keys were gathered"
    yield "query | skipped | told | way | " + " | ".join(COUNTED_ORDERS)
    for case, account in accounts.items():
        first, last = done[case, "i", "q"], done[case, "i", "o"]
        if first["made"] != int(CASES[case].name != "f"):
            fail(f"{case}: the installed client makes {first['made']} reports for one demand")
        settling = last["ordinary"] - first["ordinary"]
        if account.unknown != (settling > 0):
            fail(f"{case}: {settling} nodes to settle a status that is {account.verdict}")
        for order in COUNTED_ORDERS:
            n, finals = len(order), order.count("o")
            want = {**first, "ordinary": first["ordinary"] + settling * (finals > 0)}
            for way in "hp":
                if done[case, way, order] != want:
                    fail(f"{case}, {order}, {WAYS[way]}: {done[case, way, order]}; expected {want}")
            want = {**{what: n * amount for what, amount in first.items()}, "ordinary": n * first["ordinary"] + settling * finals}
            if done[case, "i", order] != want:
                fail(f"{case}, {order}: asked again it does {done[case, 'i', order]}; expected {want}")
        for way in WAYS:
            yield f"{case} | {account.skips} | {account.verdict.split(':')[0]} | {WAYS[way]} | " + " | ".join(" / ".join(str(done[case, way, order][what]) for what in COUNTED) for order in COUNTED_ORDERS)


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED_ORDERS: Final = ("q", "o", "qo", "oq", "ooq", "oqoq")
TIMED: Final = [(case, way, order) for case in CASES for order in TIMED_ORDERS for way in WAYS]


def measure(program: Path, samples: int, raw: Path) -> None:
    accounts = {case: seen(q) for case, q in CASES.items()}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "demands", "elapsed s", "cpu s", "allocated MB", "live MB"])
        for turn in range(samples + 2):                  # first a warm-up, and last the live memory, which isn't timed
            for case, way, order in TIMED if turn % 2 else reversed(TIMED):
                last = turn == samples + 1
                sample = timing.run(program, line_of(CASES[case], way, order), ("-G1", "-A256k", "-F0.01") if last else ())
                if sample is None or sample.output != printed(accounts[case], order) + "\n":
                    fail(f"{case}, {way}{order}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow(["live" if last else turn, case, way, order, *(("", "", "") if last else (f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}")),
                                    f"{sample.live:.3f}" if last else ""])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(TIMED)} lines, one warm-up and {samples} rounds, every output compared, none stopped")
    print("the start of the program is in each time; `small` shows it")
    table_of(raw)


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
    for part in ("src", "clients", "ca26p"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca26p", capture_output=True, text=True)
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
                program = counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca26p" / ".hpc")
                report = "\n".join([*compared(program), *counted(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
