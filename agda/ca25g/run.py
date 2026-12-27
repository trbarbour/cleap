#!/usr/bin/env python3
"""Step CA25G: how often CA24I's session prices a block, compiled, compared and counted (doc/reports/REPORT-CA25G.md).
Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca25g/run.py check'      outputs and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25g/run.py record'     the same, but write agda/ca25g/recorded.txt

What a schedule prints and prices is step CA24I's account in Python (`served`), which knows only the rows and the prices. The marked
session prints the blocks that it prices, by the proved account. How often the compiled session enters its test of a block, and the
sum that is the price, is GHC's own count (`-fhpc`), with a process for each request. Nothing is timed.
"""
import shutil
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
RECORDED: Final = HERE / "ca25g" / "recorded.txt"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca25g: {message}")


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
WAYS: Final = {"n": "replies first", "j": "last session first", "a": "replies alone", "b": "last session alone", "f": "two lines", "k": "with marks"}
MALFORMED: Final = ("wn 1 1", "wn", "w", "xn 1 1 1 1", "wx 1 1 1 1", "wn 1 1 1 1 ", "wn 1 1 1 -1")


def priced(q: Query, schedule: Schedule) -> int:
    return paging.served(q, schedule).priced


def last(q: Query, schedule: Schedule) -> str:
    """The status so far, the paid blocks that wait, and the blocks without a price."""
    blocks, done = q.blocks(), paging.served(q, schedule)
    known = blocks[:done.priced]
    paid = sum(b.price <= q.fuel for b in known)
    return f"{'exhausted' if paid == len(known) else 'cut'} {paid - done.dived} {len(blocks) - len(known)}"


def printed(q: Query, way: str, schedule: Schedule) -> str:
    replies, end = paging.served(q, schedule).printed, last(q, schedule)
    match way:
        case "n":
            return f"{replies}\n{end}\n"
        case "j":
            return f"{end}\n{replies}\n"
        case "a":
            return f"{replies}\n"
        case "b":
            return f"{end}\n"
        case "f":                                        # what the first request printed isn't shown
            rest = replies.split("| ", 1)[1] if schedule else replies
            return f"{rest}\n{end}\n" * 2
    before = [priced(q, schedule[:k]) for k in range(len(schedule) + 1)]
    return "".join("".join(f"{i} " for i in range(a, b)) + "| " for a, b in zip(before, before[1:])) + f"\n{end}\n"


def entries(q: Query, way: str, schedule: Schedule) -> int:
    whole = priced(q, schedule)
    return 2 * whole - priced(q, schedule[:1]) if way == "f" else whole


def ask(program: Path, requests: list[str], counts: Path) -> list[str]:
    counts.unlink(missing_ok=True)
    done = subprocess.run([str(program)], input="\n".join(requests), capture_output=True, text=True, timeout=600, env={"LANG": "C.UTF-8", "HPCTIXFILE": str(counts)}, cwd=program.parent)
    if done.returncode != 0:
        fail(f"the program stopped: {done.stderr}")
    parts = done.stdout.split("=\n")
    if len(parts) != len(requests) + 1 or parts[-1]:
        fail(f"{len(requests)} requests, {len(parts) - 1} answers")
    return parts[:-1]


PARTS: Final = 16


def compared(program: Path) -> Iterator[str]:
    queries, plans = list(paging.grid()), paging.schedules()
    pairs = [(q.text(way, s), printed(q, way, s)) for q in queries for s in plans for way in WAYS]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        answers = list(pool.map(lambda k: ask(program, [request for request, _ in parts[k]], program.parent / f"grid-{k}.tix"), range(PARTS)))
    for (request, want), got in ((pair, line) for part, lines in zip(parts, answers, strict=True) for pair, line in zip(part, lines, strict=True)):
        if got != want:
            fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in ask(program, list(MALFORMED), program.parent / "grid.tix") if line != "not a request\n"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(queries)} queries with {len(plans)} schedules in {len(WAYS)} ways, {len(pairs)} requests; {len(MALFORMED)} malformed requests refused"


CASES: Final = {**paging.CASES, "3 productive, fuel for none": Query("g", 2, 3, 0), "no draw at all": Query("w", 0, 0, 0)}
SCHEDULES: Final = {**paging.SCHEDULES, "an empty page": (0,), "the first answer, then all": (1, ALL), "the status three times, a page, the status": (STATUS, STATUS, STATUS, 1, STATUS)}
COUNTED: Final = {"tested": ("CA24I.Session", "judged"), "priced": ("CA18D.Word", "need")}


def work(program: paging.counting.Program, q: Query, way: str, schedule: Schedule) -> dict[str, int]:
    request = q.text(way, schedule)
    counts = program.path.parent / f"{request.replace(' ', '-')}.tix"
    if (got := ask(program.path, [request], counts)) != [printed(q, way, schedule)]:
        fail(f"{request}: the program prints {got!r}; expected {printed(q, way, schedule)!r}")
    text = counts.read_text()
    return {what: paging.reading.entered(program, text, *place) for what, place in COUNTED.items()}


def counted(program: paging.counting.Program) -> Iterator[str]:
    jobs = [(case, asked, way) for case in CASES for asked in SCHEDULES for way in WAYS]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = dict(zip(jobs, pool.map(lambda j: work(program, CASES[j[0]], j[2], SCHEDULES[j[1]]), jobs), strict=True))
    yield "blocks tested, and sums made for a price where that differs; the proved account comes before the bar"
    yield "query | schedule | blocks | noted | " + " | ".join(WAYS.values())
    for case, q in CASES.items():
        for asked, schedule in SCHEDULES.items():
            cells = []
            for way in WAYS:
                got = done[case, asked, way]
                if got["tested"] != entries(q, way, schedule):
                    fail(f"{case}, {asked}, {way}: {got}; expected {entries(q, way, schedule)}")
                cells.append(str(got["tested"]) + (f", {got['priced']}" if got["priced"] != got["tested"] else ""))
            yield f"{case} | {asked} | {len(q.blocks())} | {priced(q, schedule)} | " + " | ".join(cells)


def build(root: Path) -> paging.counting.Program:
    for part in ("src", "clients", "ca25g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-fhpc", "Main.agda"], cwd=root / "ca25g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return paging.counting.Program(root / "out" / "Main", root / "ca25g" / ".hpc")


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
