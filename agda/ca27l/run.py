#!/usr/bin/env python3
"""Step CA27L: new payments of x + y = t put in their places when fuel is added, compiled, compared, counted and measured
(doc/reports/REPORT-CA27L.md). Run by hand; the study's check covers agda/clients/CA27L and agda/test/refused/CA27L only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27l/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27l/run.py record'                the same, but write agda/ca27l/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27l/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27l/run.py memory'                live data, not timed
    python3 agda/ca27l/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected results come from all pairs within the bounds and the price of each. The model knows no slices and no places.
Calls are counted by GHC (`-fhpc`) in a program of its own, built with -O0. Times come from GHC's runtime, which tells the
program's own time and that of collections apart from the start of the process.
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
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca27l" / "recorded.txt"
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"
Pair = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27l: {message}")


sys.dont_write_bytecode = True


@dataclass(frozen=True)
class Query:
    t: int
    b: int
    c: int
    limits: tuple[int, ...]


@cache
def answers(t: int, b: int, c: int, fuel: int) -> tuple[Pair, ...]:
    """x from its bound down. One unit is paid for each number looked at above the one that is taken, and one more if that
    isn't 0."""
    return tuple((x, t - x) for x in range(b, -1, -1) if 0 <= t - x <= c and b - x + (x > 0) + c - (t - x) + (t - x > 0) <= fuel)


def slices(q: Query) -> list[tuple[Pair, ...]]:
    return [answers(q.t, q.b, q.c, limit) for limit in q.limits]


def status(q: Query, limit: int) -> str:
    return "exhausted" if q.b + q.c <= limit else "cut"


def text(q: Query, task: str) -> str:
    return f"{task} {q.t} {q.b} {q.c}" + "".join(f" {limit}" for limit in q.limits)


def value(q: Query, engine: str) -> str:
    rows = slices(q)
    sent = len(rows[-1]) if engine == "e" else sum(map(len, rows))
    return f"{sent} {len(rows[-1])} {sum(x for x, _ in rows[-1])} {status(q, q.limits[-1])}"


def pairs(said: list[str]) -> tuple[Pair, ...]:
    return tuple((int(x), int(y)) for x, _, y in (word.partition(",") for word in said))


def listing_fits(q: Query, said: str) -> bool:
    """Each update brings the rows that are new, as one block, in the place where the search has them."""
    *updates, last = said.split(";")
    if len(updates) != len(q.limits) or pairs(last.split()) != slices(q)[-1]:
        return False
    old: tuple[Pair, ...] = ()
    for update, limit, new in zip(updates, q.limits, slices(q), strict=True):
        name, place, *rows, state = update.split()
        block, at = pairs(rows), int(place)
        if state != status(q, limit) or set(block) & set(old) or old[:at] + block + old[at:] != new or name not in ("none", "ends", "whole"):
            return False
        old = new
    return True


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca27l"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca27l", capture_output=True, text=True)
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
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca27l" / ".hpc" / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


SMALL: Final = [Query(t, b, c, limits) for b in range(8) for c in range(8) for t in range(b + c + 3)
                for limits in (tuple(range(b + c + 2)), tuple(range(0, b + c + 4, 2)), tuple(range(1, b + c + 4, 3)), (max(0, b + c + 1 - t),) * 2 + (b + c + 1,))]
LARGE: Final = [Query(t, b, c, (max(0, b + c + 1 - t), b + c + 2 - min(t, b + c), b + c)) for t, b, c in ((40, 40, 40), (60, 40, 40), (40, 60, 30), (40, 30, 60), (1, 90, 90), (90, 45, 45))]
MALFORMED: Final = ("el 1 1", "zl 1 1 1 1", "ez 1 1 1 1", "el 1 1 1 1x", "sl 1 1 1 1", "e", "")

Rows = tuple[Pair, ...]
FAULTS: Final[dict[str, Callable[[Rows, Rows], Rows]]] = {
    "new rows behind the old ones": lambda old, new: old + tuple(v for v in new if v not in old),
    "new rows before the old ones": lambda old, new: tuple(v for v in new if v not in old) + old,
    "new rows after the first old one": lambda old, new: old[:1] + tuple(v for v in new if v not in old) + old[1:]}


def compared(programs: Programs) -> list[str]:
    work = [(q, task) for q in SMALL for task in ("el", "ev", "wv", "sv", "wr")] + [(q, task) for q in LARGE for task in ("el", "ev", "wv", "wr")]
    work += [(q, way) for q in TIMED.values() for way in ("ev", "wv")]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [text(*w) for w in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (q, task), said in zip(part, got, strict=True):
                if not (listing_fits(q, said) if task == "el" else "unknown" not in said and len(said.split()) == len(q.limits) if task == "wr" else said == value(q, task[0])):
                    fail(f"'{text(q, task)[:200]}' prints {said[:200]!r}")
    if programs.printed("usual", list(MALFORMED), programs.root / "m.tix") != ["not a request"] * len(MALFORMED):
        fail("a malformed line is taken")
    lines = {(q.t, q.b, q.c) for q in SMALL}
    kinds = [len({answers(*line, limit) for limit in range(line[1] + line[2] + 2)}) for line in lines]
    if any((n == 1) != (t > b + c or t == b == c == 0) for (t, b, c), n in zip(lines, kinds, strict=True)):
        fail("a line has one slice for another reason")
    out = [f"compared: {len(work)} requests, for {len(lines)} small lines with four sequences of limits each, {len(LARGE)} larger ones, and those that are timed",
           f"  of the small lines {kinds.count(1)} have one slice (no solution, or no draw at all), {kinds.count(2)} have two and {kinds.count(3)} have three; none has more than {max(kinds)}"]
    if any(len({len(answers(*line, limit)) for limit in range(line[1] + line[2] + 2)}) != n for line, n in zip(lines, kinds, strict=True)):
        fail("two slices have one length")
    for name, rule in FAULTS.items():
        wrong = sum(any(rule(answers(*line, f), answers(*line, f + 1)) != answers(*line, f + 1) for f in range(line[1] + line[2] + 1)) for line in lines)
        if not wrong:
            fail(f"the lines don't notice: {name}")
        out.append(f"  a faulty client, {name}: wrong for {wrong} lines")
    return out


ENTERED: Final = {"inserted": ("CA27L.Insert", "d_steps"), "line": ("CA24H.Even", "d_down"), "nodes": ("Kics.Runtime", "du_search")}


def counted(programs: Programs) -> list[str]:
    """How many rows are made. Each request is a process of its own."""
    out = ["entered: rows of the interior, with one at its end / rows of the whole line", "client | " + " | ".join(TIMED)]
    for way, task in WAYS.items():
        cells = []
        for name, q in TIMED.items():
            tix = programs.root / f"{name.replace(' ', '-')}-{task}.tix"
            if programs.printed("counting", [text(q, task)], tix) != [value(q, task[0])]:
                fail(f"{name}, {way}: another result")
            got = {e: programs.entered(tix.read_text(), *where) for e, where in ENTERED.items()}
            if got["nodes"] or (task == "ev" and got["inserted"] + got["line"] > len(slices(q)[-1]) + 1):
                fail(f"{name}, {way}: too much work: {got}")
            cells.append(f"{got['inserted']:,} / {got['line']:,}")
        out.append(f"{way} | " + " | ".join(cells))
    return out


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

WAYS: Final = {"**insertions**": "ev", "the whole list each time": "wv"}


def growing(half: int, late: int) -> Query:
    """The two ends, then all rows, and then limits that change nothing or the status."""
    return Query(half, half, half, (half + 1, *(half + 2 + i for i in range(1 + late))))


TIMED: Final = {"1,001 rows, 2 limits": growing(1_000, 0), "1,001 rows, 20 limits": growing(1_000, 18), "200,001 rows, 2 limits": growing(200_000, 0), "200,001 rows, 20 limits": growing(200_000, 18)}


def often(name: str) -> int:
    """Requests that are quick are repeated within one process."""
    return 100 if name.startswith("1,") else 1


def run(program: Path, name: str, way: str, times: int, *options: str) -> dict[str, float]:
    """What GHC's runtime says of one process, after its output was compared."""
    q, task = TIMED[name], WAYS[way]
    request, want = text(q, task), value(q, task[0])
    with tempfile.TemporaryDirectory() as folder:
        numbers = Path(folder) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{MEMORY_LIMIT}", f"-t{numbers}", "--machine-readable", *options, "-RTS"], input=(request + "\n") * times,
                              capture_output=True, text=True, timeout=TIME_LIMIT, env={**os.environ, "LANG": "C.UTF-8"})
        if done.returncode != 0 or done.stdout != (want + "\n") * times:
            fail(f"'{request[:200]}' prints {done.stdout[:200]!r}")
        return {key: float(value) for key, value in re.findall(r'\("([^"]+)", "([\d.e+-]+)"\)', numbers.read_text())}


def measure(program: Path, rounds: int, raw: Path) -> None:
    model = next((said.split(":")[1].strip() for said in Path("/proc/cpuinfo").read_text().splitlines() if said.startswith("model name")), "?")
    print(f"machine: {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; limits {TIME_LIMIT:.0f} s, heap {MEMORY_LIMIT}; "
          f"one warm-up, then {rounds} rounds; GHC's flags: Agda's own and -rtsopts", flush=True)
    work = [(name, way) for name in TIMED for way in WAYS]
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "query", "client", "often in one process", "own s", "collections s", "start s", "allocated MB"])
        for turn in range(rounds + 1):                   # the first round is a warm-up
            for name, way in work if turn % 2 else reversed(work):
                got = run(program, name, way, often(name))
                if turn:
                    table.writerow([turn, name, way, often(name), got["mut_wall_seconds"], got["GC_wall_seconds"], got["init_wall_seconds"], f"{got['bytes allocated'] / 1e6:.3f}"])
    print(f"measured: {len(work)} requests, {rounds} times each, every output compared; none stopped or skipped")
    table_of(raw)


def spread(values: list[float]) -> str:
    middle = statistics.median(values)
    digits = 0 if middle >= 100 else 1 if middle >= 10 else 2 if middle >= 0.1 else 4
    return f"{middle:,.{digits}f} ({min(values):,.{digits}f}-{max(values):,.{digits}f})"


def table_of(raw: Path) -> None:
    """From the raw samples alone. All figures are for one request."""
    groups: dict[tuple[str, str], list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            groups.setdefault((row["query"], row["client"]), []).append(row)
    for title, columns, scale in (("ms, collections included, median (range)", ("own s", "collections s"), 1000), ("allocated MB", ("allocated MB",), 1)):
        print(f"{title}\nclient | " + " | ".join(TIMED))
        for way in WAYS:
            print(f"{way} | " + " | ".join(spread([scale * sum(float(row[c]) for c in columns) / int(row["often in one process"]) for row in groups[name, way]]) for name in TIMED))
    print(f"start of a process, ms: {spread([1000 * float(row['start s']) for rows in groups.values() for row in rows])}")


def memory(program: Path) -> None:
    """The most that a collection found in use, for one request. Every collection is a full one: after each 256 kB of
    allocation."""
    print("live MB, the most that a collection found\nclient | " + " | ".join(TIMED))
    for way in WAYS:
        print(f"{way} | " + " | ".join(f"{run(program, name, way, 1, '-G1', '-A256k')['max_live_bytes'] / 1e6:.2f}" for name in TIMED))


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
