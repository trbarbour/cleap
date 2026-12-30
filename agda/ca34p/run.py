#!/usr/bin/env python3
"""Step CA34P: clients that keep the number a caller gives for the target, instead of reading it back from the source language, compiled
(doc/reports/REPORT-CA34P.md). Run by hand; the study's check covers agda/clients/CA34P and agda/test/refused/CA34P.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca34p/run.py check'                 the counts and the replies, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34p/run.py record'                the same, but write agda/ca34p/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34p/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34p/run.py live'                  the most live data of one run each
    python3 agda/ca34p/run.py table <raw.csv>                                            the summary, from the raw samples

The questions, the cases and what each should print are those of the account in agda/ca32q/run.py and what it loads. The ways, letters behind a
question's, are explained in agda/clients/CA34P/Program.agda. Every run has a limit for time and heap.
"""
import csv
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections.abc import Iterator, Sequence
from concurrent.futures import ThreadPoolExecutor
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from random import Random
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca34p" / "recorded.txt"
LIMIT, HEAP = 300, "-M4g"                                # seconds and bytes of one run
BIG: Final = 10**9


def fail(message: str) -> NoReturn:
    sys.exit(f"ca34p: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


def run(program: Path, lines: Sequence[str], *flags: str, counts: Path | None = None) -> list[str]:
    """What is printed for each line, by one new process"""
    try:
        done = subprocess.run([program, "+RTS", HEAP, *flags, "-RTS"], input="".join(f"{line}\n" for line in lines), capture_output=True, text=True, timeout=LIMIT, env={**os.environ, "HPCTIXFILE": str(counts or program.parent / "all.tix")})
    except subprocess.TimeoutExpired:
        fail(f"{lines[0]!r} isn't done after {LIMIT} s")
    if done.returncode:
        fail(f"{lines[0]!r}: {done.stderr[-300:]}")
    return done.stdout.split("\n")[:-1]


# ---------------------------------------------------------------------------------------------------------------------
# One query, CA30B's `both-after`: two draws up to 4, of which the guard reads one. They can't pay more than 4.

def due(way: str, t: int) -> str:
    return f"p{way}/ {t} 4 4 8 5 9 200000"


KEEPS: Final = "HPLGRQS"                                 # what keeps the number or doesn't read it
WALKS: Final = "EOqwcKN"
WHAT: Final = {"H": "the number's first constructor", "E": "the number to its end", "O": "CA19F's route", "P": "this step's route", "L": "then the sum's keys", "G": "then the hunt through the guard", "R": "then the solver's report", "K": "then the keys of all draws",
               "q": "CA32Q's client", "Q": "CA32Q's client with the number kept", "w": "settled at once", "S": "settled at once with the number kept", "c": "the installed client", "N": "the installed client with the number kept", "o": "the ordinary search"}
assert len(set(WHAT.values())) == len(WHAT)


def wanted(before: ModuleType, way: str, t: int) -> str:
    """What `due` prints for more than the draws can pay. All but the number itself is the same for each such amount."""
    if way in "qQwScNo":
        return before.printed(before.Ask("p", 9, 4, 4, 8, 5), before.Caps(9, 200_000), "q")
    return {"H": "more", "E": str(t), "O": "h", "P": "h", "R": "0"}.get(way, "")


def asked_once(program: Path, before: ModuleType, way: str, t: int, *flags: str, counts: Path | None = None) -> str:
    got = run(program, [due(way, t)], *flags, counts=counts)[0]
    if (want := wanted(before, way, t)) and got != want:
        fail(f"{due(way, t)} prints {got!r}; expected {want!r}")
    return got


# ---------------------------------------------------------------------------------------------------------------------
# The counts

def readable(name: str) -> str:
    return re.sub(r"\\?'(\d+)\\?'", lambda c: chr(int(c[1])), re.sub(r"^du?_", "", name))


def entered(root: Path, before: ModuleType, way: str, t: int) -> dict[str, int]:
    """How often each function was entered"""
    with tempfile.TemporaryDirectory() as name:
        asked_once(root / "out" / "Main", before, way, t, counts=Path(name) / "one.tix")
        ticked = (Path(name) / "one.tix").read_text()
    found: dict[str, int] = {}
    for module, ticks in re.findall(r'TixModule "MAlonzo\.Code\.([^"]+)" \d+ \d+ \[([\d,]*)\]', ticked):
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (root / "ca34p" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text())
        for box, n in zip(boxes, ticks.split(","), strict=True):
            if top := re.fullmatch(r'TopLevelBox \["(du?_\S+)_\d+"\]', box):
                found[f"{module}.{readable(top[1])}"] = found.get(f"{module}.{readable(top[1])}", 0) + int(n)
    return found


def grown(root: Path, before: ModuleType) -> Iterator[str]:
    yield "functions that are entered more often for a larger target, with both counts; all others are entered equally often"
    for way, what in WHAT.items():
        few, many = (1000, 3000) if way in WALKS else (BIG, 3 * BIG)
        first, then = entered(root, before, way, few), entered(root, before, way, many)
        rest = ", ".join(f"{f} {first.get(f, 0)} {then.get(f, 0)}" for f in sorted(first.keys() | then.keys()) if first.get(f, 0) != then.get(f, 0))
        if bool(rest) != (way in WALKS):
            fail(f"{what}: {rest or 'nothing is entered more often'}")
        yield f"  {way}, {what}, {few:,} and {many:,}: {rest or 'none'}; numᴸ is entered {first.get('Search.Programs.numᴸ', 0)} times for {few:,}"


# ---------------------------------------------------------------------------------------------------------------------
# The replies

def compared(program: Path, before: ModuleType) -> Iterator[str]:
    asks = []
    for a, limits, way in before.asked():
        line, want = limits.text(a, way), before.printed(a, limits, way)
        asks.append((line[0] + {"q": "Q", "m": "G"}[line[1]] + line[2:], want))
        if way == "q" and a.fresh and limits is before.CLIENTS[0]:
            asks.extend((line[0] + other + line[2:], want) for other in "SwNo")
    parts = 16

    def part(n: int) -> list[str]:
        mine = asks[n::parts]
        return [f"{line}: {got!r}, expected {want!r}" for (line, want), got in zip(mine, run(program, [line for line, _ in mine], counts=program.parent / f"part-{n}.tix"), strict=True) if got != want]
    with ThreadPoolExecutor(4) as pool:
        if bad := [line for some in pool.map(part, range(parts)) for line in some]:
            fail(f"{len(bad)} replies differ, the first for {bad[0]}")
    yield f"compared: {len(asks)} requests of CA32Q's check, " + ", ".join(f"{sum(line[1] == way for line, _ in asks)} {what}" for way, what in (("Q", "for this step's client"), ("G", "for its hunt alone"), ("S", "each for settling at once and for the installed client, both new, and two landed ways")))
    routes = [(f"{q}{way}/ {t} 2 2 8 5 0 0", "p" if q == "a" else "h") for q in "cdbxrkapon" for t in range(6) for way in "OP"]
    if (got := run(program, [line for line, _ in routes])) != [want for _, want in routes]:
        fail(f"a route differs: {got}")
    yield f"compared: {len(routes)} routes of ten questions, old and new; only the question without a package has none"
    # For an amount that the draws can't pay, the reply is that of 9.
    sizes = (5, 9, 1000, BIG - 1, BIG, BIG + 1, 10**30)
    for t in sizes:
        for way in KEEPS + "o":
            if way in "LG" and run(program, [due(way, t)]) != run(program, [due(way, 9)]):
                fail(f"{due(way, t)} differs from 9")
            asked_once(program, before, way, t)
    yield f"compared: targets of {', '.join(f'{t:,}' for t in sizes)}, each with the ways {KEEPS}o"
    wrong = ["p", "pQ", "pQ/ 1 1 1 1 1 1", "zQ/ 1 1 1 1 1 1 1", "pZ/ 1 1 1 1 1 1 1", "pQ/ 1 1 1 1 1 1 1 1"]
    if refused := [line for line in run(program, wrong) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    yield f"refused: {len(wrong)} malformed requests"


# ---------------------------------------------------------------------------------------------------------------------
# Times

type Job = tuple[str, str]


def jobs(before: ModuleType) -> dict[Job, tuple[str, str]]:
    """The line of a process, and what it should print, if that is known"""
    found: dict[Job, tuple[str, str]] = {("nothing", "-"): ("", "")}
    for t in (1000, 10**6, 10**7, BIG):
        for way, what in WHAT.items():
            if t < BIG or way not in WALKS:
                found[f"{t:,} due", what] = due(way, t), wanted(before, way, t)
    for case, a in before.CASES.items():                 # usual questions, where the draws can pay
        limits = before.Caps(before.MANY, 200_000)
        line, want = limits.text(a, "q"), before.printed(a, limits, "q")
        for way, what in (("q", "CA32Q's client"), ("Q", "CA32Q's client with the number kept")):
            found[case, what] = line[0] + way + line[2:], want
    return found


def once(program: Path, line: str, want: str, *flags: str) -> tuple[float, dict[str, str]]:
    with tempfile.TemporaryDirectory() as name:
        start = time.monotonic()
        got = run(program, [line], *flags, f"-t{Path(name) / 'rts'}", "--machine-readable")
        elapsed = time.monotonic() - start
        told = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', (Path(name) / "rts").read_text()))
    if want and got != [want]:
        fail(f"{line}: {str(got)[:300]}")
    return elapsed, told


def measure(program: Path, samples: int, raw: Path) -> None:
    timed = jobs(landed("ca32q"))
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for job, (line, want) in Random(turn).sample(list(timed.items()), len(timed)):
                elapsed, told = once(program, line, want)
                if turn:
                    table.writerow([turn, *job, f"{elapsed:.5f}", f"{int(told['bytes allocated']) / 1e6:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(timed)} jobs, one warm-up and {samples} rounds in mixed order, every known output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[Job, list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            timed.setdefault((row["case"], row["way"]), []).append(row)
    print("ms for a process, the start included: median (range); allocated MB")
    for (case, who), rows in sorted(timed.items()):
        ms = [1000 * float(row["elapsed s"]) for row in rows]
        print(f"{case} | {who} | {statistics.median(ms):.1f} ({min(ms):.1f} to {max(ms):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}")


def live(program: Path) -> None:
    """A small nursery and one generation, so that every collection is a major one and sees all live data"""
    before = landed("ca32q")
    print("most live kB that a collection saw, one process each, -A64k -G1")
    for t in (1000, 10**5):
        for way, what in WHAT.items():
            _, told = once(program, due(way, t), wanted(before, way, t), "-A64k", "-G1")
            print(f"{t:,} due | {what} | {int(told['max_bytes_used']) / 1e3:.0f}")


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca34p"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca34p", capture_output=True, text=True)
    if done.returncode != 0:
        print(done.stdout[-1500:] + done.stderr[-500:], file=sys.stderr)
        fail("the driver is not compiled")
    return root / "out" / "Main"


def report(root: Path) -> str:
    before = landed("ca32q")
    return "\n".join([*grown(root, before), "", *compared(root / "out" / "Main", before)]) + "\n"


def main() -> None:
    sys.dont_write_bytecode = True
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measure(build(Path(name)), int(number), Path(file).resolve())
        case ["live"]:
            with tempfile.TemporaryDirectory() as name:
                live(build(Path(name)))
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                build(Path(name), "-fhpc")
                text = report(Path(name))
            print(text, end="")
            if command == "record":
                RECORDED.write_text(text)
            elif text != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
