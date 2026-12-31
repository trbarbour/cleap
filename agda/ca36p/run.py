#!/usr/bin/env python3
"""Step CA36P: large amounts after answers that are taken first, compiled (doc/reports/REPORT-CA36P.md). Run by hand; the study's check covers
agda/clients/CA36P and agda/test/refused/CA36P.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36p/run.py check'                 the counts and the replies, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36p/run.py record'                the same, but write agda/ca36p/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36p/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36p/run.py live'                  the most live data of one run each
    python3 agda/ca36p/run.py table <raw.csv>                                            the summary, from the raw samples

The questions and what each should print are those of the account in agda/ca30q/run.py, which knows rows and keys. The ways, letters behind a question's,
are explained in agda/clients/CA36P/Program.agda.
"""
import csv
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from collections.abc import Iterator, Sequence
from concurrent.futures import ThreadPoolExecutor
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca36p" / "recorded.txt"
BIG: Final = 10**9
CAP: Final = 10.0                                        # seconds for one timed run, and as much heap as the other limit says
HEAP: Final = "-M2g"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36p: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
kept: Final = landed("ca34p")                            # how to run one process, and to read its counts
caps: Final = landed("ca32q")                            # the account
desk: Final = caps.desk

WHAT: Final = {"s": "settled, with the number", "c": "settled, as computed", "f": "at first, with the number", "d": "at first, as computed", "h": "with a hunt, with the number", "g": "GivenAmount after answers",
               "G": "GivenAmount after answers, as computed", "u": "GivenAmount after answers, at once", "v": "GivenAmount after answers, at once, as computed", "S": "CA35A's client", "F": "CA35A's client at first", "i": "GivenAmount", "k": "the keys of the draws", "o": "the ordinary search"}
SETTLED: Final = "schgGSo"
WALKS: Final = "cdGvSF"                                  # what reads the amount to its end
STAYS: Final = "sfhguko"

Question = tuple[str, int, int, int]


def text(way: str, q: Question, budget: int, fuel: int, digits: str = "") -> str:
    return f"{q[0]}{way}{digits}/ {q[1]} {q[2]} {q[3]} {budget} {fuel}"


def settled(q: Question, fuel: int, digits: str = "") -> str:
    return "".join(desk.truth(caps.Ask(*q, 0, fuel, digits)))


def at_once(q: Question, budget: int, fuel: int, digits: str = "") -> str:
    """GivenAmount's first word: it judges by the keys of all draws. Without a package it is the ordinary search."""
    a = caps.Ask(*q, budget, fuel, digits)
    status, found = desk.truth(a)
    return f"{status if a.name == 'a' else desk.base.pruned(a.query, budget, fuel, True).status}{found}"


def unequal(b: int, c: int, t: int) -> list[tuple[int, int]]:
    """The rows of `bundle` for t if y isn't x, which nobody asks when x is 0"""
    return sorted((x + y, z) for x in range(b + 1) for y in range(x + 1) for z in range(c + 1) if x + 2 * y + 1 + 3 * z == t and (x == 0 or y != x))


# ---------------------------------------------------------------------------------------------------------------------
# The counts. `e` is CA35A's `bundle` after "y isn't x", with x at most 2 and z at most 1. Its largest row costs 2 + 2 + 1 + 3 = 8.

SMALL: Final = (2, 1)
BUDGET, FUEL = 9, 9


def large(way: str, name: str, t: int) -> str:
    return text(way, (name, t, *SMALL), BUDGET, FUEL)


def entered(root: Path, line: str, want: str) -> Counter[str]:
    """How often each function was entered"""
    with tempfile.TemporaryDirectory() as name:
        got = kept.run(root / "out" / "Main", [line], counts=Path(name) / "one.tix")
        if want and got != [want]:
            fail(f"{line} prints {got}; expected {want!r}")
        ticked = (Path(name) / "one.tix").read_text()
    found = Counter[str]()
    for module, ticks in re.findall(r'TixModule "MAlonzo\.Code\.([^"]+)" \d+ \d+ \[([\d,]*)\]', ticked):
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (root / "ca36p" / ".hpc" / f"MAlonzo.Code.{module}.mix").read_text())
        for box, n in zip(boxes, ticks.split(","), strict=True):
            if top := re.fullmatch(r'TopLevelBox \["(du?_\S+)_\d+"\]', box):
                found[f"{module}.{kept.readable(top[1])}"] += int(n)
    return found


def grown(root: Path) -> Iterator[str]:
    yield "functions that are entered more often for a larger amount, with both counts; all others are entered equally often"

    def one(job: tuple[str, str]) -> str:
        name, way = job
        few, many = (1000, 3000) if way in WALKS else (BIG, 3 * BIG)
        first, then = (entered(root, large(way, name, t), "" if way == "k" else "e") for t in (few, many))
        rest = ", ".join(f"{f} {first[f]} {then[f]}" for f in sorted(first.keys() | then.keys()) if first[f] != then[f])
        if bool(rest) != (way in WALKS):
            fail(f"{name}, {WHAT[way]}: {rest or 'nothing is entered more often'}")
        return f"  {'after y is not x' if name == 'e' else 'without answers'}, {WHAT[way]}, {few:,} and {many:,}: {rest or 'none'}"
    with ThreadPoolExecutor(4) as pool:
        yield from pool.map(one, [*(("e", way) for way in STAYS + WALKS), *(("b", way) for way in "sgi")])
    # Without answers, on the same small amount: what the three clients with the number enter
    reading = ("Asking.", "CA12D.Program.", "CA34P.Program.", "CA36P.Program.")
    counts = {way: Counter({f: n for f, n in entered(root, large(way, "b", 5), settled(("b", 5, *SMALL), FUEL)).items() if not f.startswith(reading)}) for way in "giSs"}
    yield "  5 due, without answers, reading the request left out: " + ", ".join(f"{WHAT[way]} enters functions {n.total()} times" for way, n in counts.items())
    for one_way, other in ("gi", "sS"):
        more, less = counts[one_way] - counts[other], counts[other] - counts[one_way]
        yield f"  {WHAT[one_way]} against {WHAT[other]}, more: " + (", ".join(f"{f} by {n}" for f, n in sorted(more.items())) or "none") + "; less: " + (", ".join(f"{f} by {n}" for f, n in sorted(less.items())) or "none")


# ---------------------------------------------------------------------------------------------------------------------
# The replies

def in_parts(program: Path, lines: Sequence[str]) -> list[str]:
    parts = [lines[i:i + 3000] for i in range(0, len(lines), 3000)]
    with ThreadPoolExecutor(4) as pool:
        return [reply for some in pool.map(lambda n: kept.run(program, parts[n], counts=program.parent / f"part-{n}.tix"), range(len(parts))) for reply in some]


def compared(program: Path) -> Iterator[str]:
    asks: list[tuple[Question, str, int, int]] = [(q, "", budget, fuel) for q in caps.questions() for budget in (0, 3, 40) for fuel in range(desk.keys_of(*q) + 2)]
    asks += [(q, "".join(digits), budget, fuel) for q in desk.SMALL for digits in product("012", repeat=desk.keys_of(*q)) for budget in (2, 20) for fuel in range(min(desk.keys_of(*q), 4) + 1)]
    ways = "schgGSofdFuv"
    replies = in_parts(program, [text(way, q, budget, fuel, digits) for q, digits, budget, fuel in asks for way in ways])
    seen = Counter[str]()
    for i, (q, digits, budget, fuel) in enumerate(asks):
        got = dict(zip(ways, replies[i * len(ways):(i + 1) * len(ways)], strict=True))
        want, where = settled(q, fuel, digits), text("?", q, budget, fuel, digits)
        if any(got[way] != want for way in SETTLED):
            fail(f"{where}: {got}, expected {want!r}")
        if len({got[way] for way in "fdF"}) > 1 or got["f"][0] not in ("u", want[0]) or got["f"][1:] != want[1:]:
            fail(f"{where} at first: {got}, expected {want!r}")
        if {got["u"], got["v"]} != {at_once(q, budget, fuel, digits)}:
            fail(f"{where} at once: {got}, expected {at_once(q, budget, fuel, digits)!r}")
        for what, is_so in (("after decisions", digits.strip("0")), ("without a package", q[0] == "a"), ("cut", want[0] == "c"), ("open at first", got["f"][0] == "u"), ("open at once by GivenAmount's keys", got["u"][0] == "u")):
            seen[what] += bool(is_so)
    yield f"compared: {len(asks)} questions, each in {len(ways)} ways, against the account from the rows: " + ", ".join(f"{n} {what}" for what, n in seen.items())
    fresh = [(q, budget, fuel) for q, digits, budget, fuel in asks if not digits]
    if in_parts(program, [text("i", *a) for a in fresh]) != [settled(q, fuel) for q, _, fuel in fresh]:
        fail("GivenAmount")
    yield f"compared: GivenAmount on the {len(fresh)} without decisions, the same replies"

    named = [(("e", t, b, c), fuel) for b in range(4) for c in range(3) for t in (*range(b * 3 + 3 * c + 3), BIG) for fuel in range(8)]
    for (q, fuel), ordinary in zip(named, in_parts(program, [text("o", q, 9, fuel) for q, fuel in named]), strict=True):
        rows = sorted((int(x), int(y)) for x, y in re.findall(r"\((\d+),(\d+)\)", ordinary))
        if not set(rows) <= set(unequal(q[2], q[3], q[1])) or ordinary[0] == "e" and rows != unequal(q[2], q[3], q[1]):
            fail(f"{q}, {fuel}: {ordinary}")
    amounts = [(q, fuel, way) for q, fuel in named for way in ("shg" if q[1] == BIG else "schgGS")]
    replies = in_parts(program, [line for q, fuel, way in amounts for line in (text(way, q, 9, fuel), text("o", q, 9, fuel))])
    if replies[::2] != replies[1::2]:
        fail("bundle after y is not x")
    yield f"compared: {len(amounts)} requests about bundle after \"y isn't x\", {sum(q[1] == BIG for q, _, _ in amounts)} of them with 10^9 due; the rows are those of the loops"

    open_ones = [(t, b, c) for b in range(3) for c in range(3) for t in range(b + 2 * c + 2)]
    replies = in_parts(program, [text(way, ("y", t, b, c), 3, 4, digit) for t, b, c in open_ones for digit in "012" for way in "cGo"])
    for i, ((t, b, c), digit) in enumerate(product(open_ones, "012")):      # t or 1 due; digits 1 and 2 decide it
        one = set(replies[3 * i:3 * i + 3])
        if len(one) > 1 or digit != "0" and one != {settled(("c", t if digit == "1" else 1, b, c), 4)}:
            fail(f"{t} or 1 due, digit {digit}, {b} {c}: {one}")
    yield f"compared: {len(open_ones)} open amounts, each open and decided both ways, as computed; a decided one has the replies of its number"
    wrong = ["e", "es", "es/ 1 1 1 1", "zs/ 1 1 1 1 1", "ys/ 1 1 1 1 1", "ez/ 1 1 1 1 1", "es3/ 1 1 1 1 1", "es/ 1 1 1 1 1 1"]
    if refused := [line for line in kept.run(program, wrong, counts=program.parent / "wrong.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    yield f"refused: {len(wrong)} malformed requests"


# ---------------------------------------------------------------------------------------------------------------------
# Times

def jobs() -> dict[tuple[str, str], str]:
    found = {("nothing", "-"): ""}
    for t in (5, 10**4, 10**6, 10**7, BIG):
        for way in "sSgG":
            found[f"after y is not x, {t:,} due", WHAT[way]] = large(way, "e", t)
        for way in "sSgi":
            found[f"without answers, {t:,} due", WHAT[way]] = large(way, "b", t)
    for bound in (20, 60):                               # larger draws, and more due than they can pay
        for way in "sSgG":
            found[f"after y is not x, x up to {bound}, {BIG if way in 'sg' else 10**6:,} due", WHAT[way]] = text(way, ("e", BIG if way in "sg" else 10**6, bound, 1), BUDGET, FUEL)
    return found


def once(program: Path, line: str) -> tuple[str, float, float]:
    """What is printed, seconds, and allocated MB. A run that is stopped prints why."""
    with tempfile.TemporaryDirectory() as name:
        stats = Path(name) / "rts"
        start = time.monotonic()
        try:
            done = subprocess.run([program, "+RTS", HEAP, f"-t{stats}", "--machine-readable", "-RTS"], input=line + "\n", capture_output=True, text=True, timeout=CAP)
        except subprocess.TimeoutExpired:
            return "stopped by the time limit", time.monotonic() - start, 0.0
        elapsed = time.monotonic() - start
        if done.returncode:
            return "stopped by the heap limit" if "eap" in done.stderr else fail(done.stderr[-300:]), elapsed, 0.0
        told = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', stats.read_text()))
    return done.stdout.strip(), elapsed, int(told["bytes allocated"]) / 1e6


def measure(program: Path, samples: int, raw: Path) -> None:
    timed = jobs()
    stopped: dict[tuple[str, str], str] = {}
    replies: dict[str, set[str]] = {}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "allocated MB", "stopped"])
        for turn in range(samples + 1):                  # the first one is a warm-up, and what is stopped there isn't tried again
            for job, line in Random(turn).sample(list(timed.items()), len(timed)):
                if job in stopped:
                    continue
                said, elapsed, allocated = once(program, line)
                if said.startswith("stopped"):
                    if turn:
                        fail(f"{job} was fast enough before")
                    stopped[job] = said
                    table.writerow([0, *job, f"{elapsed:.5f}", "", said])
                    continue
                replies.setdefault(job[0], set()).add(said)
                if turn:
                    table.writerow([turn, *job, f"{elapsed:.5f}", f"{allocated:.3f}", ""])
    if bad := {case: said for case, said in replies.items() if len(said) > 1}:
        fail(f"replies differ: {bad}")
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(timed)} jobs, one warm-up and {samples} rounds in mixed order, {len(stopped)} stopped by {CAP:.0f} s or {HEAP}")
    table_of(raw)


def live(program: Path) -> None:
    """A small nursery and one generation, so that every collection is a major one and sees all live data"""
    print("most live kB that a collection saw, one process each, -A64k -G1")
    for t in (1000, 10**5, BIG):
        for way in STAYS + WALKS:
            if t < BIG or way not in WALKS:
                line = large(way, "e", t)
                _, told = kept.once(program, line, "", "-A64k", "-G1")
                print(f"after y is not x, {t:,} due | {WHAT[way]} | {int(told['max_bytes_used']) / 1e3:.0f}")


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, str], list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            timed.setdefault((row["case"], row["way"]), []).append(row)
    print("ms for a process, the start included: median (range); allocated MB")
    for (case, way), rows in sorted(timed.items()):
        if rows[0]["stopped"]:
            print(f"{case} | {way} | {rows[0]['stopped']} after {float(rows[0]['elapsed s']):.1f} s")
            continue
        ms = [1000 * float(row["elapsed s"]) for row in rows]
        print(f"{case} | {way} | {statistics.median(ms):.1f} ({min(ms):.1f} to {max(ms):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}")


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca36p"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca36p", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return root / "out" / "Main"


def main() -> None:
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
                root = Path(name)
                build(root, "-fhpc")
                report = "\n".join([*grown(root), "", *compared(root / "out" / "Main")]) + "\n"
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says: {report}")
            print("ca36p: ok")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
