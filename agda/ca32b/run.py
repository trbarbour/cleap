#!/usr/bin/env python3
"""Step CA32B: a charge that arrives at run time, dispatched to three fixed offers or searched the ordinary way; compiled, compared with an
account in Python, counted, weighed and measured (doc/reports/REPORT-CA32B.md). Run by hand; the study's check covers agda/clients/CA32B
and agda/test/refused/CA32B only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32b/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32b/run.py record'                the same, but write agda/ca32b/recorded/check.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32b/run.py fault'                 wrong dispatches; the comparison must see them
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32b/run.py size'                  source, interfaces, generated Haskell, seconds
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32b/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32b/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca32b/run.py table <raw.csv>                                            the summary, from the raw samples

The account knows a long piece as 3 + q units, and nothing of the generator, the solver or the dispatch. The runners are those of steps
CA13B and CA30C. Needs `agda` of the study's pin, works on a copy; run nothing else while it measures.
"""
import csv
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca32b" / "recorded" / "check.txt"
MALFORMED: Final = ("d", "d ", "d 4 4 2 1 9", "d 4 4 2 1 9 6 1", "x 4 4 2 1 9 6", "d1 4 4 2 1 9 6", "d3000000 4 4 2 1 9 6", "d 4 x 2 1 9 6")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32b: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
wide: Final = landed("ca30c").wide                       # GHC's counts, and one timed run
clock: Final = landed("ca13b")                           # live memory


# ---------------------------------------------------------------------------------------------------------------------
# The account

WAYS: Final = {"d": "dispatched", "v": "variable program"}
DISPATCHED: Final = (0, 1, 2)


@dataclass(frozen=True)
class Ask:
    t: int
    b: int
    c: int
    q: int
    fuel: int
    digits: str = ""                                     # one for each question of x, then of y: 0 open, 1 yes, 2 no

    def text(self, way: str, budget: int = 9) -> str:
        return f"{way}{self.digits} {self.t} {self.b} {self.c} {self.q} {budget} {self.fuel}"


@cache
def reply(a: Ask) -> str:
    """Every x from b down, and for each every y from c down. An answered question costs no fuel, and an open one costs one."""
    found: list[str] = []
    cut = False
    digits = a.digits or "0" * (a.b + a.c)

    def number(top: int, given: str, fuel: int) -> Iterator[tuple[int, int]]:
        nonlocal cut
        for value, digit in zip(range(top, 0, -1), given, strict=True):
            if digit == "1":
                yield value, fuel
                return
            if digit == "0":
                if fuel == 0:
                    cut = True
                    return
                fuel -= 1
                yield value, fuel
        yield 0, fuel

    for x, left in number(a.b, digits[:a.b], a.fuel):
        for y, _ in number(a.c, digits[a.b:], left):
            if x + (3 + a.q) * y == a.t:
                found.append(f" ({x},{y})")
    return ("c" if cut else "e") + "".join(found)


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

CHARGES: Final = range(5)


@cache
def asks() -> tuple[Ask, ...]:
    fresh = [Ask(t, b, c, q, fuel) for q, b, c in product(CHARGES, range(5), range(4)) for t in range(b + (3 + q) * c + 2) for fuel in range(b + c + 2)]
    dice = random.Random(32)
    given = [Ask(t, b, c, q, fuel, "".join(digits)) for q, b, c in product(CHARGES, range(4), range(3)) if b + c for t in range(b + (3 + q) * c + 2)
             for digits in product("012", repeat=b + c) for fuel in (0, 1, b + c) if dice.random() < 0.3]
    return (*fresh, *given)


BUDGETS: Final = (0, 9)


def grid() -> list[tuple[Ask, str, int]]:
    return [(a, way, k) for a in asks() for way in WAYS for k in (BUDGETS if way == "d" else (9,))]


def differing(program: object) -> list[tuple[str, str, str]]:
    asked = grid()
    got = program.ask([a.text(way, k) for a, way, k in asked], program.path.parent / "grid.tix")
    return [(a.text(way, k), line, reply(a)) for (a, way, k), line in zip(asked, got, strict=True) if line != reply(a)]


def compared(program: object) -> Iterator[str]:
    if bad := differing(program):
        fail(f"{len(bad)} replies differ, the first for {bad[0][0]!r}: {bad[0][1]!r}, expected {bad[0][2]!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    asked = grid()
    yield f"compared: {len(asked)} requests; {len(MALFORMED)} malformed requests refused"
    yield "charge | dispatched, fresh | dispatched, after decisions | cut | with pairs"
    for q in CHARGES:
        mine = [a for a, way, _ in asked if way == "d" and a.q == q]
        kinds = Counter(bool(a.digits) for a in mine)
        yield f"{q} | {kinds[False]} | {kinds[True]} | {sum(reply(a)[0] == 'c' for a in mine)} | {sum('(' in reply(a) for a in mine)}"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {
    "tiny: run 4, 4 short, 2 long": Ask(4, 4, 2, 0, 6),
    "run 20, 10 short, 5 long": Ask(20, 10, 5, 0, 15),
    "run 100, 100 short, 30 long": Ask(100, 100, 30, 0, 130),
    "run 999, 120 short, 60 long, fuel 60": Ask(999, 120, 60, 0, 60)}
COUNTED: Final = tuple((name, replace(a, q=q)) for name, a in CASES.items() for q in (0, 1, 2, 3))


def searches(program: object, a: Ask, way: str, file: Path) -> tuple[int, int]:
    if (got := program.ask([a.text(way)], file)[0]) != reply(a):
        fail(f"{a.text(way)}: the program prints {got[:200]!r}; expected {reply(a)[:200]!r}")
    solver, ordinary = (wide.entered(program, file.read_text(), *place) for place in (("CA22O.Search", "walk"), ("Kics.Runtime", "search")))
    return solver, ordinary


def misrouted(program: object) -> list[str]:
    """Charges 0, 1 and 2 have to go to the solver, and nothing else may."""
    wrong = []
    for n, (name, a) in enumerate(COUNTED):
        solver, ordinary = searches(program, a, "d", program.path.parent / f"r{n}.tix")
        if (a.q in DISPATCHED) != (solver > 0 and ordinary == 0) or (a.q not in DISPATCHED) != (solver == 0 and ordinary > 0):
            wrong.append(f"charge {a.q}, {name}: {solver} and {ordinary}")
    return wrong


def counted(program: object) -> Iterator[str]:
    if wrong := misrouted(program):
        fail(f"a charge goes the wrong way: {wrong[0]}")
    yield "calls of the search with a solver / calls of the ordinary search"
    yield "case | charge | reply | " + " | ".join(WAYS.values())
    for n, (name, a) in enumerate(COUNTED):
        cells = [" / ".join(map(str, searches(program, a, way, program.path.parent / f"{n}{way}.tix"))) for way in WAYS]
        yield f"{name} | {a.q} | {reply(a)[0]}, {reply(a).count('(')} pairs | " + " | ".join(cells)


# ---------------------------------------------------------------------------------------------------------------------
# Wrong dispatches

FAULTS: Final = (
    ("charge 0 goes to the offer for 1", "ask-any 0 fuel = ask-fit k", "ask-any 0 fuel = ask-joined k"),
    ("charge 2 goes to the offer for 1", "ask-any 2 fuel = ask-heavy k", "ask-any 2 fuel = ask-joined k"),
    ("charge 3 goes to the offer for 2", "  ask-any q fuel = ", "  ask-any 3 fuel = ask-heavy k t b c fuel\n  ask-any q fuel = "),
    ("charge 1 goes to the offer for 2 after decisions", "ask-any-after 1 fuel = joined-after k", "ask-any-after 1 fuel = heavy-after k"),
    ("charge 1 forgets the decisions", "ask-any-after 1 fuel = joined-after k t b c fuel", "ask-any-after 1 fuel _ = ask-joined k t b c fuel"),
    ("charge 1 isn't dispatched", "  ask-any 1 fuel = ask-joined k t b c fuel\n", ""))


def faults() -> None:
    with tempfile.TemporaryDirectory() as name:
        first = Path(name) / "right"

        def seen(program: object) -> tuple[list[tuple[str, str, str]], list[str]]:
            bad = differing(program)
            return bad, [] if bad else misrouted(program)
        bad, wrong = seen(program_of(first, "-fhpc"))
        if bad or wrong:
            fail(f"nothing is changed, and {len(bad)} requests differ, first {bad[:1] or wrong[:1]}")
        print("nothing is changed | 0 | none", flush=True)

        def one(n: int) -> tuple[bool, str]:
            what, part, instead = FAULTS[n]
            root = Path(name) / str(n)
            shutil.copytree(first, root)
            source = root / "clients/CA32B/Dispatch.agda"
            if source.read_text().count(part) != 1:
                fail(f"the source doesn't have this once: {part}")
            source.write_text(source.read_text().replace(part, instead))
            for old in root.rglob("*.tix"):
                old.unlink()
            bad, wrong = seen(program_of(root, "-fhpc"))
            return bool(bad or wrong), f"{what} | {len(bad)} | " + (" // ".join(bad[0]) if bad else wrong[0] if wrong else "NOT SEEN")
        with ThreadPoolExecutor(3) as pool:
            noticed = []
            for ok, line in pool.map(one, range(len(FAULTS))):
                print(line, flush=True)
                noticed.append(ok)
        if not all(noticed):
            fail(f"{noticed.count(False)} wrong programs aren't noticed")


# ---------------------------------------------------------------------------------------------------------------------
# Sizes. Proofs aren't in the compiled program: `Program` imports `Dispatch` only.

PARTS: Final = ("CA31A/Stock", "CA31A/Charge", "CA32B/Dispatch", "CA32B/Prices", "CA32B/Charges")
NO_DISPATCH: Final = "\n".join(f"  {name} {q} fuel = {call} k t b c fuel" for name, calls in (
    ("ask-any", ("ask-fit", "ask-joined", "ask-heavy")), ("ask-any-after", ("fit-after", "joined-after", "heavy-after"))) for q, call in enumerate(calls)).split("\n")


def seconds(root: Path, file: str) -> float:
    begin = time.perf_counter()
    if (done := subprocess.run(["agda", file], cwd=root / "ca32b", capture_output=True, text=True)).returncode:
        fail(f"{file} is refused: {done.stdout[-500:]}")
    return time.perf_counter() - begin


def sizes() -> None:
    with tempfile.TemporaryDirectory() as name:
        root = Path(name) / "with"
        program = build(root)
        for part in PARTS:                               # what isn't compiled is checked here
            seconds(root, f"../clients/{part}.agda")
        print("module | lines of code | source, bytes | interface, bytes | generated Haskell, bytes | seconds to check alone")
        for part in PARTS:
            source = root / f"clients/{part}.agda"
            faces = [f for f in root.rglob(f"{part}.agdai")]
            taken = []
            for _ in range(3):
                for face in faces:
                    face.unlink(missing_ok=True)
                taken.append(seconds(root, f"../clients/{part}.agda"))
            face = next(f for f in root.rglob(f"{part}.agdai"))
            haskell = root / "out/MAlonzo/Code" / f"{part}.hs"
            code = [line for line in source.read_text().splitlines() if line.strip() and not line.strip().startswith("--")]
            print(f"{part} | {len(code)} | {source.stat().st_size} | {face.stat().st_size} | {haskell.stat().st_size if haskell.exists() else 'not compiled'} | {statistics.median(taken):.1f}", flush=True)
        without = Path(name) / "without"
        shutil.copytree(root, without)
        source = without / "clients/CA32B/Dispatch.agda"
        lines = source.read_text().splitlines()
        if missing := [line for line in NO_DISPATCH if line not in lines]:
            fail(f"the source doesn't have {missing}")
        source.write_text("\n".join(line for line in lines if line not in NO_DISPATCH) + "\n")
        shutil.rmtree(without / "out")
        begin = time.perf_counter()
        other = build(without)
        whole = time.perf_counter() - begin
        print(f"program with the dispatch: {program.stat().st_size} bytes; without: {other.stat().st_size} bytes, {whole:.0f} s to compile")


# ---------------------------------------------------------------------------------------------------------------------
# Times and memory. A sequence is one process and repeats its request.

REPEATS: Final = (1, 10, 100)
Timed = tuple[str, int, str, int]                        # case, charge, way, calls


def timed_asks() -> list[Timed]:
    slow = "run 100, 100 short, 30 long", "run 999, 120 short, 60 long, fuel 60"
    return [("startup", 0, "d", 0), *((case, q, way, n) for case in CASES for q in (0, 1, 2, 3) for way in WAYS for n in REPEATS if n < 100 or case not in slow)]


def text_of(what: Timed) -> tuple[str, str]:
    case, q, way, n = what
    if case == "startup":
        return "", ""
    a = replace(CASES[case], q=q)
    return "\n".join([a.text(way)] * n), (reply(a) + "\n") * n


def measure(program: Path, samples: int, raw: Path) -> None:
    asked = timed_asks()
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "charge", "way", "calls", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for what in asked if turn % 2 else reversed(asked):
                given, expected = text_of(what)
                sample = wide.timing.run(program, given)
                if sample is None or sample.output != expected:
                    fail(f"{what}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow([turn, *what, f"{sample.elapsed:.5f}", f"{sample.cpu:.5f}", f"{sample.allocated:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(asked)} sequences, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, str, str, int], list[tuple[float, float]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            timed.setdefault((row["case"], row["charge"], row["way"], int(row["calls"])), []).append((1000 * float(row["elapsed s"]), float(row["allocated MB"])))

    def middle(rows: list[tuple[float, float]]) -> float:
        return statistics.median(ms for ms, _ in rows)

    def cell(rows: list[tuple[float, float]]) -> str:
        times = [ms for ms, _ in rows]
        return f"{middle(rows):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(mb for _, mb in rows):.1f}"
    print("ms for a process, the start included: median (range); allocated MB")
    print(f"startup: {cell(timed['startup', '0', 'd', 0])}")
    print("case | charge | calls | " + " | ".join(WAYS.values()) + " | saved for a call, ms")
    for (case, q, way, n), rows in timed.items():
        if way == "d" and n:
            other = timed[case, q, "v", n]
            print(f"{case} | {q} | {n} | {cell(rows)} | {cell(other)} | {(middle(other) - middle(rows)) / n:.3f}")


def memory(program: Path) -> None:
    print("live MB, sampled at small collections (-G1 -A256k -F0.1), for one call\ncase | charge | " + " | ".join(WAYS.values()))
    for case, a in COUNTED:
        cells = [f"{float(clock.peak(program, a.text(way), reply(a) + chr(10), '-G1', '-A256k', '-F0.1')[1]['max_bytes_used']) / 1e6:.2f}" for way in WAYS]
        print(f"{case} | {a.q} | " + " | ".join(cells), flush=True)


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    if not (root / "src").exists():
        for part in ("src", "clients", "ca32b"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca32b", capture_output=True, text=True)
    if done.returncode != 0:
        print(done.stdout[-1500:] + done.stderr[-500:], file=sys.stderr)
        fail("the driver is not compiled")
    return root / "out" / "Main"


def program_of(root: Path, *flags: str) -> object:
    return wide.counting.Program(build(root, *flags), root / "ca32b" / ".hpc")


def main() -> None:
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["fault"]:
            faults()
        case ["size"]:
            sizes()
        case ["memory"] | ["measure", _, _]:
            with tempfile.TemporaryDirectory() as name:
                program = build(Path(name), "-rtsopts")
                if sys.argv[1] == "memory":
                    memory(program)
                else:
                    measure(program, int(sys.argv[2]), Path(sys.argv[3]).resolve())
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = program_of(Path(name), "-fhpc")
                report = "\n".join([*counted(program), "", *compared(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.parent.mkdir(exist_ok=True)
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
