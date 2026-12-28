#!/usr/bin/env python3
"""Step CA31A: the guide's connector problem through CA19F.Certified, compiled, compared with an account in Python, counted and measured
(doc/reports/REPORT-CA31A.md). Run by hand; the study's check covers agda/clients/CA31A and agda/test/refused/CA31A only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31a/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31a/run.py record'                the same, but write agda/ca31a/recorded/check.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31a/run.py fault'                 wrong programs; the comparison must see them
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31a/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31a/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca31a/run.py table <raw.csv>                                            the summary, from the raw samples

The account knows the three problems as a length per long piece, and nothing of the generator, the solver or the evidence. The runners
are those of steps CA13B and CA30C. Needs `agda` of the study's pin, works on a copy; run nothing else while it measures.
"""
import csv
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca31a" / "recorded" / "check.txt"
MALFORMED: Final = ("j", "jc", "jc ", "jc 4 4 2 9", "jc 4 4 2 9 6 1", "xc 4 4 2 9 6", "jx 4 4 2 9 6", "jcz 4 4 2 9 6", "jiy 4 4 2 9 6", "jc 4 x 2 9 6")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31a: {message}")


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

LONG: Final = {"f": 3, "j": 4, "h": 5}                   # what a long piece takes, with its connector
NAMES: Final = {"f": "fit, no connector", "j": "joined, one unit", "h": "heavy, two units"}
WAYS: Final = {"c": "certified", "i": "installed", "g": "the guide's search"}


@dataclass(frozen=True)
class Ask:
    problem: str
    t: int
    b: int
    c: int
    fuel: int
    answers: str = ""                                    # to the first questions: y takes the number, n goes on to the next smaller one

    def text(self, way: str, budget: int = 9) -> str:
        return f"{self.problem}{way}{self.answers} {self.t} {self.b} {self.c} {budget} {self.fuel}"


@cache
def reply(a: Ask) -> str:
    """Every x from b down, and for each every y from c down. An answer that was given costs no fuel. As `yes` to x = 2 decides that
    number, the questions about smaller ones stay open, and nobody asks them on this way."""
    found: list[str] = []
    cut = False

    def number(top: int, given: str, fuel: int) -> Iterator[tuple[int, str, int]]:
        """The numbers from `top` down, with the answers and the fuel that are left after them"""
        nonlocal cut
        for value in range(top, 0, -1):
            if given:
                now, given = given[0], given[1:]
                if now == "y":
                    yield value, given, fuel
                    return
            elif fuel == 0:
                cut = True
                return
            else:
                fuel -= 1
                yield value, "", fuel
        yield 0, given, fuel

    for x, given, fuel in number(a.b, a.answers, a.fuel):
        for y, _, _ in number(a.c, given, fuel):
            if x + LONG[a.problem] * y == a.t:
                found.append(f" ({x},{y})")
    return ("c" if cut else "e") + "".join(found)


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

@cache
def asks() -> tuple[Ask, ...]:
    fresh = [Ask(p, t, b, c, fuel) for p, b, c in product(LONG, range(5), range(4)) for t in range(b + LONG[p] * c + 2) for fuel in range(b + c + 2)]
    given = [Ask(p, t, b, c, fuel, "".join(answers)) for p, b, c in product(LONG, range(4), range(3)) for t in range(b + LONG[p] * c + 2) for fuel in (0, 1, 2, b + c)
             for n in range(1, 5) for answers in product("yn", repeat=n)]
    return (*fresh, *given)


BUDGETS: Final = (0, 1, 9)


def grid() -> list[tuple[Ask, str, int]]:
    return [(a, way, k) for a in asks() for way in ("cg" if a.answers else "cig") for k in (BUDGETS if way != "g" else (9,))]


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
    ways = Counter((way, bool(a.answers)) for a, way, _ in asked)
    yield "requests to | fresh | with the first questions answered"
    yield from (f"{name} | {ways[way, False]} | {ways[way, True]}" for way, name in WAYS.items())
    yield "problem | certified requests | cut | with answers"
    for p, name in NAMES.items():
        mine = [reply(a) for a, way, _ in asked if way == "c" and a.problem == p]
        yield f"{name} | {len(mine)} | {sum(r[0] == 'c' for r in mine)} | {sum('(' in r for r in mine)}"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {
    "run 999, up to 120 short and 60 long, fuel 60": Ask("j", 999, 120, 60, 60),
    "run 99, up to 2 short and 200 long, enough fuel": Ask("j", 99, 2, 200, 202),
    "run 100, up to 100 short and 30 long, enough fuel": Ask("j", 100, 100, 30, 130),
    "the same without connector": Ask("f", 100, 100, 30, 130),
    "the same with two units": Ask("h", 100, 100, 30, 130),
    "the same with one unit, not more than 40 short": Ask("j", 100, 100, 30, 130, "n" * 60)}


def ways(a: Ask) -> str:
    return "cg" if a.answers else "cig"


def counted(program: object) -> Iterator[str]:
    yield "calls of the search with a solver / calls of the ordinary search"
    yield "case | reply | " + " | ".join(WAYS.values())
    for n, (case, a) in enumerate(CASES.items()):
        cells = {}
        for way in ways(a):
            file = program.path.parent / f"{n}{way}.tix"
            if (got := program.ask([a.text(way)], file)[0]) != reply(a):
                fail(f"{a.text(way)}: the program prints {got[:200]!r}; expected {reply(a)[:200]!r}")
            nodes, ordinary = (wide.entered(program, file.read_text(), *place) for place in (("CA22O.Search", "walk"), ("Kics.Runtime", "search")))
            if (way == "c" and (ordinary or not nodes)) or (way == "g" and nodes):
                fail(f"{case}, {way}: counted {nodes} and {ordinary}")
            cells[way] = f"{nodes} / {ordinary}"
        yield f"{case} | {reply(a)[0]}, {reply(a).count('(')} pairs | " + " | ".join(cells.get(way, "") for way in WAYS)


# ---------------------------------------------------------------------------------------------------------------------
# Wrong programs. Only definitions are changed.

FAULTS: Final = (
    ("the connector is forgotten", "settled (minus t (x + ((y + (y + y)) + y)))", "settled (minus t (x + (y + (y + y))))"),
    ("the call for two units asks the offer for one", "ask-heavy  = ask-chain heavy-offer", "ask-heavy  = ask-chain joined-offer"),
    ("yes and no are exchanged", "answered (yes ∷ as) (choice i l r) = (i , false)", "answered (yes ∷ as) (choice i l r) = (i , true)"),
    ("the answers are forgotten", "joined-after = ask-chain-after joined-offer start (numbers t b c) (drawn t b c) (joined-chain t b c) k fuel", "joined-after _ = ask-joined"),
)


def faults() -> None:
    with tempfile.TemporaryDirectory() as name:
        first = Path(name) / "right"
        if bad := differing(program_of(first)):
            fail(f"nothing is changed, and {len(bad)} requests differ, first {bad[0]}")
        print("nothing is changed | 0", flush=True)

        def one(n: int) -> tuple[bool, str]:
            what, part, instead = FAULTS[n]
            root = Path(name) / str(n)
            shutil.copytree(first, root)
            stock = root / "clients/CA31A/Stock.agda"
            if stock.read_text().count(part) != 1:
                fail(f"the source doesn't have this once: {part}")
            stock.write_text(stock.read_text().replace(part, instead))
            bad = differing(program_of(root))
            return bool(bad), f"{what} | {len(bad)} | " + (" // ".join(bad[0]) if bad else "NOT SEEN")
        with ThreadPoolExecutor(3) as pool:
            seen = []
            for noticed, line in pool.map(one, range(len(FAULTS))):
                print(line, flush=True)
                seen.append(noticed)
        if not all(seen):
            fail(f"{seen.count(False)} wrong programs aren't noticed")


# ---------------------------------------------------------------------------------------------------------------------
# Times and memory

TIMED: Final = [("startup", "g"), *((case, way) for case, a in CASES.items() for way in ways(a))]


def ask_of(case: str) -> Ask:
    return Ask("j", 0, 0, 0, 0) if case == "startup" else CASES[case]


def measure(program: Path, samples: int, raw: Path) -> None:
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "cpu s", "allocated MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for case, way in TIMED if turn % 2 else reversed(TIMED):
                sample = wide.timing.run(program, ask_of(case).text(way))
                if sample is None or sample.output != reply(ask_of(case)) + "\n":
                    fail(f"{case}, {way}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow([turn, case, way, f"{sample.elapsed:.5f}", f"{sample.cpu:.5f}", f"{sample.allocated:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(TIMED)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, str], list[dict[str, str]]] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            timed.setdefault((row["case"], row["way"]), []).append(row)

    def cell(rows: list[dict[str, str]]) -> str:
        times = [1000 * float(row["elapsed s"]) for row in rows]
        return f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in rows):.1f}"
    print(f"ms for a process, the start included: median (range); allocated MB\nstartup: {cell(timed['startup', 'g'])}\ncase | " + " | ".join(WAYS.values()))
    for case in CASES:
        print(f"{case} | " + " | ".join(cell(timed[case, w]) if (case, w) in timed else "" for w in WAYS))


def memory(program: Path) -> None:
    print("live MB, sampled at small collections (-G1 -A256k -F0.1), and the number of collections\ncase | " + " | ".join(WAYS.values()))
    for case, a in CASES.items():
        cells = {}
        for way in ways(a):
            _, seen = clock.peak(program, a.text(way), reply(a) + "\n", "-G1", "-A256k", "-F0.1")
            cells[way] = f"{float(seen['max_bytes_used']) / 1e6:.2f}, {seen['num_GCs']}"
        print(f"{case} | " + " | ".join(cells.get(w, "") for w in WAYS), flush=True)


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    if not (root / "src").exists():
        for part in ("src", "clients", "ca31a"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca31a", capture_output=True, text=True)
    if done.returncode != 0:
        print(done.stdout[-1500:] + done.stderr[-500:], file=sys.stderr)
        fail("the driver is not compiled")
    return root / "out" / "Main"


def program_of(root: Path, *flags: str) -> object:
    return wide.counting.Program(build(root, *flags), root / "ca31a" / ".hpc")


def main() -> None:
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["fault"]:
            faults()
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
