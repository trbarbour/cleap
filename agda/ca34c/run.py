#!/usr/bin/env python3
"""Step CA34C: CA33C's repeated sum, made by halving the number of uses; compiled, compared with an account in Python, counted, weighed
and measured (doc/reports/REPORT-CA34C.md). Run by hand; the study's check covers agda/clients/CA34C and agda/test/refused/CA34C only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca34c/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34c/run.py record'                the same, but write agda/ca34c/recorded/check.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34c/run.py fault'                 wrong programs; the comparison must see them
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34c/run.py memory'                live memory, not timed
    nix-shell agda/toolchain.nix --run 'python3 agda/ca34c/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds
    python3 agda/ca34c/run.py table <raw.csv>                                            the summary, from the raw samples

The account, the problems and the runners are those of step CA33C, which has landed. The account knows a long piece as 3 + q units, and
nothing of sums, the solver or the cap. Needs `agda` of the study's pin, works on a copy; run nothing else while it measures.
"""
import csv
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca34c" / "recorded" / "check.txt"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca34c: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
old: Final = landed("ca33c")
wide: Final = old.wide                                   # GHC's counts, and one timed run
Ask: Final = old.Ask
CAP: Final = old.LIMIT                                   # for the comparison and the counts; the program takes any
TINY, MIDDLE, LARGE, LONG = old.CASES
MALFORMED: Final = ("b", "b ", "b 4 4 2 1 9 6", "b 4 4 2 1 9 6 3 1", "x 4 4 2 1 9 6 3", "b1 4 4 2 1 9 6 3", "m0 4 4 2 1 9 6 3", "l0 4 x 2 1 9 6 3")

SEARCHES: Final = {"b": "balanced", "o": "right-growing (CA33C)", "v": "product, ordinary search"}
SUMS: Final = {"m": "make, balanced", "n": "make, right-growing", "s": "visit, balanced", "u": "visit, right-growing"}


def way_down(uses: int) -> int:
    """How many sums are on the way down the right side of a balanced sum: every halving is one, and so is every extra use."""
    return 0 if uses == 1 else 1 + (uses % 2) + way_down(uses // 2)


def sum_reply(way: str, q: int) -> str:
    """A long piece is three uses and q more. The two parts are one more sum."""
    return str({"m": 1 + way_down(q) if q else 2, "n": q if q else 2, "s": 3 + q, "u": 3 + q}[way])


def sum_text(way: str, q: int) -> str:
    return Ask(4, 4, 2, q, 6).text(way)


# ---------------------------------------------------------------------------------------------------------------------
# The comparison

LENGTHS: Final = (*range(70), 100, 255, 256, 257, 1000, 1023, 1024, 1025)
MILLION: Final = old.HUGE[1]


def grid(million: bool) -> list[tuple[object, str, int]]:
    """Every way with two budgets of the solver. A charge of a million is only for the cap, and for making a sum."""
    return [(a, way, k) for a in old.asks() for way in "bl" if a.q < MILLION or (way == "l" and million) for k in (0, 9)]


def differing(program: object, million: bool = True) -> list[tuple[str, str, str]]:
    asked = [(a.text(way, k), old.reply(a)) for a, way, k in grid(million)] + [(sum_text(way, q), sum_reply(way, q)) for way in SUMS for q in LENGTHS]
    if million:
        asked += [(sum_text(way, MILLION), sum_reply(way, MILLION)) for way in "ms"]
    got = program.ask([text for text, _ in asked], program.path.parent / "grid.tix")
    return [(text, line, want) for (text, want), line in zip(asked, got, strict=True) if line != want]


def compared(program: object) -> Iterator[str]:
    if bad := differing(program):
        fail(f"{len(bad)} replies differ, the first for {bad[0][0]!r}: {bad[0][1]!r}, expected {bad[0][2]!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "bad.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    asked = grid(True)
    decided = sum(bool(a.digits) for a, _, _ in asked)
    yield f"compared: {len(asked)} searches, {decided} of them after decisions; {4 * len(LENGTHS) + 2} sums; {len(MALFORMED)} malformed requests refused"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed. The places are the functions that make a sum, list its uses, count one variable in that list, and take a step.

PLACES: Final = {"make": (("CA34C.Balanced", "many"), ("CA33C.Written", "uses")), "list": (("CA18B.Hints", "items"),), "count": (("CA18B.Hints", "count"),),
                 "steps": (("CA22O.Search", "walk"),), "ordinary steps": (("Kics.Runtime", "search"),)}
COUNTED: Final = tuple((case, q) for case in (TINY, MIDDLE) for q in (0, 1, 3, 20, 100, 200, 400))


def work(program: object, text: str, want: str, file: Path) -> list[int]:
    if (got := program.ask([text], file)[0]) != want:
        fail(f"{text}: the program prints {got[:200]!r}; expected {want[:200]!r}")
    counts = file.read_text()
    return [sum(wide.entered(program, counts, *place) for place in places) for places in PLACES.values()]


def misrouted(program: object) -> list[str]:
    """Above the cap no sum may be made and the solver may not run; up to it the ordinary search may not."""
    wrong = []
    for n, q in enumerate((CAP - 1, CAP, CAP + 1, MILLION)):
        a = Ask(6, 6, 1, q, 7)
        made, _, _, solver, ordinary = work(program, a.text("l"), old.reply(a), program.path.parent / f"cap{n}.tix")
        if (made > 0, solver > 0, ordinary > 0) != ((True, True, False) if q <= CAP else (False, False, True)):
            wrong.append(f"{a.text('l')}: {made} sums made, {solver} steps with the solver, {ordinary} ordinary")
    return wrong


def counted(program: object) -> Iterator[str]:
    if wrong := misrouted(program):
        fail(f"a charge goes the wrong way: {wrong[0]}")
    yield f"at the cap of {CAP} a sum is made, and above it none, also for a million"
    yield "\nmaking a sum, and visiting its uses: entries of the function that makes it"
    yield "charge | " + " | ".join(SUMS.values())
    for q in (3, 20, 1000, 100_000):
        yield f"{q} | " + " | ".join(str(work(program, sum_text(way, q), sum_reply(way, q), program.path.parent / f"s{q}{way}.tix")[0]) for way in SUMS)
    yield "\none call: entries of the functions that " + " / ".join(("make a sum", "list its uses", "count a variable", "take a step", "take an ordinary step"))
    yield "case | charge | " + " | ".join(SEARCHES.values())
    for n, (case, q) in enumerate(COUNTED):
        a = replace(old.CASES[case], q=q)
        yield f"{case} | {q} | " + " | ".join(" / ".join(map(str, work(program, a.text(way), old.reply(a), program.path.parent / f"{n}{way}.tix"))) for way in SEARCHES)


# ---------------------------------------------------------------------------------------------------------------------
# Wrong programs

FAULTS: Final = (
    ("the extra use is forgotten", "one-extra true  g = y ⊕ g", "one-extra true  g = g"),
    ("an extra use at every step", "one-extra false g = g", "one-extra false g = y ⊕ g"),
    ("a half in place of the double", "twice g = g ⊕ g", "twice g = g"),
    ("one use too many", "⊕ many q q", "⊕ many (suc q) (suc q)"),
    ("the depth is too small", "⊕ many q q", "⊕ many 3 q"),
    ("the decisions are forgotten", "  ask-balanced-after = ask-with-after (long-balanced q) k t b c fuel", "  ask-balanced-after _ = ask-balanced"),
    ("the cap isn't looked at", "  ask-capped = by (cap < q) (ask-charged t b c q fuel) (ask-balanced k t b c q fuel)", "  ask-capped = ask-balanced k t b c q fuel"),
    ("above the cap the charge is cut down to it", "  ask-capped = by (cap < q) (ask-charged t b c q fuel)", "  ask-capped = by (cap < q) (ask-balanced k t b c cap fuel)"))


def faults() -> None:
    with tempfile.TemporaryDirectory() as name:
        first = Path(name) / "right"

        def seen(program: object) -> tuple[list[tuple[str, str, str]], list[str]]:
            bad = differing(program, million=False)      # a wrong program would search with a sum of a million uses
            if bad:
                return bad, []
            a = Ask(6, 6, 1, 100, 7)
            made = work(program, a.text("l"), old.reply(a), program.path.parent / "above.tix")[0]
            return [], [f"{a.text('l')}: {made} entries make a sum above the cap"] if made else misrouted(program)
        bad, wrong = seen(program_of(first, "-fhpc"))
        if bad or wrong:
            fail(f"nothing is changed, and {len(bad)} requests differ, first {bad[:1] or wrong[:1]}")
        print("nothing is changed | 0 | none", flush=True)

        def one(n: int) -> tuple[bool, str]:
            what, part, instead = FAULTS[n]
            root = Path(name) / str(n)
            shutil.copytree(first, root)
            source = root / "clients/CA34C/Balanced.agda"
            if source.read_text().count(part) != 1:
                fail(f"the source doesn't have this once: {part}")
            source.write_text(source.read_text().replace(part, instead))
            for stale in root.rglob("*.tix"):
                stale.unlink()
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
# Times and memory. A sequence is one process and repeats its request.

Timed = tuple[str, int, str, int]                        # case, charge, way, calls


def timed_asks() -> list[Timed]:
    calls = {TINY: 100, MIDDLE: 100, LARGE: 4, LONG: 4}
    searches = [(case, q, way, 1 if q == 1000 else n if q <= 20 else max(1, n // 10)) for case, n in calls.items() for q in (0, 3, 20, 100, 1000) for way in SEARCHES]
    sums = [("sum", q, way, n) for q, n in ((3, 1000), (1000, 100), (100_000, 10)) for way in SUMS]
    huge = [(TINY, MILLION, way, 1) for way in "lv"] + [("sum", MILLION, way, 1) for way in SUMS]
    return [("startup", 0, "b", 0), *sums, *searches, *huge]


def text_of(what: Timed) -> tuple[str, str]:
    case, q, way, n = what
    if case == "startup":
        return "", ""
    if case == "sum":
        return "\n".join([sum_text(way, q)] * n), f"{sum_reply(way, q)}\n" * n
    a = replace(old.CASES[case], q=q)
    return "\n".join([a.text(way)] * n), (old.reply(a) + "\n") * n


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
    for way in "bo":                                     # once, and not in the rounds: what a charge of 10,000 does
        a = replace(old.CASES[TINY], q=10_000)
        sample = wide.timing.run(program, a.text(way))
        print(f"{TINY}, charge 10000, {SEARCHES[way]}, one run: " + (f"{sample.elapsed:.1f} s" if sample else "stopped by the limit of the runner (60 s)"))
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
    print(f"startup: {cell(timed['startup', '0', 'b', 0])}")
    names = SEARCHES | SUMS | {"l": "with the cap"}
    print("case | charge | calls | way | ms; MB | ms for a call, without the start")
    start = middle(timed["startup", "0", "b", 0])
    for (case, q, way, n), rows in timed.items():
        if n:
            print(f"{case} | {q} | {n} | {names[way]} | {cell(rows)} | {(middle(rows) - start) / n:.4f}")


def memory(program: Path) -> None:
    def live(text: str, want: str) -> str:
        return f"{float(old.clock.peak(program, text, want + chr(10), '-G1', '-A64k')[1]['max_bytes_used']) / 1e6:.2f}"
    print("most live MB, every collection complete (-A64k -G1), for one call\n\ncharge | " + " | ".join(SUMS.values()))
    for q in (3, 1000, 100_000, MILLION):
        print(f"{q} | " + " | ".join(live(sum_text(way, q), sum_reply(way, q)) for way in SUMS), flush=True)
    print("\ncase | charge | " + " | ".join(SEARCHES.values()))
    for case, a in old.CASES.items():
        for q in (0, 3, 20, 100, 1000):
            print(f"{case} | {q} | " + " | ".join(live(replace(a, q=q).text(way), old.reply(replace(a, q=q))) for way in SEARCHES), flush=True)


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, *flags: str) -> Path:
    if not (root / "src").exists():
        for part in ("src", "clients", "ca34c"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca34c", capture_output=True, text=True)
    if done.returncode != 0:
        print(done.stdout[-1500:] + done.stderr[-500:], file=sys.stderr)
        fail("the driver is not compiled")
    return root / "out" / "Main"


def program_of(root: Path, *flags: str) -> object:
    return wide.counting.Program(build(root, *flags), root / "ca34c" / ".hpc")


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
