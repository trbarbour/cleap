#!/usr/bin/env python3
"""Step CA28B: the first solver budget that loses a status, compiled, compared, counted and measured (doc/reports/REPORT-CA28B.md). Run by
hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28b/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28b/run.py record'                the same, but write agda/ca28b/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28b/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, and the live memory
    python3 agda/ca28b/run.py table <raw.csv>                                            the summary, from the raw samples

The account of a search with one budget is step CA18B's, and the queries are step CA27O's. The account of this step asks for every budget up to
two more than the limit, so it takes neither the limit nor the halving for granted. The two limits are computed here in another way. How often
a function was entered is GHC's own count (`-fhpc`). The times are of a build without it. Everything runs on a copy.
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
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca28b" / "recorded.txt"
MALFORMED: Final = ("waah 1 1 1 1", "waah 1 1 1 1 1 1", "xaah 1 1 1 1 1", "wxah 1 1 1 1 1", "waxh 1 1 1 1 1", "waaz 1 1 1 1 1", "waa", "waah")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28b: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
queries: Final = landed("ca27o")                         # the queries, and the lists of keys
wide: Final = queries.wide                               # the evidence, GHC's counters and the clock
pruning: Final = queries.pruning                         # step CA18B's account of the pruned search
Key = tuple[bool, ...]
Keys = tuple[Key, ...]


# ---------------------------------------------------------------------------------------------------------------------
# The two limits, and what is known at each budget

@dataclass(frozen=True)
class Query:
    """The numbers are t, u, b and c, as `CA28B.Program` has them."""
    name: str
    t: int
    u: int
    b: int
    c: int
    fuel: int

    def text(self, keys: str, evidence: str, demand: str) -> str:
        return f"{self.name}{keys}{evidence}{demand} {self.t} {self.u} {self.b} {self.c} {self.fuel}"

    def guard(self) -> pruning.Guard:
        return queries.Query(self.name, self.t, self.u, self.b, self.c, 0, self.fuel).guard()


@cache
def height(a: pruning.Number) -> int:
    match a:
        case pruning.More(_, of):
            return height(of)
        case pruning.Choice(_, off, on):
            return 1 + max(height(off), height(on))
        case _:
            return 0


def quick_limit(guard: pruning.Guard) -> int:
    return max(2, sum(height(guard.env[i]) for i in pruning.items(guard.total) if i is not None))


def longest(guard: pruning.Guard, fuel: int, solver: Keys) -> int:
    """The longest announcement on any way of the ordinary search. The ways are listed one decision at a time, with a list of what is still to
    be read, and nothing is pruned."""
    order, best, unknowns = pruning.items(guard.total), 0, set(solver)
    # Each entry: what is left to pay (None if too much is paid), the place, a number that is being read there, the fuel and the decisions
    waiting: list[tuple[int | None, int, pruning.Number | None, int, dict[Key, bool]]] = [(guard.target, 0, None, fuel, {})]
    while waiting:
        left, place, number, fuel, state = waiting.pop()
        if number is None:
            if place < len(order):
                if order[place] is None:
                    waiting.append((left - 1 if left else None, place + 1, None, fuel, state))
                    continue
                bits = pruning.needed(guard.env, left, order[place:])
                best = max(best, (2 if solver else 0) if bits is None else sum(key in unknowns for key, _ in bits))
                number = guard.env[order[place]]
            elif place == len(order) and left != 0 or place == len(order) + 2:
                continue
            else:
                number = guard.pair[place - len(order)]
        match number:
            case pruning.Choice(key, off, on) if key in state:
                waiting.append((left, place, on if state[key] else off, fuel, state))
            case pruning.Choice(key, off, on) if fuel:
                best = max(best, int(key in unknowns))
                waiting += [(left, place, branch, fuel - 1, {**state, key: b}) for b, branch in ((True, on), (False, off))]
            case pruning.Numeral(value) | pruning.More(value, _):
                if place < len(order):
                    left = left - value if left is not None and left >= value else None
                waiting.append((left, place + 1, None, fuel, state) if isinstance(number, pruning.Numeral) else (left, place, number.of, fuel, state))
    return best


LISTS: Final = {"a": ("all draws", "f"), "s": ("the sum's", "s"), "f": ("the sum's, one more in front", "m")}      # and the names in step CA25A
EVIDENCE: Final = {"n": "none", "a": "all draws", "s": "the sum's"}


@dataclass(frozen=True)
class Seen:
    known: str                                           # a digit for each budget
    longest: int
    quick: int

    @property
    def first(self) -> int | None:
        return self.known.index("0") if "0" in self.known else None

    def printed(self, demand: str) -> str:
        match demand:
            case "o" | "h" | "x":
                return "never" if self.first is None else f"from {self.first}"
            case "l":
                return str(self.longest)
            case "q":
                return str(self.quick)
            case "k":
                return self.known
        fail(f"no demand {demand}")


def seen(q: Query, wanted: str = "asf") -> dict[str, Seen]:
    """By the list and the evidence, for the lists that are wanted"""
    guard = q.guard()
    lists, quick = queries.parting.lists(guard), quick_limit(guard)
    accounts = {}
    for keys, (_, name) in ((keys, LISTS[keys]) for keys in wanted):
        reports = [pruning.go(guard, q.fuel, pruning.Solver(lists[name], budget)) for budget in range(quick + 3)]
        most = longest(guard, q.fuel, lists[name])
        for evidence in EVIDENCE:
            counted = None if evidence == "n" else lists["f" if evidence == "a" else "s"]
            known = "".join("0" if wide.verdict(report, counted, q.fuel).startswith("unknown") else "1" for report in reports)
            if "01" in known or known[0] != "1" or len(set(known[most:])) != 1 or most > quick:
                fail(f"{q}, {keys}{evidence}: {known}, with the limits {most} and {quick}")
            accounts[keys + evidence] = Seen(known, most, quick)
    return accounts


def grid() -> list[Query]:
    return list(dict.fromkeys(Query(q.name, q.t, q.u, q.b, q.c, q.fuel) for q in queries.grid()))


DEMANDS: Final = "ohxlqk"
PARTS: Final = 16                                        # the requests, dealt out to this many runs of the program


def compared(program: wide.counting.Program) -> Iterator[str]:
    asked = grid()
    accounts = [seen(q) for q in asked]
    pairs = [(q.text(which[0], which[1], demand), x.printed(demand)) for q, account in zip(asked, accounts, strict=True) for which, x in account.items() for demand in DEMANDS]
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        printed = list(pool.map(lambda n: program.ask([request for request, _ in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    for part, lines in zip(parts, printed, strict=True):
        for (request, want), got in zip(part, lines, strict=True):
            if got != want:
                fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "malformed.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(asked)} queries, {len(pairs)} requests; {len(MALFORMED)} malformed requests refused"
    yield "the solver's keys | evidence | never lost | first lost at 1 | at 2 | at 3 | at the longest announcement | at the limit from the heights"
    for which in accounts[0]:
        some = [account[which] for account in accounts]
        firsts = Counter(x.first for x in some)
        if set(firsts) - {None, 1, 2, 3}:
            fail(f"{which}: {firsts}")
        yield " | ".join((LISTS[which[0]][0], EVIDENCE[which[1]], *(str(firsts[n]) for n in (None, 1, 2, 3)), str(sum(x.first == x.longest for x in some)), str(sum(x.first == x.quick for x in some))))
    other = sum(account["aa"].first != account["sa"].first for account in accounts)
    if any(account["aa"].first != account["fa"].first for account in accounts):
        fail("one key more in front doesn't give CA19F's answer")
    yield f"with all draws as evidence, the sum's list and the list of all draws have another first loss in {other} queries, and with one key more in front in none"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

CASES: Final = {"late, 100 choices": (Query("l", 1, 100, 2, 0, 1), "aa"), "the same, the sum's list": (Query("l", 1, 100, 2, 0, 1), "sa"), "large, lost at once": (Query("w", 40, 20, 40, 20, 59), "aa"),
                "large, never lost": (Query("w", 20, 10, 20, 10, 41), "aa"), "repeated keys, never lost": (Query("d", 43, 0, 20, 0, 20), "aa"), "lost at the limit": (Query("a", 2, 0, 0, 2, 1), "aa")}
WAYS: Final = {"o": "one by one", "h": "halving", "x": "halving, longest announcement"}
COUNTED: Final = {"budgets": ("CA20F.Use", "report'45'with"), "nodes": ("CA15E.Prune", "prune"), "keys": ("CA28B.Use", "keys")}


def budgets(way: str, x: Seen) -> int:
    """How many budgets are asked. Halving asks for the limit, and then once for each doubling from 1 to the limit."""
    if way == "o":
        return x.quick + 1 if x.first is None else x.first + 1
    limit = x.quick if way == "h" else x.longest
    return 1 if x.first is None else 1 + (limit - 1).bit_length()


def counted(program: wide.counting.Program) -> Iterator[str]:
    def work(case: str, way: str) -> dict[str, int]:
        q, which = CASES[case]
        file = program.path.parent / f"{case}-{way}.tix".replace(" ", "-").replace(",", "")
        want = [accounts[case].printed(way)]
        if (got := program.ask([q.text(which[0], which[1], way)], file)) != want:
            fail(f"{case}, {way}: the program prints {got}; expected {want}")
        return {what: wide.entered(program, file.read_text(), *place) for what, place in COUNTED.items()}
    accounts = {case: seen(q, which[0])[which] for case, (q, which) in CASES.items()}
    jobs = [(case, way) for case in CASES for way in WAYS]
    with ThreadPoolExecutor(4) as pool:
        done = dict(zip(jobs, pool.map(lambda job: work(*job), jobs), strict=True))
    yield "budgets that are asked / calls of the pruned search"
    yield "query | first lost | longest announcement | limit from the heights | " + " | ".join(WAYS.values())
    for case, x in accounts.items():
        for way in WAYS:
            if (got := done[case, way]["budgets"]) != budgets(way, x) or done[case, way]["keys"] != 1:
                fail(f"{case}, {way}: {done[case, way]}, expected {budgets(way, x)} budgets")
        yield " | ".join((case, x.printed("o"), str(x.longest), str(x.quick), *(f"{done[case, way]['budgets']} / {done[case, way]['nodes']}" for way in WAYS)))


# ---------------------------------------------------------------------------------------------------------------------
# Times and memory

Place = tuple[str, str]
PLACES: Final[list[Place]] = [(case, way) for case in CASES for way in (*WAYS, "q", "l")]


def sampled(program: Path, accounts: dict[str, Seen], place: Place, options: tuple[str, ...] = ()) -> wide.timing.Sample:
    case, way = place
    q, which = CASES[case]
    sample = wide.timing.run(program, q.text(which[0], which[1], way), options)
    if sample is None or sample.output != accounts[case].printed(way) + "\n":
        fail(f"{place}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
    return sample


def measure(program: Path, samples: int, raw: Path) -> None:
    accounts = {case: seen(q, which[0])[which] for case, (q, which) in CASES.items()}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "cpu s", "allocated MB", "live MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for place in PLACES if turn % 2 else reversed(PLACES):
                sample = sampled(program, accounts, place)
                if turn:
                    table.writerow([turn, *place, f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", ""])
        for place in PLACES:                             # memory is looked at after each 64 kB, so this isn't timed
            table.writerow(["live", *place, "", "", "", f"{sampled(program, accounts, place, ('-G1', '-A64k', '-F0.01')).live:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(PLACES)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[Place, list[dict[str, str]]] = {}
    held: dict[Place, float] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            place = (row["case"], row["way"])
            if row["round"] == "live":
                held[place] = float(row["live MB"])
            else:
                timed.setdefault(place, []).append(row)

    def cell(place: Place) -> str:
        times = [1000 * float(row["elapsed s"]) for row in timed[place]]
        return f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in timed[place]):.1f}; {held[place]:.2f}"
    print("the start of the program is in each time; `the limit from the heights` shows it\nms: median (range); allocated MB; largest live MB")
    print("query | " + " | ".join((*WAYS.values(), "the limit from the heights", "the longest announcement")))
    for case in CASES:
        print(f"{case} | " + " | ".join(cell((case, way)) for way in (*WAYS, "q", "l")))


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca28b"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca28b", capture_output=True, text=True)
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca28b" / ".hpc")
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
