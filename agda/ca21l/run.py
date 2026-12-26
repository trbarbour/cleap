#!/usr/bin/env python3
"""Step CA21L: the keys of a guard gathered with an index, compiled, compared, counted and measured (doc/reports/REPORT-CA21L.md).
Run by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca21l/run.py check'                 outputs and counts, against the records
    nix-shell agda/toolchain.nix --run 'python3 agda/ca21l/run.py record'                the same, but write the records
    nix-shell agda/toolchain.nix --run 'python3 agda/ca21l/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then live megabytes
    python3 agda/ca21l/run.py table <raw.csv>                                            the summary, from the raw samples

Everything runs on a copy. How often a function was entered is GHC's own count (`-fhpc`), as in step CA19H. The times are of a
build without it. `recorded.txt` must be met: it has the outputs' check and the work of this step's own code and of the landed
list. `observed.txt` has the work of whole requests to CA19F, which later repairs may change. It is written down and not demanded.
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
RECORDED: Final = HERE / "ca21l" / "recorded.txt"
OBSERVED: Final = HERE / "ca21l" / "observed.txt"
MALFORMED: Final = ("cia 1 1 1 1 1", "cia 1 1 1 1 1 1 1", "yia 1 1 1 1 1 1", "cya 1 1 1 1 1 1", "ciy 1 1 1 1 1 1", "kya 0 0 1 1 1 0", "kiy 0 0 1 1 1 0", "ci")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca21l: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
counting: Final = landed("ca19h")                        # GHC's counters
timing: Final = landed("ca11h")                          # how a program is run and measured
pruning: Final = counting.pruning                        # step CA18B's account of the pruned search
ENOUGH: Final[int] = counting.ENOUGH
Key = tuple[bool, ...]


# ---------------------------------------------------------------------------------------------------------------------
# Keys: what must be kept, and the work of finding it

def kept(met: list[Key]) -> list[Key]:
    """Each once, at the place where it is met last."""
    return list(reversed(dict.fromkeys(reversed(met))))


@dataclass(frozen=True)
class Gathering:
    compared: int                                        # comparisons of two keys, along the list
    found: int                                           # steps in the index to look for a key
    inserted: int                                        # and to put one in


def gathering(met: list[Key]) -> Gathering:
    done: list[Key] = []
    inside: dict[Key, int] = {}                          # the places of the index: every beginning of a kept key, and of how many
    made: dict[Key, int] = {}                            # for how many of them that place is made; a place is made when it is looked at
    compared = found = 0
    for key in reversed(met):
        there = key in done
        compared += done.index(key) + 1 if there else len(done)
        depth = 0
        while key[:depth] in inside and depth < len(key):
            depth += 1
        found += depth + 1
        made |= {key[:n]: inside[key[:n]] for n in range(depth + 1) if key[:n] in inside}
        if not there:
            done.insert(0, key)
            inside |= {key[:n]: inside.get(key[:n], 0) + 1 for n in range(len(key) + 1)}
    return Gathering(compared, found, sum(made.values()))


def binary(width: int, n: int) -> Key:
    return tuple(bool(n >> bit & 1) for bit in range(width))


@dataclass(frozen=True)
class Keys:
    """A list of keys alone."""
    turns: bool                                          # all once, then all again; or each as often as it comes, side by side
    short: bool                                          # ten bits and a common end; or like the generator's, each two bits longer
    different: int
    times: int

    def text(self, way: str, demand: str, rounds: int) -> str:
        return f"k{way}{demand} {int(self.turns)} {int(self.short)} {self.different} {self.times} {rounds} 0"

    def met(self, rnd: int) -> list[Key]:
        keys = [binary(10, n) + binary(20, rnd) if self.short else (False, True) * n + (False,) + binary(20, rnd) for n in range(self.different)]
        return keys * self.times if self.turns else [key for key in keys for _ in range(self.times)]

    def listed(self, way: str, rnd: int) -> list[Key]:
        return self.met(rnd) if way == "z" else kept(self.met(rnd))

    def summed(self, way: str, rounds: int) -> str:
        return str(sum(place * (len(key) + sum(key)) for rnd in range(rounds) for place, key in enumerate(self.listed(way, rnd), 1)))

    def shown(self, way: str, rnd: int) -> str:
        return "".join("".join("01"[bit] for bit in key) + " " for key in self.listed(way, rnd))

    def name(self) -> str:
        return f"{self.different} {'short' if self.short else 'long'}, {f'{self.times} times each, ' + ('in turn' if self.turns else 'side by side') if self.times > 1 else 'all different'}"


# ---------------------------------------------------------------------------------------------------------------------
# Whole queries

WAYS: Final = {"l": "CA19F's quick", "i": "quick, indexed keys", "n": "CA19F, settled", "g": "list", "m": "indexed keys",
               "h": "solver's index", "x": "both indexes"}
SETTLED: Final = "ngmhx"
OWN: Final = "gmhx"                                      # these four don't run CA15E's search


@dataclass(frozen=True)
class Query:
    name: str
    t: int
    u: int
    b: int
    c: int
    budget: int
    fuel: int

    def text(self, way: str, demand: str) -> str:
        return f"{self.name}{way}{demand} {self.t} {self.u} {self.b} {self.c} {self.budget} {self.fuel}"


@dataclass(frozen=True)
class Seen:
    found: tuple[tuple[int, int], ...]
    status: str
    told: str
    keys: tuple[Key, ...]                                # as they are met

    def printed(self, way: str, demand: str) -> str:
        said, listed = self.status if way in SETTLED else self.told, "".join(f" ({x},{y})" for x, y in self.found)
        match demand:
            case "a":
                return listed
            case "s":
                return said
            case "b":
                return f"{listed} {said}"
            case "v":
                return f"{len(self.found)} {sum(x + y for x, y in self.found)} {said}"
        fail(f"no demand {demand}")


def below(supply: Key, x: pruning.Number) -> pruning.Number:
    """`upTo x`, where `x` is itself drawn: the choices of `x` come first."""
    match x:
        case pruning.Numeral(value):
            return pruning.up_to(supply, value)
        case pruning.Choice(key, off, on):
            return pruning.Choice(key, below(supply, off), below(supply, on))
    fail("not a number of `upTo`")


def plus(x: pruning.Number, y: pruning.Number) -> pruning.Number:
    match x:
        case pruning.Numeral(value):
            return pruning.More(value, y)
        case pruning.Choice(key, off, on):
            return pruning.Choice(key, plus(off, y), plus(on, y))
    fail("not a number of `upTo`")


def weighed(x: pruning.Number, whole: pruning.Number) -> pruning.Number:
    """`weigh a (a + 1)`: two for each unit of the second argument, one more, and then `a`, which is read again."""
    match x:
        case pruning.Numeral(value):
            return pruning.More(2 * (value + 1) + 1, whole)
        case pruning.Choice(key, off, on):
            return pruning.Choice(key, weighed(off, whole), weighed(on, whole))
    fail("not a number of `upTo`")


FIRST: Final[Key] = (False, False)                        # the supplies of a query's draws, in order, as the generator nests them
SECOND: Final[Key] = (False, False, True)
THIRD: Final[Key] = (False, False, True, True)


def guard_of(q: Query) -> pruning.Guard:
    draw, Var, Plus, Up = pruning.up_to, pruning.Var, pruning.Plus, pruning.Up
    x = draw(FIRST, q.b)
    if q.name == "d":
        y = weighed(x, x)
        return pruning.Guard(Plus(Var(3), Var(2)), q.t, (*map(pruning.Numeral, (q.b, q.t)), x, y), (x, y))
    if q.name == "b":
        y, z = below(SECOND, x), draw(THIRD, q.c)
        total = Plus(Plus(Var(3), Up(Plus(Var(4), Var(4)))), Plus(Var(5), Plus(Var(5), Var(5))))
        return pruning.Guard(total, q.t, (*map(pruning.Numeral, (q.b, q.t, q.c)), x, y, z), (plus(x, y), z))
    if q.name == "c":
        y = draw(SECOND, q.c)
        return pruning.Guard(Plus(Var(3), Plus(Var(4), Var(4))), q.t, (*map(pruning.Numeral, (q.t, q.b, q.c)), x, y), (x, y))
    w, y = draw(SECOND, q.u), draw(THIRD, q.c)
    return pruning.Guard(Plus(Var(4), Plus(Var(6), Var(6))), q.t, (*map(pruning.Numeral, (q.t, q.u, q.b, q.c)), x, w, y), (x, y))


def seen(q: Query) -> Seen:
    guard = guard_of(q)
    met = tuple(k for a in guard.env for k in pruning.keys(a))
    solver = pruning.Solver(tuple(kept(list(met))), q.budget)
    whole, short = pruning.go(guard, q.fuel, None), pruning.go(guard, q.fuel, solver)
    told = pruning.told(solver, short)
    if whole.found != short.found or told not in (None, whole.cut):
        fail(f"{q}: the account disagrees with itself")
    return Seen(tuple(whole.found), pruning.status(whole.cut), "not-known" if told is None else pruning.status(told), met)


def grid() -> Iterator[Query]:
    for budget in (0, 1, ENOUGH):
        for b in range(4):
            for c in range(3):
                for fuel in range(b + c + 2):
                    for t in range(b + 2 * c + 2):
                        yield Query("c", t, 0, b, c, budget, fuel)
        for u in range(3):
            for t in range(8):
                for fuel in range(6 + u):
                    yield Query("w", t, u, 2, 2, budget, fuel)
        for b in range(3):
            for t in range(3 * b + 5):
                for fuel in range(2 * b + 3):
                    yield Query("b", t, 0, b, 1, budget, fuel)
        for b in range(5):
            for t in range(4 * b + 5):
                for fuel in range(b + 2):
                    yield Query("d", t, 0, b, 0, budget, fuel)


def compared(program: counting.Program) -> Iterator[str]:
    tix = program.path.parent / "grid.tix"
    queries = list(grid())
    pairs = [(q.text(way, demand), x.printed(way, demand)) for q in queries for x in [seen(q)] for way in WAYS for demand in "asbv"]
    lists = [Keys(turns, short, n, times) for turns in (False, True) for short in (False, True) for n in range(7) for times in range(4)]
    of_lists = [(k.text(way, "a", rnd), k.shown(way, rnd)) for k in lists for way in "liz" for rnd in (0, 5)]
    of_lists += [(k.text(way, "v", rounds), k.summed(way, rounds)) for k in lists for way in "liz" for rounds in range(4)]
    for (request, want), got in zip(pairs + of_lists, program.ask([request for request, _ in pairs + of_lists], tix), strict=True):
        if got != want:
            fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), tix) if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    first = sum(list(dict.fromkeys(k.met(0))) != kept(k.met(0)) for k in lists)
    if first:
        fail("these lists should have their first and last places in the same order")
    yield f"compared: {len(queries)} queries, {len(pairs)} requests; {len(lists)} kinds of lists, {len(of_lists)} requests; {len(MALFORMED)} malformed requests refused"
    yield f"queries where the first places would give another order: {sum(list(dict.fromkeys(m)) != kept(list(m)) for m in (seen(q).keys for q in queries))}"


# ---------------------------------------------------------------------------------------------------------------------
# Counts

COUNTED: Final = {"compared": ("CA18B.Hints", "among"), "bits": ("Kics.Runtime", "sameID"), "found": ("CA19G.Index", "find"), "inserted": ("CA19G.Index", "insert")}
LISTS: Final = [Keys(turns, False, n, times) for n, times, turns in (
    (1, 1, False), (4, 1, False), (16, 1, False), (64, 1, False), (256, 1, False), (16, 16, False), (16, 16, True), (64, 4, False), (64, 4, True), (1, 256, False))]
LISTS_SHORT: Final = [Keys(turns, True, n, times) for n, times, turns in ((16, 1, False), (256, 1, False), (16, 16, False), (16, 16, True))]
CASES: Final = {
    "different keys": Query("c", 40, 0, 40, 20, ENOUGH, 60), "small, different": Query("c", 4, 0, 4, 2, ENOUGH, 6),
    "small, repeated": Query("d", 11, 0, 4, 0, ENOUGH, 4), "repeated, refuted at once": Query("d", 164, 0, 40, 0, ENOUGH, 40),
    "repeated": Query("d", 83, 0, 40, 0, ENOUGH, 40), "draw below a draw": Query("b", 30, 0, 12, 12, ENOUGH, 40)}


def entered(program: counting.Program, counts: str, module: str, function: str) -> int:
    """`Program.entered` of step CA19H, also for a function without erased arguments, which Agda names `d_`."""
    name = f"MAlonzo.Code.{module}"
    boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (program.mixes / f"{name}.mix").read_text())
    ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
    if not ticks or int(ticks[1]) != len(boxes):
        fail(f"the counts of {module} can't be read")
    found = {box: int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["du?_{function}_\d+"\]', box)}
    # With both names, the one with the erased arguments only passes on to the other.
    working = [n for box, n in found.items() if '"du_' in box] or list(found.values())
    if len(working) != 1:
        fail(f"{module} has {len(working)} functions {function}")
    return working[0]


def work(program: counting.Program, request: str, want: str) -> dict[str, int]:
    counts = program.path.parent / f"{request.replace(' ', '-')}.tix"
    if (got := program.ask([request], counts)[0]) != want:
        fail(f"{request}: the program prints {got[:300]!r}; expected {want[:300]!r}")
    text = counts.read_text()
    return {what: entered(program, text, *place) for what, place in COUNTED.items()}


def counted(program: counting.Program) -> tuple[list[str], list[str]]:
    accounts = {case: seen(q) for case, q in CASES.items()}
    jobs = [(k.text(way, "a", 1), k.shown(way, 1)) for k in LISTS + LISTS_SHORT for way in "li"]
    jobs += [(CASES[case].text(way, "a"), accounts[case].printed(way, "a")) for case in CASES for way in WAYS]
    with ThreadPoolExecutor(4) as pool:                  # each process has counts of its own
        done = {request: found for (request, _), found in zip(jobs, pool.map(lambda job: work(program, *job), jobs), strict=True)}
    must = ["the keys alone: met, kept; along the list: comparisons of keys, bits of keys compared; with the index: steps to look, steps to put in, as far as they are needed"]
    for k in LISTS + LISTS_SHORT:
        want, listed, indexed = gathering(k.met(1)), done[k.text("l", "a", 1)], done[k.text("i", "a", 1)]
        if (listed["compared"], listed["found"], listed["inserted"]) != (want.compared, 0, 0):
            fail(f"{k.name()}: along the list {listed}; expected {want}")
        if (indexed["compared"], indexed["bits"], indexed["found"], indexed["inserted"]) != (0, 0, want.found, want.inserted):
            fail(f"{k.name()}: with the index {indexed}; expected {want}")
        must.append(f"{k.name()} | {len(k.met(1))} | {len(kept(k.met(1)))} | {listed['compared']} | {listed['bits']} | {indexed['found']} | {indexed['inserted']}")
    must += ["a whole request for the answers, with the index or without: comparisons of keys / bits of keys compared / steps to look / steps to put in", " | ".join(["query", "keys met, kept", *(WAYS[way] for way in OWN)])]
    noted = ["a whole request to CA19F for the answers: comparisons of keys / bits of keys compared / steps to look / steps to put in", " | ".join(["query", "keys met, kept", *(WAYS[way] for way in "lin")])]
    for case, account in accounts.items():
        keys = gathering(list(account.keys))
        works = {way: done[CASES[case].text(way, "a")] for way in WAYS}
        if works["x"]["compared"] or works["g"]["found"] or works["g"]["inserted"] or works["m"]["inserted"] != keys.inserted:
            fail(f"{case}: {works}; expected {keys}")
        if works["m"]["found"] != keys.found or works["g"]["compared"] - works["m"]["compared"] != keys.compared:
            fail(f"{case}: gathering takes {works}; expected {keys}")
        for lines, ways in ((must, OWN), (noted, "lin")):
            lines.append(f"{case} | {len(account.keys)}, {len(kept(list(account.keys)))} | " + " | ".join(" / ".join(str(works[way][what]) for what in COUNTED) for way in ways))
    return must, noted


# ---------------------------------------------------------------------------------------------------------------------
# Times

TIMED_LISTS: Final = {Keys(turns, short, n, times): rounds for short in (False, True) for n, times, turns, rounds in (
    (1, 1, False, 100_000), (2, 1, False, 50_000), (4, 1, False, 25_000), (8, 1, False, 10_000), (16, 1, False, 4_000), (64, 1, False, 400), (256, 1, False, 40),
    (1, 8, False, 25_000), (4, 4, False, 10_000), (4, 4, True, 10_000), (16, 16, False, 1_000), (16, 16, True, 1_000))}
Job = tuple[str, str, str, str]                          # what, way, request, output


def jobs_of() -> list[Job]:
    lists = [(k.name(), way, k.text(way, "v", rounds), k.summed(way, rounds)) for k, rounds in TIMED_LISTS.items() for way in "zli"]
    return lists + [(case, way, q.text(way, "a"), x.printed(way, "a")) for case, q in CASES.items() for x in [seen(q)] for way in WAYS]


def measure(program: Path, samples: int, raw: Path) -> None:
    jobs = jobs_of()
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "what", "way", "elapsed s", "cpu s", "allocated MB", "live MB"])
        for turn in range(samples + 2):                  # first a warm-up, and last the live memory, which isn't timed
            for what, way, request, want in jobs if turn % 2 else reversed(jobs):
                last = turn == samples + 1
                sample = timing.run(program, request, ("-G1", "-A64k", "-F0.01") if last else ())
                if sample is None or sample.output != want + "\n":
                    fail(f"{request}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
                if turn:
                    table.writerow(["live" if last else turn, what, way, *(("", "", "") if last else (f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}")),
                                    f"{sample.live:.3f}" if last else ""])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(jobs)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[tuple[str, str], list[dict[str, str]]] = {}
    live: dict[tuple[str, str], float] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            if row["round"] == "live":
                live[row["what"], row["way"]] = float(row["live MB"])
            else:
                timed.setdefault((row["what"], row["way"]), []).append(row)

    def cell(what: str, way: str, each: float, unit: int) -> str:
        times = [unit * float(row["elapsed s"]) / each for row in timed[what, way]]
        return f"{statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}); {statistics.median(float(row['allocated MB']) for row in timed[what, way]):.1f}; {live[what, way]:.2f}"
    print("microseconds for one list, with everything around it: median (range); allocated MB and live MB of the whole run")
    print("keys | rounds | no gathering | CA19F's list | with the index")
    for k, rounds in TIMED_LISTS.items():
        print(f"{k.name()} | {rounds} | " + " | ".join(cell(k.name(), way, rounds, 1_000_000) for way in "zli"))
    print("ms for a whole request for the answers: median (range); allocated MB; live MB")
    print("query | " + " | ".join(WAYS.values()))
    for case in CASES:
        print(f"{case} | " + " | ".join(cell(case, way, 1, 1000) for way in WAYS))


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca21l"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca21l", capture_output=True, text=True)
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
                program = counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca21l" / ".hpc")
                same = list(compared(program))
                must, noted = counted(program)
            recorded, observed = "\n".join([*same, *must]) + "\n", "\n".join(noted) + "\n"
            print(recorded + observed, end="")
            if command == "record":
                RECORDED.write_text(recorded)
                OBSERVED.write_text(observed)
            elif recorded != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
            elif observed != OBSERVED.read_text():
                print(f"not what {OBSERVED.name} says; that is no failure")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
