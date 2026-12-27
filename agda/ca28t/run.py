#!/usr/bin/env python3
"""Step CA28T: insertions over a line that loses, repeats and reorders them, compiled, compared, counted and measured
(doc/reports/REPORT-CA28T.md). Run by hand; the study's check covers agda/clients/CA28T and agda/test/refused/CA28T only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28t/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28t/run.py record'                the same, but write agda/ca28t/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28t/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28t/run.py memory'                live data, not timed
    python3 agda/ca28t/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected results come from all pairs within the bounds and the price of each. The model's client keeps all rows and takes
over whole lists. It never inserts a block. Calls are counted by GHC (`-fhpc`) in a program of its own, built with -O0. Times come from GHC's runtime, which
tells the program's own time and that of collections apart from the start of the process.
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
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from itertools import product
from pathlib import Path
from random import Random
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca28t" / "recorded.txt"
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"
Pair = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28t: {message}")


sys.dont_write_bytecode = True


@dataclass(frozen=True)
class Query:
    t: int                      # x + y = t, x up to b, y up to c
    b: int
    c: int


@dataclass(frozen=True)
class Event:
    kind: int                   # 0 the answer to a request made from here, 1 a patch, 2 one of another query, 3 a forged one
    base: int                   # 0 no rows, 1 those with a 0, 2 all
    limit: int


Script = tuple[Event, ...]
NAMES: Final = ("none", "ends", "whole")


@cache
def line(q: Query) -> tuple[tuple[int, Pair], ...]:
    """All solutions with their prices, the greatest x first. One unit is paid for each number looked at above the one that
    is taken, and one more if that isn't 0."""
    pairs = ((x, q.t - x) for x in range(min(q.b, q.t), -1, -1))
    return tuple((q.b - x + (x > 0) + q.c - y + (y > 0), (x, y)) for x, y in pairs if y <= q.c)


@cache
def answers(q: Query, fuel: int) -> tuple[Pair, ...]:
    return tuple(v for price, v in line(q) if price <= fuel)


def status(q: Query, fuel: int) -> str:
    return "exhausted" if q.b + q.c <= fuel else "cut"


def name(q: Query, fuel: int) -> int:
    """Which slice a fuel pays for. A row costs b + c + 2 - t, one unit less for each 0."""
    left = fuel - (q.b + q.c - q.t)
    return 2 * (left >= 0) if q.t == 0 else min(2, max(0, left))


@dataclass(frozen=True)
class Outcome:
    steps: tuple[tuple[str, tuple[Pair, ...]], ...]
    rows: tuple[Pair, ...]
    slice: int
    below: int
    status: str

    def held(self) -> str:
        return f"{NAMES[self.slice]} {self.below} {self.status}"


@cache
def client(q: Query, script: Script) -> Outcome:
    """The specification: a patch counts if it is for this query and a new limit, and leads to the slice that is here or
    starts from it. Then the client has all answers under that limit."""
    have, here, best, steps = (), 0, -1, []
    for e in script:
        base, new = here if e.kind == 0 else e.base, name(q, e.limit)
        verdict = ("other" if e.kind == 2 else "stale" if e.limit <= best else "no-rows" if new == here else "taken" if base == here
                   else "gap" if base > here else "overtaken")
        if verdict in ("no-rows", "taken"):
            if verdict == "no-rows" and answers(q, e.limit) != have:
                fail(f"{q}: one name for two lists")
            have, here, best = answers(q, e.limit), new, e.limit
        steps.append((verdict, have))
    return Outcome(tuple(steps), have, here, best + 1, status(q, best) if best >= 0 else "cut")


def text(q: Query, script: Script, task: str) -> str:
    return f"{task} {q.t} {q.b} {q.c}" + "".join(f" {e.kind} {e.base} {e.limit}" for e in script)


def expected(q: Query, script: Script, task: str) -> str:
    if task == "a":
        rows = max((answers(q, e.limit) for e in script), key=len, default=())
        return f"{len(rows)} {sum(y for _, y in rows)} none 0 cut"
    got = client(q, tuple(e for e in script if e.kind != 3) if task == "c" else script)
    if task == "l":
        return "".join(f"{verdict} " + "".join(f"{x},{y} " for x, y in rows) + ";" for verdict, rows in got.steps) + got.held()
    return f"{len(got.rows)} {sum(y for _, y in got.rows)} {got.held()}"


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca28t"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca28t", capture_output=True, text=True)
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
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca28t" / ".hpc" / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


TWO_ENDS: Final = Query(3, 4, 4)
ONE_END: Final = Query(3, 4, 1)
QUERIES: Final = [Query(t, b, c) for t in range(10) for b in (0, 1, 3, 6, 9) for c in (0, 1, 3, 6, 9)]


def every(q: Query) -> Iterator[tuple[Query, Script]]:
    """Every script of up to three messages: all three bases, and all limits from the last without rows to the end."""
    limits = range(q.b + q.c - q.t, q.b + q.c + 1)
    one = [Event(0, 0, limit) for limit in limits] + [Event(1, base, limit) for base in range(3) for limit in limits] + [Event(2, 0, q.b + q.c)]
    for n in range(4):
        yield from ((q, script) for script in product(one, repeat=n))


def network(random: Random, q: Query, forge: bool = False) -> Script:
    """A right server sends each change once. The line loses, repeats and reorders. Now and then the client asks again."""
    low = max(0, q.b + q.c - q.t)
    limits = sorted(random.choice((low, low + 1, low + 2, random.randrange(q.b + q.c + 3))) for _ in range(random.randrange(1, 7)))
    sent = [Event(1, name(q, before) if before >= 0 else 0, limit) for before, limit in zip([-1, *limits], limits)]
    arrive = [(i + random.random() * 4, e) for i, e in enumerate(sent) for _ in range(random.choice((0, 1, 1, 1, 2, 3)))]
    arrive += [(random.random() * 7, Event(random.choice((0, 0, 1, 2)), random.randrange(3), random.choice(limits))) for _ in range(random.randrange(3))]
    if forge:
        arrive += [(random.random() * 7, Event(3, random.randrange(3), random.choice(limits))) for _ in range(random.randrange(1, 3))]
    return tuple(e for _, e in sorted(arrive, key=lambda pair: pair[0]))


RANDOM: Final = [(q, network(Random(f"{i} {q}"), q)) for q in QUERIES for i in range(40)]
FORGED: Final = [(q, network(Random(f"forged {i} {q}"), q, True)) for q in QUERIES for i in range(20)]
MALFORMED: Final = ("l 3 4", "z 3 4 4", "l 3 4 4 1", "l 3 4 4 1 1", "l 3 4 4 4 1 1", "l 3 4 4 1 3 1", "l 3 4 4 0 1 1x", "l", "")

Fault = Callable[[Query, Script], tuple[tuple[Pair, ...], str]]


def block(old: tuple[Pair, ...], new: tuple[Pair, ...]) -> tuple[int, tuple[Pair, ...]]:
    """What has to be inserted, and after how many rows"""
    if len(new) <= len(old):
        return 0, ()
    place = next((i for i, (v, w) in enumerate(zip(old, new)) if v != w), len(old))
    return place, new[place:place + len(new) - len(old)]


def careless(query: bool = True, limit: bool = True, base: bool = True) -> Fault:
    """A client that leaves out one of the tests and inserts what passes the others. The last status holds."""
    def play(q: Query, script: Script) -> tuple[tuple[Pair, ...], str]:
        have: tuple[Pair, ...] = ()
        here, best, state = 0, -1, "cut"
        for e in script:
            asked = Query(q.t + 1, q.b, q.c) if e.kind == 2 else q
            start, new = here if e.kind == 0 else e.base, name(asked, e.limit)
            if (query and asked != q) or (limit and e.limit <= best) or (base and here not in (start, new)):
                continue
            if new != here:
                full = {0: (), 1: tuple(v for v in answers(asked, asked.b + asked.c) if 0 in v), 2: answers(asked, asked.b + asked.c)}
                place, rows = block(full[start], full[new])
                have = have[:place] + rows + have[place:]
            here, best, state = new, max(best, e.limit), status(asked, e.limit)
        return have, state
    return play


def appending(q: Query, script: Script) -> tuple[tuple[Pair, ...], str]:
    """The rule of step CA27K: all rows are sent, and the client passes over as many as it has."""
    have, best = (), -1
    for e in script:
        if e.kind != 2 and e.limit > best:
            have, best = have + answers(q, e.limit)[len(have):], e.limit
    return have, status(q, best) if best >= 0 else "cut"


FAULTS: Final[dict[str, Fault]] = {"without the test of the query": careless(query=False), "without the test of the base": careless(base=False),
                                   "without the test of the limit": careless(limit=False), "which passes over as many rows as it has and appends the rest": appending}


def tries() -> str:
    """A client asks for the last limit from where it stands. Up to two other messages arrive before the answer. If that is
    refused, it asks once more."""
    first = second = 0
    for q in (TWO_ENDS, ONE_END):
        limits = range(q.b + q.c - q.t, q.b + q.c + 1)
        one = [Event(1, base, limit) for base in range(3) for limit in limits]
        between = [script for n in range(3) for script in product(one, repeat=n)]
        starts = {client(q, s).slice: s for s in between}
        for goal in limits:
            for begin in starts.values():
                for us in between:
                    after = (*begin, *us, Event(1, client(q, begin).slice, goal))
                    if client(q, after).below > goal:
                        first += 1
                        continue
                    for vs in between:
                        if client(q, (*after, *vs, Event(1, client(q, after).slice, goal))).below <= goal:
                            fail("two tries aren't enough")
                    second += 1
    return f"  asking for a limit with up to two messages in between: enough at once in {first} cases, and with a second try in the other {second}, whatever comes in between again"


def compared(programs: Programs) -> list[str]:
    full = [*every(TWO_ENDS), *every(ONE_END)]
    scripts = [*full, *RANDOM]
    work = [(text(q, s, "l"), expected(q, s, "l")) for q, s in scripts]
    work += [(text(q, s, task), expected(q, s, task)) for q, s in RANDOM for task in "vca" if task != "a" or all(e.kind == 1 and e.base == 0 for e in s)]
    work += [(text(q, s, "c"), expected(q, s, "c")) for q, s in FORGED]
    work += [(text(JOBS[name][0], script, task), expected(JOBS[name][0], script, task)) for name in JOBS for task, script in JOBS[name][1].values()]
    work += [(request, "not a request") for request in MALFORMED]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [r for r, _ in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (request, want), said in zip(part, got, strict=True):
                if said != want:
                    fail(f"'{request[:200]}' prints {said[:200]!r}; expected {want[:200]!r}")
    seen = {v: sum(any(verdict == v for verdict, _ in client(q, s).steps) for q, s in scripts) for v in ("taken", "no-rows", "other", "stale", "gap", "overtaken")}
    lines = [f"compared: {len(work)} requests; every script of up to three messages for two queries, {len(full)}, {len(RANDOM)} random ones for {len(QUERIES)} queries, and {len(FORGED)} with forged rows",
             "  scripts in which the client says " + ", ".join(f"{v}: {n}" for v, n in seen.items()), tries()]
    for name_, faulty in FAULTS.items():
        wrong = sum(faulty(q, s) != (client(q, s).rows, client(q, s).status) for q, s in scripts)
        rows = sum(faulty(q, s)[0] != client(q, s).rows for q, s in scripts)
        if not wrong:
            fail(f"the scripts don't notice: {name_}")
        lines.append(f"  a faulty client, {name_}: wrong for {wrong}, in the rows for {rows}")
    return lines


ENTERED: Final = {"slices": ("CA24H.Even", "d_paid"), "whole": ("CA24H.Even", "d_down"), "middle": ("CA27L.Insert", "d_steps"), "compared": ("CA28T.Accept", "d_same'45'rows")}


def counted(programs: Programs) -> list[str]:
    """How many slices are looked up, rows made and rows compared. Each request is a process of its own."""
    def one(request: str, name: str) -> tuple[str, dict[str, int]]:
        tix = programs.root / f"{name.replace(' ', '-')}.tix"
        said = programs.printed("counting", [request], tix)
        counts = tix.read_text()
        return "\n".join(said), {e: programs.entered(counts, *where) for e, where in ENTERED.items()}

    lines = ["entered: slices looked up / rows of whole lines made / steps along a middle, with one at its end / rows compared", "client | " + " | ".join(JOBS)]
    for way in WAYS:
        cells = []
        for name, (q, ways) in JOBS.items():
            task, script = ways[way]
            said, got = one(text(q, script, task), f"{name} {way}")
            if said != expected(q, script, task):
                fail(f"{name}, {way}: prints {said[:200]!r}")
            if way == WAYS[0] and (got["whole"] or got["middle"] > len(client(q, script).rows) or got["slices"] > len(script)):
                fail(f"{name}, {way}: too much work: {got}")
            cells.append(" / ".join(f"{n:,}" for n in got.values()))
        lines.append(f"{way} | " + " | ".join(cells))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

WAYS: Final = ["**patches, all arrive**", "patches, a bad line, one more request", "patches, each one vouched for", "all rows each time, the client keeps them"]


def job(half: int) -> tuple[Query, dict[str, tuple[str, Script]]]:
    """x + y = t with all pairs allowed, and ten limits: before the first row, at the ends, at the middle, and up to the end of
    the search. The bad line loses every fifth patch, brings each other one twice, and exchanges neighbours."""
    q = Query(half, half, half)
    limits = [half // 2, half, half + 1, half + 2, *(half + half * i // 6 for i in range(1, 7))]
    pushed = tuple(Event(1, name(q, before) if before >= 0 else 0, limit) for before, limit in zip([-1, *limits], limits))
    kept = [e for i, e in enumerate(pushed) if i % 5 != 4]
    bad = tuple(e for i in range(0, len(kept), 2) for e in reversed(kept[i:i + 2]) for _ in range(2))
    anew = tuple(Event(1, 0, limit) for limit in limits)
    return q, dict(zip(WAYS, (("v", pushed), ("v", (*bad, Event(0, 0, limits[-1]))), ("c", pushed), ("a", anew)), strict=True))


JOBS: Final = {"2,001 rows": job(2_000), "20,001 rows": job(20_000), "200,001 rows": job(200_000)}


def often(name: str) -> int:
    """Requests that are quick are repeated within one process."""
    return 100 if name.startswith("2,") else 1


def run(program: Path, name: str, way: str, times: int, *options: str) -> dict[str, float]:
    """What GHC's runtime says of one process, after its output was compared."""
    q, ways = JOBS[name]
    task, script = ways[way]
    request, want = text(q, script, task), expected(q, script, task)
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
    work = [(name, way) for name in JOBS for way in WAYS]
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
        print(f"{title}\nclient | " + " | ".join(JOBS))
        for way in WAYS:
            print(f"{way} | " + " | ".join(spread([scale * sum(float(row[c]) for c in columns) / int(row["often in one process"]) for row in groups[name, way]]) for name in JOBS))
    print(f"start of a process, ms: {spread([1000 * float(row['start s']) for rows in groups.values() for row in rows])}")


def memory(program: Path) -> None:
    """The most that a collection found in use, for one request. Every collection is a full one: after each 256 kB of
    allocation."""
    print("live MB, the most that a collection found\nclient | " + " | ".join(JOBS))
    for way in WAYS:
        print(f"{way} | " + " | ".join(f"{run(program, name, way, 1, '-G1', '-A256k')['max_live_bytes'] / 1e6:.2f}" for name in JOBS))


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
