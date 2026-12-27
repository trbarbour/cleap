#!/usr/bin/env python3
"""Step CA27K: updates over a line that loses, repeats and reorders replies, compiled, compared, counted and measured
(doc/reports/REPORT-CA27K.md). Run by hand; the study's check covers agda/clients/CA27K and agda/test/refused/CA27K only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27k/run.py check'                 results and calls, against recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27k/run.py record'                the same, but write agda/ca27k/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27k/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, then the table
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27k/run.py memory'                live data, not timed
    python3 agda/ca27k/run.py table <raw.csv>                                            the table, from the raw samples

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures. The
expected results come from all pairs within the bounds and the price of each. The model's client keeps all rows, and knows
no count. Calls are counted by GHC (`-fhpc`) in a program of its own, built with -O0. Times come from GHC's runtime, which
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
RECORDED: Final = HERE / "ca27k" / "recorded.txt"
TIME_LIMIT: Final = 60.0
MEMORY_LIMIT: Final = "4g"
Pair = tuple[int, int]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27k: {message}")


sys.dont_write_bytecode = True


@dataclass(frozen=True)
class Query:
    p: int                      # the second coin is worth p + 2, the first 1
    t: int
    b: int
    c: int


@dataclass(frozen=True)
class Event:
    kind: int                   # 0 the reply to a request made from here, 1 a reply for that start, 2 one of another query
    start: int
    limit: int


Script = tuple[Event, ...]


@cache
def line(q: Query) -> tuple[tuple[int, Pair], ...]:
    """All payments with their prices, the most of the first coin first. One unit is paid for each number looked at above the
    one that is taken, and one more if that isn't 0."""
    pairs = ((q.t - (q.p + 2) * y, y) for y in range(q.c + 1))
    return tuple((q.b - x + (x > 0) + q.c - y + (y > 0), (x, y)) for x, y in pairs if 0 <= x <= q.b)


@cache
def answers(q: Query, fuel: int) -> tuple[Pair, ...]:
    return tuple(v for price, v in line(q) if price <= fuel)


def status(q: Query, fuel: int) -> str:
    return "exhausted" if q.b + q.c <= fuel else "cut"


@dataclass(frozen=True)
class Outcome:
    steps: tuple[tuple[str, tuple[Pair, ...]], ...]
    rows: tuple[Pair, ...]
    below: int
    status: str

    def mark(self) -> str:
        return f"{len(self.rows)} {self.below} {self.status}"


@cache
def client(rule: str, q: Query, script: Script) -> Outcome:
    """The specification: a reply counts if it is for this query, for a new limit, and leaves no hole. Then the client has
    all answers under that limit."""
    have: tuple[Pair, ...] = ()
    limits = [-1]
    steps: list[tuple[str, tuple[Pair, ...]]] = []
    for event in script:
        start = len(have) if event.kind == 0 else event.start
        verdict = ("other" if event.kind == 2 else "stale" if event.limit <= max(limits) else "gap" if start > len(have)
                   else "partly" if rule == "s" and start < len(have) else "taken")
        fresh: tuple[Pair, ...] = ()
        if verdict == "taken":
            whole = answers(q, event.limit)
            if whole[:len(have)] != have:
                fail(f"{q}: the answers under {event.limit} don't begin with those before")
            fresh, have = whole[len(have):], whole
            limits.append(event.limit)
        steps.append((verdict, fresh))
    return Outcome(tuple(steps), have, max(limits) + 1, status(q, max(limits)) if max(limits) >= 0 else "cut")


def text(q: Query, script: Script, task: str) -> str:
    return f"{task} {q.p} {q.t} {q.b} {q.c}" + "".join(f" {e.kind} {e.start} {e.limit}" for e in script)


def expected(q: Query, script: Script, task: str) -> str:
    rule, form = task
    if rule == "k":
        rows = max((answers(q, e.limit) for e in script), key=len, default=())
        return f"{len(rows)} {sum(y for _, y in rows)} 0 0 cut"
    got = client(rule, q, script)
    if form == "l":
        return "".join(f"{verdict} " + "".join(f"{x},{y} " for x, y in fresh) + ";" for verdict, fresh in got.steps) + got.mark()
    return f"{len(got.rows)} {sum(y for _, y in got.rows)} {got.mark()}"


# ---------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Programs:
    root: Path

    def build(self, name: str) -> None:
        flags = {"counting": ("--ghc-flag=-O0", "--ghc-flag=-fhpc"), "usual": ("--ghc-flag=-rtsopts",)}[name]
        copy = self.root / f"for-{name}"
        for part in ("src", "clients", "ca27k"):
            shutil.copytree(HERE / part, copy / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "recorded*"))
        done = subprocess.run(["agda", "--compile", f"--compile-dir={self.root / name}", *flags, "Main.agda"], cwd=copy / "ca27k", capture_output=True, text=True)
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
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.root / "for-counting" / "ca27k" / ".hpc" / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        wanted = [int(n) for box, n in zip(boxes, ticks[2].split(","), strict=True) if re.fullmatch(rf'TopLevelBox \["{function}_\d+"\]', box)]
        if len(wanted) != 1:
            fail(f"{module} has {len(wanted)} functions {function}")
        return wanted[0]


FOUR: Final = Query(0, 4, 4, 2)
THREE: Final = Query(1, 6, 6, 2)
QUERIES: Final = [Query(p, t, b, c) for p in range(3) for t in range(11) for b in (0, 2, 5, 9) for c in (0, 1, 3, 5)]


def every(q: Query) -> Iterator[tuple[Query, Script]]:
    """Every script of up to three replies: all starts up to one beyond the last answer, all limits up to one beyond the end."""
    starts, limits = range(len(line(q)) + 2), range(2, q.b + q.c + 2)
    one = [Event(0, 0, limit) for limit in limits] + [Event(1, start, limit) for start in starts for limit in limits] + [Event(2, 0, q.b + q.c)]
    for n in range(4):
        yield from ((q, script) for script in product(one, repeat=n))


def network(random: Random, q: Query) -> Script:
    """A right server sends each update once. The line loses, repeats and reorders. Now and then the client asks again."""
    limits = sorted(random.randrange(q.b + q.c + 3) for _ in range(random.randrange(1, 9)))
    sent = [Event(1, len(answers(q, before)) if before >= 0 else 0, limit) for before, limit in zip([-1, *limits], limits)]
    arrive = [(i + random.random() * 4, e) for i, e in enumerate(sent) for _ in range(random.choice((0, 1, 1, 1, 2, 3)))]
    arrive += [(random.random() * 9, Event(random.choice((0, 0, 2)), random.randrange(3), random.choice(limits))) for _ in range(random.randrange(3))]
    return tuple(e for _, e in sorted(arrive, key=lambda pair: pair[0]))


RANDOM: Final = [(q, network(Random(f"{i} {q}"), q)) for q in QUERIES for i in range(40)]
MALFORMED: Final = ("sl 0 4 4", "zl 0 4 4 2", "sz 0 4 4 2", "sl 0 4 4 2 1", "sl 0 4 4 2 1 1", "sl 0 4 4 2 3 1 1", "sl 0 4 4 2 0 1 1x", "s", "")

Fault = Callable[[Query, Script], tuple[tuple[Pair, ...], str]]


def careless(query: bool = True, limit: bool = True, start: bool = True) -> Fault:
    """A client that leaves out one of the three tests, or more, and appends what passes the others. The last status holds."""
    def play(q: Query, script: Script) -> tuple[tuple[Pair, ...], str]:
        have: tuple[Pair, ...] = ()
        best, state = -1, "cut"
        for e in script:
            asked = Query(q.p, q.t + 1, q.b, q.c) if e.kind == 2 else q
            first = len(have) if e.kind == 0 else e.start
            if (query and asked != q) or (limit and e.limit <= best) or (start and first != len(have)):
                continue
            have, best, state = have + answers(asked, e.limit)[first:], max(best, e.limit), status(asked, e.limit)
        return have, state
    return play


FAULTS: Final = {"without the test of the query": careless(query=False), "without the test of the start": careless(start=False),
                 "without the test of the limit": careless(limit=False)}


def compared(programs: Programs) -> list[str]:
    full = [*every(FOUR), *every(THREE)]
    scripts = [*full, *RANDOM]
    work = [(text(q, s, task), expected(q, s, task)) for q, s in scripts for task in ("sl", "tl")]
    work += [(text(q, s, task), expected(q, s, task)) for q, s in RANDOM for task in ("sv", "tv", "kv") if task != "kv" or all(e.kind == 1 and e.start == 0 for e in s)]
    work += [(text(JOBS[name][0], script, task), expected(JOBS[name][0], script, task)) for name in JOBS for task, script in JOBS[name][1].values()]
    work += [(request, "not a request") for request in MALFORMED]
    parts = [work[j::4] for j in range(4)]
    with ThreadPoolExecutor(4) as pool:
        for part, got in zip(parts, pool.map(lambda j: programs.printed("usual", [r for r, _ in parts[j]], programs.root / f"{j}.tix"), range(4)), strict=True):
            for (request, want), said in zip(part, got, strict=True):
                if said != want:
                    fail(f"'{request[:200]}' prints {said[:200]!r}; expected {want[:200]!r}")
    seen = {v: sum(any(verdict == v for verdict, _ in client("s", q, s).steps) for q, s in scripts) for v in ("taken", "other", "stale", "gap", "partly")}
    lines = [f"compared: {len(work)} requests; every script of up to three replies for two queries, {len(full)}, and {len(RANDOM)} random ones for {len(QUERIES)} queries, under both rules",
             "  scripts in which the strict rule says " + ", ".join(f"{v}: {n}" for v, n in seen.items()),
             f"  the two rules end differently for {sum(client('s', q, s).mark() != client('t', q, s).mark() for q, s in scripts)}"]
    for name, faulty in FAULTS.items():
        wrong = sum(faulty(q, s) != (client("s", q, s).rows, client("s", q, s).status) for q, s in scripts)
        rows = sum(faulty(q, s)[0] != client("s", q, s).rows for q, s in scripts)
        if not wrong:
            fail(f"the scripts don't notice: {name}")
        lines.append(f"  a faulty client, {name}: wrong for {wrong}, in the rows for {rows}")
    return lines


ENTERED: Final = {"spans": ("CA13D.Threshold", "d_affordable"), "rows": ("CA13D.General", "d_pays"), "passed": ("CA25M.Updates", "du_skip")}


def counted(programs: Programs) -> list[str]:
    """How many spans are computed, rows made and rows passed over. Each request is a process of its own."""
    def one(request: str, name: str) -> tuple[str, dict[str, int]]:
        tix = programs.root / f"{name.replace(' ', '-')}.tix"
        said = programs.printed("counting", [request], tix)
        counts = tix.read_text()
        return "\n".join(said), {e: programs.entered(counts, *where) for e, where in ENTERED.items()}

    lines = ["entered: spans computed / steps along their rows, with one at the end of each list / calls that pass over a row", "client | " + " | ".join(JOBS)]
    for way in WAYS:
        cells = []
        for name, (q, ways) in JOBS.items():
            task, script = ways[way]
            said, got = one(text(q, script, task), f"{name} {way}")
            if said != expected(q, script, task):
                fail(f"{name}, {way}: prints {said[:200]!r}")
            if way == WAYS[0] and (got["rows"] > len(client("t", q, script).rows) + len(script) or got["spans"] > len(script)):
                fail(f"{name}, {way}: too much work: {got}")
            cells.append(f"{got['spans']:,} / {got['rows']:,} / {got['passed']:,}")
        lines.append(f"{way} | " + " | ".join(cells))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Measuring

WAYS: Final = ["**labels, all arrive**", "labels, a bad line, one retry", "all answers each time, labels", "all answers each time, the client keeps them"]


def ways_for(q: Query, limits: list[int]) -> dict[str, tuple[str, Script]]:
    """The same limits, and the same rows at the end. The bad line loses every fifth update, brings each other one twice, and
    exchanges neighbours. Then the client asks once."""
    pushed = [Event(1, len(answers(q, before)) if before >= 0 else 0, limit) for before, limit in zip([-1, *limits], limits)]
    kept = [e for i, e in enumerate(pushed) if i % 5 != 4]
    bad = [e for i in range(0, len(kept), 2) for e in reversed(kept[i:i + 2]) for _ in range(2)]
    anew = tuple(Event(1, 0, limit) for limit in limits)
    return dict(zip(WAYS, (("tv", tuple(Event(0, 0, limit) for limit in limits)), ("tv", (*bad, Event(0, 0, limits[-1]))), ("tv", anew), ("kv", anew)), strict=True))


def job(half: int, updates: int) -> tuple[Query, dict[str, tuple[str, Script]]]:
    q = Query(0, 2 * half, 2 * half, half)
    return q, ways_for(q, [half + (i + 1) * (half + 2) // updates for i in range(updates)])


JOBS: Final = {"1,001 rows, 10 updates": job(1_000, 10), "20,001 rows, 100 updates": job(20_000, 100), "200,001 rows, 10 updates": job(200_000, 10)}


def often(name: str) -> int:
    """Requests that are quick are repeated within one process."""
    return 100 if name.startswith("1,") else 1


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
    print("rows in the replies that arrive\nclient | " + " | ".join(JOBS))
    for way in WAYS:
        print(f"{way} | " + " | ".join(f"{sent(name, way):,}" for name in JOBS))
    print(f"start of a process, ms: {spread([1000 * float(row['start s']) for rows in groups.values() for row in rows])}")


def sent(name: str, way: str) -> int:
    """By the model, not the program: a refused reply was sent too, but the program never makes its rows."""
    q, ways = JOBS[name]
    total = 0
    for i, e in enumerate(ways[way][1]):
        total += max(0, len(answers(q, e.limit)) - (len(client("t", q, ways[way][1][:i]).rows) if e.kind == 0 else e.start))
    return total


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
