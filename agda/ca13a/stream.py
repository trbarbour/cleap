#!/usr/bin/env python3
"""Step CA13A: answers that end with their status, against outcomes that carry it beside them (doc/reports/REPORT-CA13A.md).
Run by hand; the study's check covers agda/clients/CA13A and agda/test/refused/CA13A only. After `nix-shell agda/toolchain.nix --run`:

    'python3 agda/ca13a/stream.py check'                      the emitted joins, the output and the forced work, against an
                                                              account that shares no code with the study; 1 minute
    'python3 agda/ca13a/stream.py memory'                     peak live memory as the trees grow; 3 minutes
    'python3 agda/ca13a/stream.py census'                     which closures are alive, by GHC's heap census
    'python3 agda/ca13a/stream.py measure <rounds> <raw.csv>' the check, then the clock; 10 minutes with 7 rounds
    'python3 agda/ca13a/stream.py summary <raw.csv>'          the table of a recorded file; needs no toolchain

Needs `agda` of the study's pin on the PATH, and works on a copy. Run nothing else on the machine while it measures.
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
import time
from collections.abc import Callable, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
TIME_LIMIT: Final = 60              # seconds for one run
MEMORY_LIMIT: Final = "4g"          # heap of one run
ENGINES: Final[dict[str, str]] = {"s": "strict join", "p": "waiting join", "a": "stream, appended", "w": "stream, walked"}
RUNTIME: Final = "r"                # Kics.Runtime.search, beside the frozen reference
DEMANDS: Final[dict[str, str]] = {
    "f": "first answer", "c": "checksum, then status", "n": "checksum, never the status", "s": "status alone",
    "b": "status, then checksum", "t": "status by the waiting join, then checksum"}
SHAPES: Final[dict[str, str]] = {
    "F": "full", "E": "no answer", "l": "late", "L": "cut left", "C": "a cut before each answer", "r": "chain to the right",
    "b": "chain to the left", "t": "triangle", "u": "upTo"}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca13a: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. A tree is written from its description and walked from left to right, with a stack and no search code.
# All that a demand can do is to go a part of that way.

Name = tuple[object, ...]


@dataclass(frozen=True)
class Choice:
    name: Name
    left: Callable[[], "Node"]
    right: Callable[[], "Node"]


@dataclass(frozen=True)
class Answer:
    numbers: tuple[int, ...]


Node = Choice | Answer | None       # None: a failure


def bushy(d: int, a: int, s: Name) -> Node:
    return Answer((a,)) if d == 0 else Choice(s, lambda: bushy(d - 1, 2 * a, (*s, 0)), lambda: bushy(d - 1, 2 * a + 1, (*s, 1)))


def barren(d: int, s: Name) -> Node:
    return None if d == 0 else Choice(s, lambda: barren(d - 1, (*s, 0)), lambda: barren(d - 1, (*s, 1)))


def overrun(k: int, s: Name) -> Node:
    return Answer((0,)) if k == 0 else Choice(s, lambda: overrun(k - 1, (*s, 0)), lambda: None)


def holed(d: int, a: int, s: Name) -> Node:
    if d == 0:
        return Choice(s, lambda: Choice((*s, 0), lambda: None, lambda: None), lambda: Answer((a,)))
    return Choice(s, lambda: holed(d - 1, 2 * a, (*s, 0)), lambda: holed(d - 1, 2 * a + 1, (*s, 1)))


def chain(n: int, answer_left: bool) -> Node:
    if n == 0:
        return Answer((0,))
    here, rest = (lambda: Answer((n,))), (lambda: chain(n - 1, answer_left))
    return Choice(("chain", n), here, rest) if answer_left else Choice(("chain", n), rest, here)


def draw(m: int, whose: str, then: Callable[[int], Node], at: int = 0) -> Node:
    """`upTo m`: m, or a number up to m - 1. A draw that is made twice asks the same choices again."""
    return then(0) if m == 0 else Choice((whose, at), lambda: then(m), lambda: draw(m - 1, whose, then, at + 1))


def tree(shape: str, n: int) -> Node:
    match shape:
        case "F":
            return bushy(n + 1, 0, ())
        case "E":
            return barren(n + 1, ())
        case "l":
            return Choice((), lambda: barren(n, (0,)), lambda: Answer((1,)))
        case "L":
            return Choice((), lambda: overrun(n + 1, (0,)), lambda: bushy(n, 1, (1,)))
        case "C":
            return holed(n, 0, ())
        case "r" | "b":
            return chain(n, shape == "r")
        case "u":
            return draw(n, "x", lambda x: Answer((x,)))
        case "t":
            return draw(n, "x", lambda x: draw(n, "x", lambda bound: draw(bound, "y", lambda y: Answer((x, y)))))
    fail(f"no such tree: {shape}")


@dataclass(frozen=True)
class Step:
    path: str
    numbers: tuple[int, ...] | None     # of an answer
    cut: bool


@cache
def walk(shape: str, n: int, fuel: int, with_paths: bool) -> tuple[Step, ...]:
    found: list[Step] = []
    todo: list[tuple[Callable[[], Node], int, dict[Name, bool], str]] = [(lambda: tree(shape, n), fuel, {}, "")]
    while todo:
        make, left, past, path = todo.pop()
        node = make()
        if not isinstance(node, Choice):
            found.append(Step(path, node.numbers if node else None, False))
            continue
        decided = past.get(node.name)
        found.append(Step(path, None, decided is None and left == 0))
        to_left, to_right = (path + "L", path + "R") if with_paths else ("", "")
        if decided is not None:
            todo.append((node.right, left, past, to_right) if decided else (node.left, left, past, to_left))
        elif left:
            todo.append((node.right, left - 1, {**past, node.name: True}, to_right))
            todo.append((node.left, left - 1, {**past, node.name: False}, to_left))
    return tuple(found)


@dataclass(frozen=True)
class Request:
    demand: str
    k: int
    shape: str
    n: int
    fuel: int

    def text(self) -> str:
        return f"{self.demand} {self.k} {self.shape} {self.n} {self.fuel}"

    def tree(self) -> str:
        return f"{SHAPES[self.shape]} {self.n}, fuel {self.fuel}"


@cache
def printed(q: Request) -> str:
    steps = walk(q.shape, q.n, q.fuel, False)
    found = [s.numbers for s in steps if s.numbers is not None]
    status = "cut" if any(s.cut for s in steps) else "exhausted"
    checksum = 0
    for number in (x for answer in found for x in answer):
        checksum = (checksum * 31 + number + 1) % 1000003
    match q.demand:
        case "f":
            return "".join((str(a[0]) if len(a) == 1 else f"({a[0]},{a[1]})") + " " for a in found[:q.k]) + ".\n"
        case "c":
            return f"{checksum} {status}\n"
        case "n":
            return f"{checksum}\n"
        case "s":
            return f"{status}\n"
        case "b" | "t":
            return f"{status} {checksum}\n"
    fail(f"no such demand: {q.demand}")


def stops(q: Request, engine: str) -> tuple[int, int]:
    """How far along the walk the first piece of output goes, and all output."""
    steps = walk(q.shape, q.n, q.fuel, False)
    end = len(steps)
    first_cut = next((at + 1 for at, s in enumerate(steps) if s.cut), end)
    places = [at + 1 for at, s in enumerate(steps) if s.numbers is not None]
    nth = lambda k: 0 if k == 0 else places[k - 1] if k <= len(places) else end
    strict = engine == "s"
    match q.demand:
        case "f":
            first, last = nth(min(q.k, 1)), nth(q.k)
            return (end if first else 0, end if last else 0) if strict else (first, last)
        case "c" | "n":
            return end, end
        case "s" | "b":
            status = first_cut if engine == "p" else end        # only an outcome whose join waits has the status apart
            return status, status if q.demand == "s" else end
        case "t":
            return first_cut, end
    fail(f"no such demand: {q.demand}")


# ---------------------------------------------------------------------------------------------------------------------
# Building, and what the compilers made of the joins

def copy(root: Path) -> None:
    for part in ("src", "clients", "ca13a"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    shutil.copy(HERE / "cleap-agda.agda-lib", root)


def build(root: Path, main: str) -> Path:
    """All programs are built with the same settings. The dumps show what GHC finds out about demand, and change no code."""
    flags = ("-rtsopts", "-ddump-dmd-signatures", "-ddump-to-file")
    command = ["agda", "--compile", f"--compile-dir={root / main.lower()}", *(f"--ghc-flag={x}" for x in flags), f"{main}.agda"]
    done = subprocess.run(command, cwd=root / "ca13a", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{main} is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / main.lower() / main


def join_is(code: Path, module: str, name: str) -> Literal["strict", "waiting"]:
    """Agda takes the two outcomes apart at once, or leaves that for later. GHC says of each argument that it is always
    used (1) or perhaps not (L). They must agree."""
    body = re.search(rf"^du_{name}_\d+ v0 v1\n((?:  .*\n)+)", (code / f"{module}.hs").read_text(), re.M)
    signature = re.search(rf"\.du_{name}_\d+: <(.)[^>]*><(.)[^>]*>$", (code / f"{module}.dump-dmd-signatures").read_text(), re.M)
    if body is None or signature is None:
        fail(f"no {name} in the code of {module}")
    match re.findall(r"case coe (v[01]) of", body[1]), signature.groups():
        case ["v0", "v1"], ("1", "1"):
            return "strict"
        case [], ("L", "L"):
            return "waiting"
    fail(f"{module}.{name}: Agda's and GHC's accounts differ: {body[1]} {signature[0]}")


def check_emitted(program: Path) -> Literal["strict", "waiting"]:
    code = program.parent / "MAlonzo" / "Code"
    if join_is(code, "CA13A/Strict", "strictly") != "strict" or "join" in (code / "CA13A/Strict.hs").read_text():
        fail("the reference isn't strict, or uses the runtime's join")
    if join_is(code, "CA10C/Postponed", "postpone") != "waiting":
        fail("the join that should wait doesn't")
    if [m for m in ("CA13A/Agreement", "CA13A/Work", "CA13A/Controls", "Translated") if (code / f"{m}.hs").exists()] or (code / "Cubical").exists():
        fail("proofs are compiled into the program")
    if "Strict" in (code / "CA13A/Stream.hs").read_text() or re.search(r"\bseq\b", (code / "CA13A/Stream.hs").read_text()):
        fail("the stream forces something by itself")
    runtime = join_is(code, "Kics/Runtime", "join")
    print(f"emitted: the reference's join is strict, CA10C's waits, and the runtime's is {runtime}")
    return runtime


# ---------------------------------------------------------------------------------------------------------------------
# Forced work

def compare(program: Path, engine: str, q: Request, account: str, by_path: bool) -> None:
    done = subprocess.run([str(program)], input=f"{'P' if by_path else 'N'}{engine} {q.text()}\n", capture_output=True, text=True)
    lines = [line.split() for line in done.stderr.splitlines()]
    if done.returncode != 0 or len(lines) != 2:
        fail(f"'{engine} {q.text()}' fails: {done.stderr[-500:]}")
    if done.stdout != printed(q):
        fail(f"'{engine} {q.text()}' prints {done.stdout[:200]!r}; expected {printed(q)[:200]!r}")
    first, last = stops(q, account)
    counts = [int(line[0]) for line in lines]
    if counts != [first, last - first]:
        fail(f"'{engine} {q.text()}' enters {counts} nodes before and after its first output ends; expected {[first, last - first]}")
    if by_path:
        paths = ["/" + s.path for s in walk(q.shape, q.n, q.fuel, True)]
        # The driver keeps the root's label once and every longer one, in the order of the visits.
        if [x for line in lines for x in line[1:]] != paths[:last]:
            fail(f"'{engine} {q.text()}' enters the nodes in another order")


def check(program: Path, runtime: Literal["strict", "waiting"]) -> None:
    account = {**{e: e for e in ENGINES}, RUNTIME: "s" if runtime == "strict" else "p"}
    small = [(shape, n, fuel) for shape in SHAPES for n in range(4) for fuel in range(n + 4)]
    asked = [("f", 0), ("f", 1), ("f", 2), ("f", 5), ("c", 0), ("n", 0), ("s", 0), ("b", 0)]
    jobs = [(e, Request(d, k, *case), True) for case in small for d, k in asked for e in account]
    # `t` looks at the tree twice, and a node that has been entered once isn't entered again: its order isn't the walk's.
    jobs += [(e, Request("t", 0, *case), False) for case in small for e in account]
    jobs += [(e, q, False) for q in requests() for e in ENGINES]
    for e, q, by_path in jobs:
        printed(q), stops(q, account[e]), walk(q.shape, q.n, q.fuel, by_path)
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda job: compare(program, job[0], job[1], account[job[0]], job[2]), jobs))
    print(f"work: {len(jobs)} runs printed what was expected, and entered the nodes that were expected before and after the first output")


# ---------------------------------------------------------------------------------------------------------------------
# One run, seen from outside and by GHC's runtime

@dataclass(frozen=True)
class Sample:
    elapsed: float          # ms
    cpu: float              # ms, user and system
    collecting: float       # ms of cpu in the collector
    allocated: float        # MB over the whole run
    copied: float           # MB that the collector moved
    collections: int
    major: int
    live: float             # MB, the most that a major collection found in use: a lower bound
    held: float             # MB, the most that the runtime had from the system
    resident: float         # MB, the most of the program that was in memory at once, by the kernel


FIELDS: Final = ("elapsed ms", "cpu ms", "gc cpu ms", "allocated MB", "copied MB", "collections", "major", "live MB", "held MB", "resident MB")
# One generation, a small nursery, and no larger one when much is alive (REPORT-CA11I): every collection sees all live data.
OFTEN: Final = ("-G1", "-A64k", "-F0.01")


@dataclass(frozen=True)
class Timed:
    """The program, and the launcher that starts it. Linux counts what was resident in the process that calls exec with the program
    (REPORT-CA11I), and this script holds hundreds of MB once `check` has run. CA11I's launcher is small, and says how much it had."""
    program: Path
    launcher: Path


def launched(root: Path, program: Path) -> Timed:
    subprocess.run(["cc", "-O2", "-Wall", "-Wextra", "-Werror", "-o", root / "launch", HERE / "ca11i" / "launch.c"], check=True)
    return Timed(program, root / "launch")


def run(timed: Timed, line: str, want: str, options: Sequence[str] = ()) -> Sample | None:
    """None when a limit stops the run. A run that ends must print what is wanted."""
    with tempfile.TemporaryDirectory() as name:
        given, output, numbers, report = (Path(name) / part for part in ("in", "out", "rts", "report"))
        given.write_text(line + "\n")
        command = [timed.launcher, "fork", str(TIME_LIMIT), report, "0", "free",
                   timed.program, "+RTS", f"-M{MEMORY_LIMIT}", f"-t{numbers}", "--machine-readable", *options, "-RTS"]
        with given.open() as source, output.open("w") as target:
            subprocess.run(command, stdin=source, stdout=target, stderr=subprocess.DEVNULL, cwd=name, check=True)
        kernel = dict(x.split("=", 1) for x in report.read_text().splitlines())
        match kernel["outcome"], int(kernel["code"]):
            case ("exit", 0):
                pass
            case ("timeout", _) | ("exit", 251):        # 251: GHC's runtime, when the heap is at its limit
                return None
            case how:
                fail(f"'{line}' ends with {how}")
        if output.read_text() != want:
            fail(f"'{line}' prints {output.read_text()[:200]!r}; expected {want[:200]!r}")
        rts = {key: float(value) for key, value in re.findall(r'"([^"]+)", "([^"]+)"', numbers.read_text().split("\n", 1)[1])}
    if int(kernel["maxrss_kib"]) <= int(kernel["launcher_peak_kib"]):
        fail(f"'{line}': the resident memory may be the launcher's: {kernel}")
    return Sample(int(kernel["elapsed_ns"]) / 1e6, (int(kernel["user_us"]) + int(kernel["system_us"])) / 1e3, 1000 * rts["GC_cpu_seconds"],
                  rts["allocated_bytes"] / 1e6, rts["copied_bytes"] / 1e6, int(rts["num_GCs"]), int(rts["major_gcs"]), rts["max_live_bytes"] / 1e6,
                  rts["max_mem_in_use_bytes"] / 1e6, int(kernel["maxrss_kib"]) * 1024 / 1e6)


def requests() -> list[Request]:
    trees = [("F", 17, 18), ("L", 17, 18), ("C", 16, 17), ("l", 17, 18), ("r", 4000, 4000), ("b", 4000, 4000), ("t", 128, 129), ("t", 128, 64), ("u", 600, 600)]
    return [Request(d, 1 if d == "f" else 0, *t) for t in trees for d in DEMANDS]


def measure(timed: Timed, rounds: int, raw: Path) -> None:
    pairs = [(q, e) for q in requests() for e in ENGINES] + [(q, RUNTIME) for q in requests() if q.demand == "c"]
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    stopped: set[tuple[Request, str]] = set()
    with raw.open("w", newline="") as file:
        file.write(f"# {time.strftime('%Y-%m-%d %H:%M', time.gmtime())} UTC; {model}, {os.cpu_count()} processors, {platform.system()} {platform.release()}; "
                   f"limits {TIME_LIMIT} s, heap {MEMORY_LIMIT}; round 0 is a warm-up\n")
        rows = csv.writer(file, lineterminator="\n")
        rows.writerow(["round", "engine", "demand", "k", "tree", "n", "fuel", *FIELDS])
        for turn in range(rounds + 1):
            # Engines of one request run one after another. Which comes first, and the direction, change from round to round.
            order = sorted(pairs, key=lambda x: (requests_at[x[0]], ("spawr".index(x[1]) + turn) % 5))
            for q, engine in order if turn % 2 else reversed(order):
                if (q, engine) in stopped:
                    continue
                sample = run(timed, f"{engine} {q.text()}", printed(q))
                if sample is None:
                    stopped.add((q, engine))
                rows.writerow([turn, engine, *vars(q).values(), *(["stopped"] if sample is None else [f"{x:.3f}" if isinstance(x, float) else x for x in vars(sample).values()])])
            print(f"round {turn} of {rounds}", file=sys.stderr, flush=True)


requests_at: Final[dict[Request, int]] = {q: at for at, q in enumerate(requests())}


def summary(raw: Path) -> None:
    taken: dict[tuple[Request, str], dict[int, list[str]]] = {}
    lines = raw.read_text().splitlines()
    print(lines[0].removeprefix("# "))
    for turn, engine, demand, k, shape, n, fuel, *numbers in csv.reader(lines[2:]):
        taken.setdefault((Request(demand, int(k), shape, int(n), int(fuel)), engine), {})[int(turn)] = numbers
    rounds = max(max(t) for t in taken.values())
    print(f"medians of {rounds} rounds, with the range of the time; for the memory alive, `memory` looks closer")
    print("tree | demand | engine | elapsed ms | gc cpu ms | allocated MB | copied MB | collections, major | held MB | resident MB | most live MB seen")
    for (q, engine), by_round in sorted(taken.items(), key=lambda x: (requests_at.get(x[0][0], 999), "sprawl".index(x[0][1]))):
        name = ENGINES.get(engine, "the runtime")
        if any(x[0] == "stopped" for x in by_round.values()):
            print(f"{q.tree()} | {DEMANDS[q.demand]} | {name} | stopped by a limit")
            continue
        if sorted(by_round) != list(range(rounds + 1)):
            fail(f"rounds are missing for '{engine} {q.text()}'")
        column = [[float(by_round[turn][at]) for turn in range(1, rounds + 1)] for at in range(len(FIELDS))]
        mid = [statistics.median(c) for c in column]
        print(f"{q.tree()} | {DEMANDS[q.demand]} | {name} | {mid[0]:.1f} ({min(column[0]):.1f}-{max(column[0]):.1f}) | {mid[2]:.1f} | {mid[3]:.1f} | {mid[4]:.1f} | "
              f"{mid[5]:.0f}, {mid[6]:.0f} | {mid[8]:.1f} | {mid[9]:.1f} | {mid[7]:.2f}")


GROWING: Final = (("F", (11, 13, 15, 17), 1), ("C", (11, 13, 15), 1), ("r", (1000, 2000, 4000), 0), ("b", (500, 1000, 2000), 0), ("u", (150, 300, 600), 0))


def memory(timed: Timed) -> None:
    demands = "cnbt"
    print("Peak live MB, from one run each that collects after every 64 KB: a lower bound")
    print("tree | engine | " + " | ".join(DEMANDS[d] for d in demands))
    for shape, sizes, extra in GROWING:
        for n in sizes:
            for engine, name in ENGINES.items():
                seen = []
                for d in demands:
                    q = Request(d, 0, shape, n, n + extra)
                    sample = run(timed, f"{engine} {q.text()}", printed(q), OFTEN)
                    seen.append("stopped" if sample is None else f"{sample.live:.3f}")
                print(f"{q.tree()} | {name} | " + " | ".join(seen), flush=True)


def census(program: Path) -> None:
    """GHC's census by kind of closure, needing no other build. The one with the most alive is shown."""
    for line in ("p c 0 F 15 16", "p n 0 F 15 16", "w c 0 F 15 16", "a c 0 F 15 16", "w b 0 F 15 16", "w t 0 F 15 16", "p c 0 C 13 14", "w c 0 C 13 14", "p c 0 b 1000 1000", "w c 0 b 1000 1000", "w s 0 t 64 65", "p s 0 t 64 65", "w c 0 t 64 65"):
        with tempfile.TemporaryDirectory() as name:
            command = [str(program), "+RTS", "-hT", "-i0.001", "-A64k", "-G1", "-F0.01", f"-po{name}/x", "-RTS"]
            subprocess.run(command, input=line + "\n", text=True, capture_output=True, check=True, cwd=name)
            samples = re.findall(r"BEGIN_SAMPLE [\d.]+\n(.*?)END_SAMPLE", (Path(name) / "x.hp").read_text(), re.S)
        rows = [sorted(((int(size), kind) for kind, size in (x.rsplit("\t", 1) for x in sample.splitlines())), reverse=True) for sample in samples]
        best = max(rows, key=lambda r: sum(size for size, _ in r), default=[])
        print(f"{line} | {len(rows)} looks, {sum(size for size, _ in best) / 1e6:.3f} MB | " + "; ".join(f"{kind} {size / 1e6:.3f}" for size, kind in best[:6]))


def main() -> None:
    match sys.argv[1:]:
        case ["summary", file]:
            return summary(Path(file))
        case ["check" | "memory" | "census"]:
            pass
        case ["measure", number, _] if number.isdigit() and int(number) >= 5:
            pass
        case _:
            fail("give `check`, `memory`, `census`, `measure <rounds, at least 5> <raw.csv>` or `summary <raw.csv>`")
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        copy(root)
        main = build(root, "Main")
        runtime = check_emitted(main)
        timed = launched(root, main)
        match sys.argv[1]:
            case "memory":
                memory(timed)
            case "census":
                census(main)
            case mode:
                check(build(root, "Marked"), runtime)
                if mode == "measure":
                    measure(timed, int(sys.argv[2]), Path(sys.argv[3]).resolve())


if __name__ == "__main__":
    main()
