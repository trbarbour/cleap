#!/usr/bin/env python3
"""Step CA36B: the guarded query with a solver of its own, compiled (doc/reports/REPORT-CA36B.md). Run by hand; the study's
check covers agda/clients/CA36B and agda/test/refused/CA36B.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36b/run.py check'                 the replies, against tables, and the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36b/run.py record'                the same, but write agda/ca36b/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36b/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36b/run.py live'                  the most live data of one run each
    python3 agda/ca36b/run.py table <raw.csv>                                            the summary, from the raw samples

The requests are explained in agda/clients/CA36B/Program.agda. The model here lists the triples (x, y, z) and counts the questions on the
way to each. It has no tree, no keys and no solver.
"""
import csv
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections.abc import Sequence
from pathlib import Path
from random import Random
from typing import Final, NamedTuple, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca36b" / "recorded.txt"
LIMIT, HEAP = 120, "-M4g"                                # seconds and bytes of one run
WAYS: Final = {"o": "ordinary", "p": "CA35Q's caller", "t": "target only", "d": "exclusion when decided", "s": "exclusion when known"}


class Query(NamedTuple):
    b: int
    t: int
    c: int
    u: int
    v: int


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36b: {message}")


def run(program: Path, lines: Sequence[str]) -> list[str]:
    try:
        done = subprocess.run([program, "+RTS", HEAP, "-RTS"], input="".join(f"{line}\n" for line in lines), capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        fail(f"{lines[0]!r} isn't done after {LIMIT} s")
    if done.returncode:
        fail(f"{lines[0]!r}: {done.stderr[-300:]}")
    return done.stdout.split("\n")[:-1]


def request(way: str, q: Query, budget: int, fuel: int) -> str:
    return f"{way} {q.b} {q.t} {q.c} {q.u} {q.v} {budget} {fuel}"


# ---------------------------------------------------------------------------------------------------------------------
# The model

def draw(top: int) -> list[tuple[int, int]]:
    """The values from the top down, with the questions that lead to each"""
    return [(top - i, i + 1) for i in range(top)] + [(0, top)]


def expected(q: Query, fuel: int) -> str:
    rows, cut = "", False
    for x, i in draw(q.b):
        for y, j in draw(x):
            for z, k in draw(q.c):
                if i + j + k > fuel:
                    cut = True
                elif x + 2 * y + 1 + 3 * z == q.t and (x, y) != (q.u, q.v):
                    rows += f" ({x + y},{z})"
    return ("c" if cut else "e") + rows


# ---------------------------------------------------------------------------------------------------------------------
# The replies

CASES: Final = {"one branch among many": Query(20, 40, 20, 8, 5), "few branches, a long z": Query(2, 4, 80, 1, 1), "forced by the target": Query(30, 91, 0, 30, 30)}
BUDGETS: Final = (0, 1, 2, 5, 20, 1000)
FUEL: Final = 1000


def report(program: Path) -> str:
    r = Random(36)
    asked: list[str] = []
    want: list[str] = []
    cut = 0
    for _ in range(3000):
        b = r.randint(0, 5)
        u = r.randint(0, b + 1)
        q = Query(b, r.randint(0, 20), r.randint(0, 4), u, r.randint(0, u))
        fuel = r.randint(0, 2 * b + q.c + 2)
        reply = expected(q, fuel)
        cut += reply[0] == "c"
        for way in WAYS:
            asked.append(request(way, q, r.choice(BUDGETS), fuel))
            want.append(reply)
    for line, got, reply in zip(asked, run(program, asked), want, strict=True):
        if got.strip() != reply:
            fail(f"{line} gives {got!r}, not {reply!r}")
    malformed = ["o", "o 1 2 3", "x 1 1 1 1 1 1 1", "o 1 1 1 1 1 1 1 1", "o 1 1 1 1 1 1 a"]
    if run(program, malformed) != ["not a request"] * 5:
        fail("a malformed request is answered")
    lines = [f"3,000 requests in five ways, {cut:,} of them with too little fuel: rows, order and status as the model says", "5 malformed requests refused", "",
             "nodes touched; exclusion asked, forced, and the share that falls back; branches that the solver refuted"]
    for name, q in CASES.items():
        nodes = int(run(program, [request("n", q, 0, FUEL)])[0])
        lines += ["", f"{name}: x up to {q.b}, target {q.t}, z up to {q.c}, not ({q.u}, {q.v}); the ordinary search touches {nodes:,}"]
        for budget in BUDGETS:
            before = nodes
            for way in "tds":
                got = [int(n) for n in run(program, [request(way.upper(), q, budget, FUEL)])[0].split()]
                if got[0] > before:
                    fail(f"{name}, {budget}, {way} touches more nodes")
                before = got[0]
                back = "" if way == "t" else f"; {got[1]:,}, {got[2]}, {100 * (got[1] - got[2]) / got[1]:.1f}%"
                lines.append(f"  budget {budget}, {WAYS[way]}: {got[0]:,}{back}; {got[3]:,}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------------------------------------------------
# Time and space

Job = tuple[str, str, int]


def jobs() -> dict[Job, tuple[str, str]]:
    """The line of a process, and what it should print"""
    found: dict[Job, tuple[str, str]] = {("nothing", "-", 0): ("", "")}
    for name, q in CASES.items():
        reply = expected(q, FUEL)
        for way in WAYS:
            for budget in (0,) if way in "op" else (0, 5, 1000):
                found[name, WAYS[way], budget] = request(way, q, budget, FUEL), reply
    return found


def once(program: Path, line: str, want: str, *flags: str) -> tuple[float, dict[str, str]]:
    start = time.perf_counter()
    done = subprocess.run([program, "+RTS", HEAP, *flags, "-t", "--machine-readable", "-RTS"], input=line + "\n" if line else "", capture_output=True, text=True, timeout=LIMIT)
    spent = time.perf_counter() - start
    if done.returncode or done.stdout.strip() != want:
        fail(f"{line!r}: {done.stdout[:200]!r} {done.stderr[-300:]}")
    return spent, dict(re.findall(r'"([^"]+)", "([^"]*)"', done.stderr))


def measure(program: Path, rounds: int, raw: Path) -> None:
    todo = jobs()
    with raw.open("w", newline="") as file:
        out = csv.writer(file, lineterminator="\n")
        out.writerow(["round", "case", "way", "budget", "ms", "bytes"])
        for turn in range(rounds + 1):                   # the first one is a warm-up
            for job, (line, want) in Random(turn).sample(list(todo.items()), len(todo)):
                spent, told = once(program, line, want)
                if turn:
                    out.writerow([turn, *job, f"{spent * 1000:.3f}", told["bytes allocated"]])


def table(raw: Path) -> None:
    samples: dict[tuple[str, str, str], list[tuple[float, int]]] = {}
    with raw.open(newline="") as file:
        for row in csv.DictReader(file):
            samples.setdefault((row["case"], row["way"], row["budget"]), []).append((float(row["ms"]), int(row["bytes"])))
    print("ms for a process, the start included: median (range); allocated MB")
    for name, way, budget in jobs():
        got = samples[name, way, str(budget)]
        ms = [a for a, _ in got]
        print(f"{name} | {way} | {budget} | {statistics.median(ms):.1f} ({min(ms):.1f} to {max(ms):.1f}); {got[0][1] / 1e6:.1f}")


def live(program: Path) -> None:
    print("most live kB that a collection saw, one process each, -A64k -G1")
    for (name, way, budget), (line, want) in jobs().items():
        print(f"{name} | {way} | {budget} | {int(once(program, line, want, '-A64k', '-G1')[1]['max_bytes_used']) // 1000}")


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca36b"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "ca36b", capture_output=True, text=True)
    if done.returncode:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return root / "out" / "Main"


def main(way: str, *rest: str) -> None:
    if way == "table":
        return table(Path(rest[0]))
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name))
        if way == "measure":
            measure(program, int(rest[0]), Path(rest[1]).resolve())
        elif way == "live":
            live(program)
        elif way == "record":
            RECORDED.write_text(report(program))
        elif way == "check":
            if report(program) != RECORDED.read_text():
                fail("not the recorded text")
            print("ca36b: ok")
        else:
            fail(f"what is {way!r}?")


if __name__ == "__main__":
    main(*sys.argv[1:])
