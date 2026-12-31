#!/usr/bin/env python3
"""Step CA37A: a cheaper selection of names and guard, compiled (doc/reports/REPORT-CA37A.md). Run by hand; the study's
check covers agda/clients/CA37A and agda/test/refused/CA37A.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37a/run.py check'                 the replies, against tables, and the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37a/run.py record'                the same, but write agda/ca37a/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37a/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37a/run.py live'                  the most live data of one run each
    python3 agda/ca37a/run.py table <raw.csv>                                            the summary, from the raw samples

The requests are explained in agda/clients/CA37A/Program.agda. The model here lists the triples (x, y, z). It decides what names can say by
trying all answers by depth, as bit sets, and has no tree, no keys and no solver.
"""
import csv
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Sequence
from functools import cache
from itertools import product
from pathlib import Path
from random import Random
from typing import Final, NamedTuple, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca37a" / "recorded.txt"
LIMIT, HEAP = 120, "-M4g"                                # seconds and bytes of one run
WAYS: Final = {"t": "target only", "d": "exclusion when decided", "s": "exclusion when known"}


class Query(NamedTuple):
    b: int
    t: int
    c: int
    said: tuple[tuple[int, int, int], ...]               # kind and two values, as in Program.agda


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37a: {message}")


def run(program: Path, lines: Sequence[str]) -> list[str]:
    try:
        done = subprocess.run([program, "+RTS", HEAP, "-RTS"], input="".join(f"{line}\n" for line in lines), capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        fail(f"{lines[0]!r} isn't done after {LIMIT} s")
    if done.returncode:
        fail(f"{lines[0]!r}: {done.stderr[-300:]}")
    return done.stdout.split("\n")[:-1]


def request(way: str, q: Query, budget: int, fuel: int) -> str:
    said = [*q.said, *[(0, 0, 0)] * (4 - len(q.said))]
    return " ".join(map(str, (way, q.b, q.t, q.c, budget, fuel, *(n for one in said for n in one))))


# ---------------------------------------------------------------------------------------------------------------------
# The model

def holds(one: tuple[int, int, int], x: int, y: int) -> bool:
    kind, u, v = one
    match kind:
        case 1: return x == u
        case 2: return x != u
        case 3: return y == u
        case 4: return y != u
        case 5: return y == max(x - u, 0)
        case 6: return y == 0 or x != y + u
        case 7: return (x, y) != (u, v)
    raise ValueError(kind)


Said = tuple[tuple[int, int, int], ...]


def mask(b: int, said: Said) -> int:
    """The pairs that the statements leave"""
    return sum(1 << (x * (x + 1) // 2 + y) for x in range(b + 1) for y in range(x + 1) if all(holds(a, x, y) for a in said))


def left(top: int, answers: Sequence[str]) -> list[int]:
    """What answers by depth leave of a draw: '?' open, 'n' no, 'y' yes"""
    got: list[int] = []
    for depth in range(top):
        if answers[depth] != "n":
            got.append(top - depth)
        if answers[depth] == "y":
            return got
    return [*got, 0]


@cache
def nameable(b: int) -> frozenset[int]:
    """What answers can say about x up to b and y up to x"""
    return frozenset(sum(1 << (x * (x + 1) // 2 + y) for x in left(b, f) for y in left(x, d)) for f in product("?ny", repeat=b) for d in product("?ny", repeat=b))


def ways_to_say(q: Query) -> tuple[bool, bool]:
    """With names or the first exclusion as the guard; with names or any exclusion as the guard"""
    names = nameable(q.b)
    if mask(q.b, q.said) in names:
        return True, True
    guards = [i for i, a in enumerate(q.said) if a[0] == 7]
    first = bool(guards) and mask(q.b, q.said[:guards[0]] + q.said[guards[0] + 1:]) in names
    return first, any(mask(q.b, tuple(a for a in q.said if a != q.said[i])) in names for i in guards)


def rows(q: Query) -> list[str]:
    return [f"({x + y},{z})" for x in range(q.b, -1, -1) for y in range(x, -1, -1) for z in range(q.c, -1, -1)
            if x + 2 * y + 1 + 3 * z == q.t and all(holds(a, x, y) for a in q.said)]


def in_order(some: Sequence[str], all_of_them: Sequence[str]) -> bool:
    rest = iter(all_of_them)
    return all(row in rest for row in some)


# ---------------------------------------------------------------------------------------------------------------------
# The replies

CASES: Final[dict[str, Callable[[int], Said]]] = {
    "not (8, 5)": lambda b: ((7, 8, 5),),
    "the last pair excluded": lambda b: ((7, b, b),),
    "three exclusions, the third selected": lambda b: ((7, 9, 9), (7, 8, 5), (2, 9, 0)),
    "four exclusions, none works": lambda b: ((7, 1, 0), (7, 4, 2), (7, b // 2, 1), (7, b, b)),
    "x is 1 and x is 2, and two exclusions": lambda b: ((1, 1, 0), (1, 2, 0), (7, 1, 1), (7, 2, 2)),
}
BOUNDS: Final = (10, 20, 30, 40)
LARGE: Final = (80, 160)                                 # for the new selection only
KINDS: Final = "lmtdsTDS"
BUDGETS: Final = (0, 1, 2, 5, 20, 1000)
FUEL: Final = 1000


def report(program: Path) -> str:
    r = Random(36)
    asked: list[str] = []
    todo: list[tuple[Query, int]] = []
    for _ in range(3000):
        b = r.randint(0, 4)
        said = []
        for _ in range(r.randint(0, 4)):
            u = r.randint(0, b)
            kind = r.choice((1, 2, 3, 4, 5, 6, 7, 7, 7, 7, 7, 7))
            said.append((kind, u, r.randint(0, u) if kind == 7 else 0))
        q, fuel = Query(b, r.randint(0, 16), r.randint(0, 3), tuple(said)), 0
        fuel = r.randint(0, 2 * b + q.c + 2)
        todo.append((q, fuel))
        asked += [request(way, q, r.choice(BUDGETS), fuel) for way in KINDS]
    replies = run(program, asked)
    size = len(KINDS)
    count = {"names": 0, "guard": 0, "none": 0, "cut": 0}
    for i, (q, fuel) in enumerate(todo):
        old, new, *now = (reply.strip() for reply in replies[size * i:size * (i + 1)])
        _, some = ways_to_say(q)
        line = asked[size * i]
        if old != new:
            fail(f"{line}: the old selection says {old!r}, the new one {new!r}")
        if len(set(now)) != 1:
            fail(f"{line}: the replies differ, {now}")
        if (now[0] != "unsupported") != some or (new != "none") != some:
            fail(f"{line}: supported or not? {new!r} {now[0]!r}, the model says {some}")
        count[new.split()[0]] += 1
        if some:
            ended, *got = now[0].split(" ")
            count["cut"] += ended == "c"
            want = rows(q)
            if ended == "e" and got != want or ended == "c" and (fuel >= 2 * q.b + q.c or not in_order(got, want)):
                fail(f"{line} gives {now[0]!r}, all rows are {want}")
    malformed = ["l", "l 1 2 3", request("x", Query(1, 1, 1, ()), 1, 1), request("m", Query(1, 1, 1, ((8, 1, 1),)), 1, 1), request("m", Query(1, 1, 1, ((1, 1, 1),)), 1, 1)]
    if run(program, malformed) != ["not a request"] * 5:
        fail("a malformed request is answered")
    out = ["3,000 requests with up to four statements, x up to 4",
           "  the old and the new selection print the same names, guard and answers",
           f"  names {count['names']:,}, a guard {count['guard']:,}, unsupported {count['none']:,}, as the model says",
           f"  the six callers give one reply, {count['cut']:,} of them incomplete; rows and order as the model says",
           "5 malformed requests refused", "",
           "x up to 20: the selection, and how many candidates after CA35B's plan are tried and need their table read"]
    for name, said in CASES.items():
        q = Query(20, 0, 0, said(20))
        old, new, tried = run(program, [request(way, q, 0, FUEL) for way in "lmc"])
        if old != new:
            fail(f"{name}: {old!r}, {new!r}")
        out.append(f"  {name}: {' '.join(new.split()[:3 if new[0] == 'g' else 1])}; {tried}")
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------------------------------------------------------------
# Time and space

Job = tuple[str, str, int]
SHORT: Final = Query(2, 4, 80, ((7, 2, 1), (7, 1, 1)))
LONG: Final = Query(30, 91, 0, ((7, 30, 30),))


def jobs(program: Path) -> dict[Job, tuple[str, str]]:
    """The line of a process, and what it should print"""
    found: dict[Job, tuple[str, str]] = {("nothing", "-", 0): ("", "")}
    for name, said in CASES.items():
        for b in BOUNDS + LARGE:
            line = request("m", Query(b, 0, 0, said(b)), 0, FUEL)
            want = run(program, [line])[0]
            found[name, "new selection", b] = line, want
            if b in BOUNDS:
                found[name, "old selection", b] = "l" + line[1:], want
    for name, q in {"few branches, a long z": SHORT, "forced by the target": LONG}.items():
        reply = " ".join(["e", *rows(q)])
        for way, title in {"d": "whole request, old", "D": "whole request, new"}.items():
            found[name, title, q.b] = request(way, q, 1000, FUEL), reply
    total = sum(len(rows(LONG._replace(t=t))) for t in range(LONG.t + 1))
    for way, title in {"n": "one selection for 92 targets, old", "p": "one selection for 92 targets, new"}.items():
        found["forced by the target", title, LONG.b] = request(way, LONG, 1000, FUEL), str(total)
    return found


def once(program: Path, line: str, want: str, *flags: str) -> tuple[float, dict[str, str]]:
    start = time.perf_counter()
    done = subprocess.run([program, "+RTS", HEAP, *flags, "-t", "--machine-readable", "-RTS"], input=line + "\n" if line else "", capture_output=True, text=True, timeout=LIMIT)
    spent = time.perf_counter() - start
    if done.returncode or done.stdout.strip() != want:
        fail(f"{line!r}: {done.stdout[:200]!r} {done.stderr[-300:]}")
    return spent, dict(re.findall(r'"([^"]+)", "([^"]*)"', done.stderr))


def measure(program: Path, rounds: int, raw: Path) -> None:
    todo = jobs(program)
    with raw.open("w", newline="") as file:
        out = csv.writer(file, lineterminator="\n")
        out.writerow(["round", "case", "way", "x up to", "ms", "bytes"])
        for turn in range(rounds + 1):                   # the first one is a warm-up
            for job, (line, want) in Random(turn).sample(list(todo.items()), len(todo)):
                spent, told = once(program, line, want)
                if turn:
                    out.writerow([turn, *job, f"{spent * 1000:.3f}", told["bytes allocated"]])


def table(raw: Path) -> None:
    samples: dict[tuple[str, str, str], list[tuple[float, int]]] = {}
    with raw.open(newline="") as file:
        for row in csv.DictReader(file):
            samples.setdefault((row["case"], row["way"], row["x up to"]), []).append((float(row["ms"]), int(row["bytes"])))
    print("ms for a process, the start included: median (range); allocated MB")
    for (name, way, b), got in sorted(samples.items(), key=lambda e: (e[0][0], e[0][1], int(e[0][2]))):
        ms = [a for a, _ in got]
        print(f"{name} | {way} | {b} | {statistics.median(ms):.1f} ({min(ms):.1f} to {max(ms):.1f}); {got[0][1] / 1e6:.1f}")


def live(program: Path) -> None:
    print("most live kB that a collection saw, one process each, -A64k -G1")
    for (name, way, b), (line, want) in jobs(program).items():
        print(f"{name} | {way} | {b} | {int(once(program, line, want, '-A64k', '-G1')[1]['max_bytes_used']) // 1000}")


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca37a"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "ca37a", capture_output=True, text=True)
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
            print("ca37a: ok")
        else:
            fail(f"what is {way!r}?")


if __name__ == "__main__":
    main(*sys.argv[1:])
