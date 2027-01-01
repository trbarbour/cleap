#!/usr/bin/env python3
"""Step CA38A: two rules that pick the search, compiled (doc/reports/REPORT-CA38A.md). Run by hand; the study's
check covers agda/clients/CA38A and agda/test/refused/CA38A.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38a/run.py check'                 the replies, against tables, and the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38a/run.py record'                the same, but write agda/ca38a/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38a/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38a/run.py live'                  the most live data of one run each
    python3 agda/ca38a/run.py table <raw.csv>                                            the summary, from the raw samples
    python3 agda/ca38a/run.py fit agda/ca38a/training.csv                                how the aimed rule was fitted

The requests are explained in agda/clients/CA38A/Program.agda. The model here lists the triples (x, y, z). It decides what names can say by
trying all answers by depth, as bit sets, and has no tree, no keys and no solver.
"""
import csv
import math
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

from cases import Case, cases

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca38a" / "recorded.txt"
LIMIT, HEAP = 10, "-M4g"                                 # seconds and bytes of one process


class Query(NamedTuple):
    b: int
    t: int
    c: int
    said: tuple[tuple[int, int, int], ...]               # kind and two values, as in Program.agda


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38a: {message}")


def run(program: Path, lines: Sequence[str]) -> list[str]:
    try:
        done = subprocess.run([program, "+RTS", HEAP, "-RTS"], input="".join(f"{line}\n" for line in lines), capture_output=True, text=True, timeout=600)
    except subprocess.TimeoutExpired:
        fail(f"{lines[0]!r} isn't done after 600 s")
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


def one_guard(b: int, wanted: int) -> bool:
    """Can names say these pairs with one more, any one?"""
    return any(not wanted >> i & 1 and wanted | 1 << i in nameable(b) for i in range((b + 1) * (b + 2) // 2))


def rows(q: Query) -> list[str]:
    return [f"({x + y},{z})" for x in range(q.b, -1, -1) for y in range(x, -1, -1) for z in range(q.c, -1, -1)
            if x + 2 * y + 1 + 3 * z == q.t and all(holds(a, x, y) for a in q.said)]


def in_order(some: Sequence[str], all_of_them: Sequence[str]) -> bool:
    rest = iter(all_of_them)
    return all(row in rest for row in some)


# ---------------------------------------------------------------------------------------------------------------------
# The replies

WAYS: Final = {"w": "selection alone", "o": "ordinary", "t": "target only", "d": "full pruning", "a": "z >= 16", "n": "aimed"}
BUDGETS: Final = (0, 1, 2, 5, 20, 1000)


def reachable(b: int, t: int, c: int) -> int:
    """The open pairs of CA38A.Rule, row by row in closed form"""
    return sum(max(0, min(x, (t - 1 - x) // 2) - max(0, -((3 * c + 1 + x - t) // 2)) + 1) for x in range(b + 1))


def picks(b: int, t: int, c: int) -> str:
    return " ".join("solver" if solver else "ordinary" for solver in (c >= 16, (c + 1) ** 2 >= 3 * (reachable(b, t, c) + 1)))


def right(line: str, q: Query, fuel: int, kind: str, reply: str) -> bool:
    """Is it the reply that the model allows? Returns whether it is cut."""
    if (kind == "none") != (reply == "unsupported"):
        fail(f"{line}: the route is {kind!r}, the reply {reply!r}")
    if kind == "none":
        return False
    ended, *got = reply.split(" ")
    want = rows(q)
    if ended == "e" and got != want or ended == "c" and (fuel >= 2 * q.b + q.c or not in_order(got, want)):
        fail(f"{line} gives {reply!r}, all rows are {want}")
    return ended == "c"


def query(one: Case) -> Query:
    return Query(one.b, one.t, one.c, one.said)


def report(program: Path) -> str:
    r = Random(38)
    asked: list[str] = []
    todo: list[tuple[Query, int]] = []
    for _ in range(3000):
        b = r.randint(0, 4)
        said = []
        for _ in range(r.randint(0, 4)):
            u = r.randint(0, b)
            kind = r.choice((1, 2, 3, 4, 4, 5, 6, 7, 7, 7))
            said.append((kind, u, r.randint(0, u) if kind == 7 else 0))
        q = Query(b, r.randint(0, 16), r.choice((0, 1, 2, 3, 15, 16)), tuple(said))
        fuel = r.randint(0, 2 * b + q.c + 2)
        todo.append((q, fuel))
        asked += [request(way, q, r.choice(BUDGETS), fuel) for way in "wpotdan"]
    replies = run(program, asked)
    count = {"names": 0, "guard": 0, "none": 0, "cut": 0, "differ": 0}
    for i, (q, fuel) in enumerate(todo):
        route, pick, *now = (reply.strip() for reply in replies[7 * i:7 * (i + 1)])
        wanted, line, kind = mask(q.b, q.said), asked[7 * i], route.split()[0]
        if len(set(now)) != 1:
            fail(f"{line}: the replies differ, {now}")
        if kind != ("names" if wanted in nameable(q.b) else "guard" if one_guard(q.b, wanted) else "none"):
            fail(f"{line}: the route is {route!r}, not as the model says")
        if pick != picks(q.b, q.t, q.c):
            fail(f"{line}: the rules pick {pick!r}")
        count[kind] += 1
        count["differ"] += len(set(pick.split())) == 2
        count["cut"] += right(line, q, fuel, kind, now[0])
    out = ["3,000 requests with up to four statements, x up to 4, every way with a budget of its own",
           f"  names {count['names']:,}, a guard {count['guard']:,}, unsupported {count['none']:,}, as the model says",
           f"  the three searches and both rules give one reply, {count['cut']:,} of them incomplete; rows and order as the model says",
           f"  both rules pick as in the model, and differ in {count['differ']:,}", "",
           "the test requests of cases.py: group, x and z up to, target; the route; what z >= 16 and the aimed rule pick"]
    for one in cases("test"):
        q = query(one)
        route, pick = (reply.strip() for reply in run(program, [request(way, q, one.budget, one.fuel) for way in "wp"]))
        if pick != picks(q.b, q.t, q.c):
            fail(f"{one}: the rules pick {pick!r}")
        out.append(f"  {one.group}, {one.b}, {one.c}, {one.t}: {route.split()[0]}; {pick}")
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------------------------------------------------------------
# Time and space

Job = tuple[int, str]                                    # the number of a test request, and a way; -1 is an empty input


def once(program: Path, line: str, *flags: str) -> tuple[float, str, dict[str, str]] | None:
    """Milliseconds, the reply and what the runtime tells, or nothing after LIMIT seconds"""
    start = time.perf_counter()
    try:
        done = subprocess.run([program, "+RTS", HEAP, *flags, "-t", "--machine-readable", "-RTS"], input=line + "\n" if line else "", capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return None
    spent = time.perf_counter() - start
    if done.returncode:
        fail(f"{line!r}: {done.stderr[-300:]}")
    return spent * 1000, done.stdout.strip(), dict(re.findall(r'"([^"]+)", "([^"]*)"', done.stderr))


def measure(program: Path, rounds: int, raw: Path) -> None:
    """A process that is stopped in the warm-up isn't run again, and is written down as stopped in each round."""
    todo = cases("test")
    lines: dict[Job, str] = {(-1, "-"): ""} | {(i, way): request(way, query(one), one.budget, one.fuel) for i, one in enumerate(todo) for way in WAYS}
    replies: dict[Job, str] = {}
    stopped: set[Job] = set()
    with raw.open("w", newline="") as file:
        out = csv.writer(file, lineterminator="\n")
        out.writerow(["round", "request", "way", "ms", "bytes"])
        for turn in range(rounds + 1):                   # the first one is a warm-up
            for job, line in Random(turn).sample(list(lines.items()), len(lines)):
                got = None if job in stopped else once(program, line)
                if got is None:
                    stopped.add(job)
                elif replies.setdefault(job, got[1]) != got[1]:
                    fail(f"{line!r} has two replies")
                if turn:
                    out.writerow([turn, *job, *(("stopped", "") if got is None else (f"{got[0]:.3f}", got[2]["bytes allocated"]))])
    for i, one in enumerate(todo):                       # the replies, after the timing
        given = {replies[i, way] for way in "otdan" if (i, way) in replies}
        if len(given) != 1:
            fail(f"{one}: {len(given)} replies")
        right(str(one), query(one), one.fuel, replies[i, "w"].split()[0], given.pop())


def table(raw: Path) -> None:
    todo = cases("test")
    ms: dict[Job, list[float]] = {}
    allocated: dict[Job, int] = {}
    with raw.open(newline="") as file:
        for row in csv.DictReader(file):
            job = int(row["request"]), row["way"]
            stopped = row["ms"] == "stopped"
            ms.setdefault(job, []).append(LIMIT * 1000 if stopped else float(row["ms"]))
            if not stopped:
                allocated[job] = int(row["bytes"])
    middle = {job: statistics.median(got) for job, got in ms.items()}
    print(f"an empty input: {middle[-1, '-']:.1f} ms ({min(ms[-1, '-']):.1f} to {max(ms[-1, '-']):.1f})")
    best = {i: min(middle[i, way] for way in "otd") for i in range(len(todo))}

    def summary(title: str, chosen: Sequence[int]) -> None:
        print(f"\n{title}, {len(chosen)} requests: sum of the medians in ms (the sums of single rounds), allocated MB; 95th percentile; longest; greatest loss against the best of the three searches; within 2 ms of it; stopped after {LIMIT} s")
        for way, name in WAYS.items():
            spent = sorted(middle[i, way] for i in chosen)
            rounds = [sum(ms[i, way][k] for i in chosen) for k in range(len(ms[chosen[0], way]))]
            stopped = sum((i, way) not in allocated for i in chosen)
            loss = "" if way == "w" else f"{max(middle[i, way] - best[i] for i in chosen):.0f}; {sum(middle[i, way] <= best[i] + 2 for i in chosen)}"
            print(f"  {name} | {sum(spent):.0f} ({min(rounds):.0f} to {max(rounds):.0f}), {sum(allocated.get((i, way), 0) for i in chosen) / 1e6:.0f}; {spent[math.ceil(0.95 * len(spent)) - 1]:.0f}; {spent[-1]:.0f}; {loss}; {stopped}")
        print(f"  the best of the three | {sum(best[i] for i in chosen):.0f}")

    summary("all", range(len(todo)))
    summary("all but the large ones", [i for i, one in enumerate(todo) if one.group != "large"])
    for group in dict.fromkeys(one.group for one in todo):
        summary(group, [i for i, one in enumerate(todo) if one.group == group])
        if group == "contradiction":
            for title, rows in (("  of these, no pair is left", False), ("  of these, y = 0 is left", True)):
                summary(title, [i for i, one in enumerate(todo) if one.group == group and (mask(one.b, one.said) != 0) == rows])
    for way in "an":
        print(f"\nwhere {WAYS[way]} loses most, in ms: its time, the best, and ordinary, target only, full pruning")
        for i in sorted(range(len(todo)), key=lambda i: best[i] - middle[i, way])[:6]:
            one = todo[i]
            print(f"  {one.group}, x up to {one.b}, z up to {one.c}, target {one.t}, budget {one.budget}, fuel {one.fuel}, {one.said}: {middle[i, way]:.0f}, {best[i]:.0f}; {', '.join(f'{middle[i, way]:.0f}' for way in 'otd')}")


def fit(raw: Path) -> None:
    """What rules of the aimed form would have spent on the training requests"""
    todo = cases("training")
    with raw.open(newline="") as file:
        ms = {(int(row["request"]), row["way"]): LIMIT * 1000 if row["ms"] == "stopped" else float(row["ms"]) for row in csv.DictReader(file)}

    def spent(solver: str, rule: Callable[[Case], bool]) -> float:
        return sum(ms[i, solver if rule(one) else "o"] for i, one in enumerate(todo))

    print("ms for the training requests, with the solver for the target only and with full pruning")
    for name, rule in [("never the solver", lambda one: False), ("always", lambda one: True), ("z >= 16", lambda one: one.c >= 16)]:
        print(f"  {name}: {spent('t', rule):.0f}, {spent('d', rule):.0f}")
    for k in range(1, 7):
        print(f"  (z's bound + 1)^2 >= {k} (open pairs + 1): " + ", ".join(f"{spent(way, lambda one: (one.c + 1) ** 2 >= k * (reachable(one.b, one.t, one.c) + 1)):.0f}" for way in "td"))
    print(f"  the best of the three: {sum(min(ms[i, way] for way in 'otd') for i in range(len(todo))):.0f}")


def live(program: Path) -> None:
    print("most live kB that a collection saw, one process each, -A64k -G1; the first three test requests of each group")
    print(f"an empty input: {int(known(once(program, '', '-A64k', '-G1'))) // 1000}")
    for i, one in enumerate(cases("test")):
        if i % 20 < 3:
            told = [known(once(program, request(way, query(one), one.budget, one.fuel), "-A64k", "-G1")) for way in WAYS]
            print(f"{one.group}, x up to {one.b}, z up to {one.c}, target {one.t} | " + "; ".join(f"{name} {int(kb) // 1000 if kb else 'stopped'}" for name, kb in zip(WAYS.values(), told)))


def known(got: tuple[float, str, dict[str, str]] | None) -> str:
    return got[2]["max_bytes_used"] if got else ""


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca38a"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "ca38a", capture_output=True, text=True)
    if done.returncode:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return root / "out" / "Main"


def main(way: str, *rest: str) -> None:
    if way == "table":
        return table(Path(rest[0]))
    if way == "fit":
        return fit(Path(rest[0]))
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
            print("ca38a: ok")
        else:
            fail(f"what is {way!r}?")


if __name__ == "__main__":
    main(*sys.argv[1:])
