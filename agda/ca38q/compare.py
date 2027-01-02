#!/usr/bin/env python3
"""Step CA38Q: picking the search behind two guards, compiled (doc/reports/REPORT-CA38Q.md). Run by hand; the study's check covers
agda/clients/CA38Q and agda/test/refused/CA38Q.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38q/compare.py check'                 the replies, against tables, and the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38q/compare.py record'                the same, but write agda/ca38q/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38q/compare.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38q/compare.py live'                  the most live data of one run each
    python3 agda/ca38q/compare.py table <raw.csv>                                            the summary, from the raw samples

The requests are explained in agda/clients/CA38Q/Program.agda. The model of routes and rows is that of agda/ca38b/run.py: it lists the triples and has no
tree, no keys and no solver.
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
from collections import Counter
from collections.abc import Sequence
from pathlib import Path
from random import Random
from typing import Final, NoReturn

from cases import Case, cases

HERE: Final = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "ca38b"))
from run import Query, in_order, mask, request, route, rows, run, some  # noqa: E402

RECORDED: Final = HERE / "ca38q" / "recorded.txt"
LIMIT, HEAP = 10, "-M4g"                                 # seconds and bytes of one process
WAYS: Final = {"w": "CA37Q's selection alone", "g": "selection alone", "e": "ordinary", "f": "target only", "s": "z >= 16", "r": "aimed"}
ASKED: Final = "efsr"                                    # the ways with a whole reply
BUDGETS: Final = (0, 1, 2, 5, 20, 1000)


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38q: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The replies

def reachable(b: int, t: int, c: int) -> int:
    """The open pairs of CA38A.Rule, row by row in closed form"""
    return sum(max(0, min(x, (t - 1 - x) // 2) - max(0, -((3 * c + 1 + x - t) // 2)) + 1) for x in range(b + 1))


def picks(b: int, t: int, c: int) -> str:
    return " ".join("solver" if solver else "ordinary" for solver in (c >= 16, (c + 1) ** 2 >= 3 * (reachable(b, t, c) + 1)))


def cut(line: str, q: Query, fuel: int, kind: str, reply: str) -> bool:
    """Is the reply cut? Fails if the model doesn't allow it."""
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
    r = Random(3_838_003)
    asked: list[str] = []
    todo: list[tuple[Query, int]] = []
    for _ in range(3000):
        b = r.randint(0, 4)
        q = Query(b, r.randint(0, 16), r.choice((0, 1, 2, 3, 15, 16)), tuple(some(r, b) for _ in range(r.randint(0, 4))))
        fuel = r.randint(0, 2 * b + q.c + 2)
        todo.append((q, fuel))
        asked += [request(way, q, r.choice(BUDGETS), fuel) for way in "wgp" + ASKED + "a"]
    replies, size = run(program, asked), 8
    count = Counter[str]()
    for i, (q, fuel) in enumerate(todo):
        before, now, pick, *given, landed = (reply.strip() for reply in replies[size * i:size * (i + 1)])
        line, said = asked[size * i + 1], route(q.b, mask(q.b, q.said))
        kind = said.split()[0]
        if len(set(given)) != 1:
            fail(f"{line}: the replies differ, {given}")
        if not f"{now} ".startswith(f"{said} "):
            fail(f"{line}: the route is {now!r}, the model says {said!r}")
        if kind in ("names", "guard") and (before, landed) != (now, given[0]) or kind in ("two", "none") and (before, landed) != ("none", "unsupported"):
            fail(f"{line}: CA37Q has {before!r} and {landed!r}, this {now!r} and {given[0]!r}")
        if pick != picks(q.b, q.t, q.c):
            fail(f"{line}: the rules pick {pick!r}")
        count[kind] += 1
        count["cut"] += cut(line, q, fuel, kind, given[0])
        count["differ"] += len(set(pick.split())) == 2
    out = ["3,000 requests with up to four statements, x up to 4, every way with a budget of its own",
           "  " + ", ".join(f"{kind} {count[kind]:,}" for kind in ("names", "guard", "two", "none")) + ": as the model says",
           f"  both searches and both rules give one reply, {count['cut']:,} of them incomplete; rows and order as the model says",
           "  where CA37Q has a reply, it is the same", f"  both rules pick as in the model, and differ in {count['differ']:,}", "",
           "the test requests of cases.py: group, x and z up to, target; the route; what z >= 16 and the aimed rule pick"]
    for one in cases():
        q = query(one)
        found, pick = (reply.strip() for reply in run(program, [request(way, q, one.budget, one.fuel) for way in "gp"]))
        if pick != picks(q.b, q.t, q.c):
            fail(f"{one}: the rules pick {pick!r}")
        out.append(f"  {one.group}, {one.b}, {one.c}, {one.t}: {found.split()[0]}; {pick}")
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------------------------------------------------------------
# Time and space

Job = tuple[int, str]                                    # the number of a request, and a way; -1 is an empty input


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
    todo = cases()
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
        given = {replies[i, way] for way in ASKED if (i, way) in replies}
        if len(given) != 1:
            fail(f"{one}: {len(given)} replies")
        cut(str(one), query(one), one.fuel, replies[i, "g"].split()[0], given.pop())


def kinds() -> list[str]:
    """What the selection found for each request, from the recorded text"""
    return [line.split(": ")[1].split(";")[0] for line in RECORDED.read_text().split("\n")[-len(cases()) - 1:-1]]


def table(raw: Path) -> None:
    todo, found = cases(), kinds()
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
    best = {i: min(middle[i, way] for way in "ef") for i in range(len(todo))}

    def summary(title: str, chosen: Sequence[int]) -> None:
        if not chosen:
            return
        print(f"\n{title}, {len(chosen)} requests: sum of the medians in ms (the sums of single rounds), allocated MB; 95th percentile; longest; "
              f"greatest loss against the better of the two searches; within 2 ms of it; stopped after {LIMIT} s")
        for way, name in WAYS.items():
            spent = sorted(middle[i, way] for i in chosen)
            rounds = [sum(ms[i, way][k] for i in chosen) for k in range(len(ms[chosen[0], way]))]
            stopped = sum((i, way) not in allocated for i in chosen)
            loss = "" if way in "wg" else f"{max(middle[i, way] - best[i] for i in chosen):.0f}; {sum(middle[i, way] <= best[i] + 2 for i in chosen)}"
            print(f"  {name} | {sum(spent):.0f} ({min(rounds):.0f} to {max(rounds):.0f}), {sum(allocated.get((i, way), 0) for i in chosen) / 1e6:.0f}; "
                  f"{spent[math.ceil(0.95 * len(spent)) - 1]:.0f}; {spent[-1]:.0f}; {loss}; {stopped}")
        print(f"  the better of the two searches | {sum(best[i] for i in chosen):.0f}")

    everything = range(len(todo))
    summary("all", everything)
    summary("all but the large ones", [i for i in everything if "large" not in todo[i].group or "large x" in todo[i].group])
    for kind in ("names", "guard", "two", "none"):
        summary(f"route: {kind}", [i for i in everything if found[i] == kind])
    for group in dict.fromkeys(one.group for one in todo):
        summary(group, [i for i in everything if todo[i].group == group])
    for way in "fsr":
        print(f"\nwhere {WAYS[way]} loses most, in ms: its time, the better one, and the selection alone")
        for i in sorted(everything, key=lambda i: best[i] - middle[i, way])[:5]:
            one = todo[i]
            print(f"  {one.group}, x up to {one.b}, z up to {one.c}, target {one.t}, budget {one.budget}, fuel {one.fuel}, {one.said}: {middle[i, way]:.0f}, {best[i]:.0f}, {middle[i, 'g']:.0f}")


def live(program: Path) -> None:
    print("most live kB that a collection saw, one process each, -A64k -G1; the first three requests of each group")
    print(f"an empty input: {known(once(program, '', '-A64k', '-G1'))}")
    groups = Counter[str]()
    for one in cases():
        groups[one.group] += 1
        if groups[one.group] <= 3:
            told = [known(once(program, request(way, query(one), one.budget, one.fuel), "-A64k", "-G1")) for way in WAYS]
            print(f"{one.group}, x up to {one.b}, z up to {one.c}, target {one.t} | " + "; ".join(f"{name} {kb}" for name, kb in zip(WAYS.values(), told)))


def known(got: tuple[float, str, dict[str, str]] | None) -> str:
    return str(int(got[2]["max_bytes_used"]) // 1000) if got else "stopped"


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca38q"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "ca38q", capture_output=True, text=True)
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
            print("ca38q: ok")
        else:
            fail(f"what is {way!r}?")


if __name__ == "__main__":
    main(*sys.argv[1:])
