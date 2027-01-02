#!/usr/bin/env python3
"""Step CA38B: two guards, compiled (doc/reports/REPORT-CA38B.md). Run by hand; the study's check covers
agda/clients/CA38B and agda/test/refused/CA38B.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38b/run.py check'                 the replies, against tables, and the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38b/run.py record'                the same, but write agda/ca38b/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38b/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38b/run.py live'                  the most live data of one run each
    python3 agda/ca38b/run.py table <raw.csv>                                            the summary, from the raw samples

The requests are explained in agda/clients/CA38B/Program.agda. The model here lists the triples (x, y, z). It decides what names can say by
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
from collections import Counter
from collections.abc import Sequence
from functools import cache
from itertools import combinations, product
from pathlib import Path
from random import Random
from typing import Final, NamedTuple, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca38b" / "recorded.txt"
LIMIT, HEAP = 120, "-M4g"                                # seconds and bytes of one run


class Query(NamedTuple):
    b: int
    t: int
    c: int
    said: tuple[tuple[int, int, int], ...]               # kind and two values, as in Program.agda


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38b: {message}")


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


@cache
def route(b: int, wanted: int) -> str:
    """How many pairs must be added before names can say it: the kind, and for two the first pairs in order of x, then y"""
    if wanted in nameable(b):
        return "names"
    out = [1 << i for i in range((b + 1) * (b + 2) // 2) if not wanted >> i & 1]
    if any(wanted | p in nameable(b) for p in out):
        return "guard"
    for p, q in combinations(out, 2):                    # the bits are in the order of the pairs
        if wanted | p | q in nameable(b):
            return " ".join(["two", *(f"{x} {y}" for one in (p, q) for x in range(b + 1) for y in range(x + 1) if one == 1 << (x * (x + 1) // 2 + y))])
    return "none"


def rows(q: Query) -> list[str]:
    return [f"({x + y},{z})" for x in range(q.b, -1, -1) for y in range(x, -1, -1) for z in range(q.c, -1, -1)
            if x + 2 * y + 1 + 3 * z == q.t and all(holds(a, x, y) for a in q.said)]


def in_order(some: Sequence[str], all_of_them: Sequence[str]) -> bool:
    rest = iter(all_of_them)
    return all(row in rest for row in some)


# ---------------------------------------------------------------------------------------------------------------------
# The replies

KINDS: Final = "wgaefo"                                  # CA37Q's route and this one, CA37Q's caller, this one's two, CA37Q's ordinary
BUDGETS: Final = (0, 1, 2, 5, 20, 1000)
FUEL: Final = 1000


def some(r: Random, b: int) -> tuple[int, int, int]:
    u = r.randint(0, b)
    kind = r.choice((1, 2, 3, 4, 4, 5, 6, 7, 7, 7, 7, 7))
    return kind, u, r.randint(0, u) if kind == 7 else 0


def report(program: Path) -> str:
    r = Random(3838)
    todo: list[tuple[str, Query, int]] = []
    for group in ("random", "random", "random", "duplicate", "inconsistent"):
        for _ in range(1000):
            b = r.randint(0, 4)
            said = [some(r, b) for _ in range(r.randint(0, 4) if group == "random" else 3)]
            if group == "duplicate":
                said.append(r.choice(said))
                r.shuffle(said)
            elif group == "inconsistent":
                u = r.randint(0, b)
                said = [*said[:2], (1, u, 0), (2, u, 0)]
                r.shuffle(said)
            todo.append((group, Query(b, r.randint(0, 16), r.randint(0, 3), tuple(said)), r.randint(0, 2 * b + 5)))
    asked = [request(way, q, r.choice(BUDGETS), fuel) for _, q, fuel in todo for way in KINDS]
    replies = run(program, asked)
    size = len(KINDS)
    count = Counter[tuple[str, str]]()
    for i, (group, q, fuel) in enumerate(todo):
        before, now, landed, first, second, _ = got = [reply.strip() for reply in replies[size * i:size * (i + 1)]]
        wanted, line = mask(q.b, q.said), asked[size * i + 1]
        said = route(q.b, wanted)
        kind = said.split()[0]
        if not f"{now} ".startswith(f"{said} "):
            fail(f"{line}: the route is {now!r}, the model says {said!r}")
        if kind in ("names", "guard") and not before == now:
            fail(f"{line}: CA37Q's route is {before!r}, this one {now!r}")
        if kind in ("names", "guard") and len(set(got[2:])) != 1 or kind in ("two", "none") and (landed, before) != ("unsupported", "none"):
            fail(f"{line}: CA37Q's replies are {landed!r} and {got[5]!r}, these {first!r} and {second!r}")
        if first != second or (kind == "none") != (first == "unsupported"):
            fail(f"{line}: {first!r} and {second!r} for the route {now!r}")
        count[group, kind] += 1
        if kind != "none":
            ended, *found = first.split(" ")
            count[group, "cut"] += ended == "c"
            want = rows(q)
            if ended == "e" and found != want or ended == "c" and (fuel >= 2 * q.b + q.c or not in_order(found, want)):
                fail(f"{line} gives {first!r}, all rows are {want}")
    out = ["requests with up to four statements, x up to 4: how many need names only, a guard, two, or more, and the incomplete replies"]
    out += [f"  {group}: " + ", ".join(f"{kind} {count[group, kind]:,}" for kind in ("names", "guard", "two", "none", "cut")) for group in ("random", "duplicate", "inconsistent")]
    out += ["  CA37Q's routes and replies are kept, and the two pairs are the first ones that the model finds", "  both strategies give one reply, rows and order as the model says", "", *presentations(program)]
    malformed = ["g", "g 1 2 3", request("x", Query(1, 1, 1, ()), 1, 1), request("g", Query(1, 1, 1, ((8, 1, 1),)), 1, 1)]
    if run(program, malformed) != ["not a request"] * 4:
        fail("a malformed request is answered")
    return "\n".join([*out, "4 malformed requests refused"]) + "\n"


def presentations(program: Path) -> list[str]:
    """Different requests that leave the same pairs, where two guards are needed: the same route, and the same reply at every fuel?"""
    r = Random(383838)
    alike: dict[tuple[int, int], list[Said]] = {}
    for _ in range(40000):
        b = r.randint(2, 4)
        said = tuple(some(r, b) for _ in range(r.randint(2, 4)))
        alike.setdefault((b, mask(b, said)), []).append(said)
    pairs = [(b, one, other) for (b, wanted), many in sorted(alike.items()) if route(b, wanted).startswith("two")
             for one, other in [(many[0], next((s for s in many if set(s) != set(many[0])), many[0]))] if one != other]
    asked: list[str] = []
    for b, one, other in pairs:
        t, c = r.randint(1, 3 * b + 4), r.randint(0, 2)
        for said in (one, other):
            q = Query(b, t, c, said)
            asked += [request("g", q, 0, 0), *(request(way, q, 5, fuel) for way in "ef" for fuel in range(2 * b + c + 2))]
    replies = iter(run(program, asked))
    at = iter(asked)
    lines = 0
    for b, _, _ in pairs:
        first = next(at).split()
        size = 1 + 2 * (2 * b + int(first[3]) + 2)
        for _ in range(size * 2 - 1):
            next(at)
        left_side, right_side = ([next(replies) for _ in range(size)] for _ in range(2))
        if left_side != right_side:
            fail(f"two presentations differ, {first}: {left_side} {right_side}")
        lines += size - 1
    return [f"{len(pairs)} meanings with two presentations each, all with two guards: one route, and one reply at every fuel ({lines:,} compared)"]


# ---------------------------------------------------------------------------------------------------------------------
# Time and space

Job = tuple[str, str]
WAYS: Final = {"w": "CA37Q's selection alone", "g": "selection alone", "e": "ordinary", "f": "target only", "a": "CA37Q's caller"}
# How the selection ends: with what CA37Q had, with two pairs near the start or the end of the order, or with none
FAMILIES: Final = {f"{name}, x up to {b}": Query(b, b + 5, 4, said) for b in (5, 10, 20, 30) for name, said in {
    "names": ((2, 3, 0),),
    "one guard": ((7, b, 2),),
    "two, near the start": ((7, 2, 1), (7, 4, 3)),
    "two, at the end": ((7, b - 1, 2), (7, b, 3)),
    "none: y is 1": ((3, 1, 0),),
    "none: three pairs": ((7, b - 2, 2), (7, b - 1, 2), (7, b, 2)),
    "a contradiction": ((1, 0, 0), (1, 1, 0)),
}.items()}


def jobs(program: Path) -> dict[Job, tuple[str, str]]:
    """The line of a process, and what it should print"""
    found: dict[Job, tuple[str, str]] = {("nothing", "-"): ("", "")}
    for name, q in FAMILIES.items():
        for way, title in WAYS.items():
            line = request(way, q, 1000, FUEL)
            no = name.startswith("none") or way == "a" and name.startswith("two")
            found[name, title] = line, run(program, [line])[0] if way in "wg" else "unsupported" if no else " ".join(["e", *rows(q)])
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
        out.writerow(["round", "case", "way", "ms", "bytes"])
        for turn in range(rounds + 1):                   # the first one is a warm-up
            for job, (line, want) in Random(turn).sample(list(todo.items()), len(todo)):
                spent, told = once(program, line, want)
                if turn:
                    out.writerow([turn, *job, f"{spent * 1000:.3f}", told["bytes allocated"]])


def table(raw: Path) -> None:
    samples: dict[tuple[str, str], list[tuple[float, int]]] = {}
    with raw.open(newline="") as file:
        for row in csv.DictReader(file):
            samples.setdefault((row["case"], row["way"]), []).append((float(row["ms"]), int(row["bytes"])))
    print("ms for a process, the start included: median (range); allocated MB")
    for name, way in [("nothing", "-"), *((name, way) for name in FAMILIES for way in WAYS.values())]:
        got = samples[name, way]
        ms = [a for a, _ in got]
        print(f"{name} | {way} | {statistics.median(ms):.1f} ({min(ms):.1f} to {max(ms):.1f}); {got[0][1] / 1e6:.1f}")


def live(program: Path) -> None:
    print("most live kB that a collection saw, one process each, -A64k -G1")
    for (name, way), (line, want) in jobs(program).items():
        if name in FAMILIES or name == "nothing":
            print(f"{name} | {way} | {int(once(program, line, want, '-A64k', '-G1')[1]['max_bytes_used']) // 1000}")


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca38b"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "ca38b", capture_output=True, text=True)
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
            print("ca38b: ok")
        else:
            fail(f"what is {way!r}?")


if __name__ == "__main__":
    main(*sys.argv[1:])
