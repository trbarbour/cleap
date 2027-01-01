#!/usr/bin/env python3
"""Step CA37Q: the joined caller and its rule, compiled (doc/reports/REPORT-CA37Q.md). Run by hand; the study's
check covers agda/clients/CA37Q and agda/test/refused/CA37Q.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37q/run.py check'                 the replies, against tables, and the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37q/run.py record'                the same, but write agda/ca37q/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37q/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37q/run.py live'                  the most live data of one run each
    python3 agda/ca37q/run.py table <raw.csv>                                            the summary, from the raw samples

The requests are explained in agda/clients/CA37Q/Program.agda. The model here lists the triples (x, y, z). It decides what names can say by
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
from collections.abc import Sequence
from functools import cache
from itertools import product
from pathlib import Path
from random import Random
from typing import Final, NamedTuple, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca37q" / "recorded.txt"
LIMIT, HEAP = 120, "-M4g"                                # seconds and bytes of one run


class Query(NamedTuple):
    b: int
    t: int
    c: int
    said: tuple[tuple[int, int, int], ...]               # kind and two values, as in Program.agda


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37q: {message}")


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

KINDS: Final = "rwbaotds"
BUDGETS: Final = (0, 1, 2, 5, 20, 1000)
FUEL: Final = 1000


def report(program: Path) -> str:
    r = Random(3737)
    asked: list[str] = []
    todo: list[tuple[Query, int]] = []
    for _ in range(3000):
        b = r.randint(0, 4)
        said = []
        for _ in range(r.randint(0, 4)):
            u = r.randint(0, b)
            kind = r.choice((1, 2, 3, 4, 4, 5, 6, 7, 7, 7))
            said.append((kind, u, r.randint(0, u) if kind == 7 else 0))
        q = Query(b, r.randint(0, 16), r.randint(0, 3), tuple(said))
        fuel = r.randint(0, 2 * b + q.c + 2)
        todo.append((q, fuel))
        asked += [request(way, q, r.choice(BUDGETS), fuel) for way in KINDS]
    replies = run(program, asked)
    size = len(KINDS)
    count = {"names": 0, "guard": 0, "none": 0, "cut": 0}
    for i, (q, fuel) in enumerate(todo):
        landed, route, *now = (reply.strip() for reply in replies[size * i:size * (i + 1)])
        wanted, line, kind = mask(q.b, q.said), asked[size * i], route.split()[0]
        if landed != route:
            fail(f"{line}: CA37B's route is {landed!r}, this one {route!r}")
        if len(set(now)) != 1:
            fail(f"{line}: the replies differ, {now}")
        said = "names" if wanted in nameable(q.b) else "guard" if one_guard(q.b, wanted) else "none"
        if kind != said or (kind == "none") != (now[0] == "unsupported"):
            fail(f"{line}: the route is {route!r}, the model says {said}")
        count[kind] += 1
        if kind != "none":
            ended, *got = now[0].split(" ")
            count["cut"] += ended == "c"
            want = rows(q)
            if ended == "e" and got != want or ended == "c" and (fuel >= 2 * q.b + q.c or not in_order(got, want)):
                fail(f"{line} gives {now[0]!r}, all rows are {want}")
    malformed = ["r", "r 1 2 3", request("x", Query(1, 1, 1, ()), 1, 1), request("r", Query(1, 1, 1, ((8, 1, 1),)), 1, 1)]
    if run(program, malformed) != ["not a request"] * 4:
        fail("a malformed request is answered")
    unseen = [f"  {q}: {run(program, [request('w', q, 0, 0)])[0].split()[0]}, {STRATEGY[q.c > 15]}" for q in batch(program)]
    out = ["3,000 requests with up to four statements, x up to 4",
           "  the route is CA37B's, with the same pair and the same names",
           f"  names {count['names']:,}, a guard {count['guard']:,}, unsupported {count['none']:,}, as the model says",
           f"  CA37B's caller, this one and the four strategies give one reply, {count['cut']:,} of them incomplete",
           "  rows and order as the model says",
           "4 malformed requests refused", "",
           f"the {UNSEEN} random requests of the timing, with what the rule picks", *unseen]
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------------------------------------------------------------
# Time and space

Job = tuple[str, str]
STRATEGY: Final = {False: "ordinary", True: "solver"}
UNSEEN: Final = 60
WAYS: Final = {"r": "CA37B's selection alone", "w": "selection alone", "a": "the rule", "o": "ordinary", "t": "target only", "d": "full pruning", "b": "CA37B's caller"}
REFUSED: Final = "unsupported: y is 1"
FAMILIES: Final = {
    "few branches, a long z": Query(2, 4, 80, ((4, 1, 0),)),
    "many branches, a short z": Query(24, 40, 2, ((7, 7, 3), (2, 5, 0))),
    "between, z up to 14": Query(14, 31, 14, ((7, 9, 4),)),
    "between, z up to 22": Query(14, 31, 22, ((7, 9, 4),)),
    "many branches, a longer z": Query(22, 60, 26, ((4, 22, 0),)),
    "forced by the target": Query(30, 91, 0, ((7, 30, 30),)),
    "names only": Query(10, 60, 40, ((2, 3, 0),)),
    "a contradiction": Query(30, 60, 30, ((1, 0, 0), (1, 1, 0))),
    REFUSED: Query(30, 60, 30, ((3, 1, 0),)),
}


def batch(program: Path) -> list[Query]:
    """Random supported requests. The rule was fixed before the seed was chosen."""
    r = Random(20261231)
    got: list[Query] = []
    while len(got) < UNSEEN:
        b, c = r.randint(2, 24), r.choice((0, 1, 2, 4, 7, 11, 15, 17, 22, 32, 45, 60))
        if b * b * c > 12000:
            continue
        said = []
        for _ in range(r.randint(1, 3)):
            u = r.randint(0, b)
            kind = r.choice((2, 2, 4, 5, 6, 7, 7, 7, 7))
            said.append((kind, b if kind == 4 else u, r.randint(0, u) if kind == 7 else 0))
        q = Query(b, r.randint(0, 3 * b + 3 * c + 1), c, tuple(said))
        if run(program, [request("w", q, 0, 0)]) != ["none"]:
            got.append(q)
    return got


def jobs(program: Path) -> dict[Job, tuple[str, str]]:
    """The line of a process, and what it should print"""
    found: dict[Job, tuple[str, str]] = {("nothing", "-"): ("", "")}
    unseen = {f"unseen {i:02}": q for i, q in enumerate(batch(program))}
    for name, q in {**FAMILIES, **unseen}.items():
        for way, title in WAYS.items():
            if name in unseen and way in "rwb":
                continue
            line = request(way, q, 1000, FUEL)
            found[name, title] = line, run(program, [line])[0] if way in "rw" or name == REFUSED else " ".join(["e", *rows(q)])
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
    middle = {job: statistics.median(ms for ms, _ in got) for job, got in samples.items()}
    for name, way in [("nothing", "-"), *((name, way) for name in FAMILIES for way in WAYS.values())]:
        got = samples[name, way]
        ms = [a for a, _ in got]
        print(f"{name} | {way} | {statistics.median(ms):.1f} ({min(ms):.1f} to {max(ms):.1f}); {got[0][1] / 1e6:.1f}")
    unseen = sorted({name for name, _ in samples if name.startswith("unseen")})
    searches = ("ordinary", "target only", "full pruning")
    print(f"\nthe {len(unseen)} unseen requests: the sum of the medians, the longest one, how often within 2 ms of the best of three")
    best = {name: min(middle[name, way] for way in searches) for name in unseen}
    for way in ("the rule", *searches):
        spent = [middle[name, way] for name in unseen]
        print(f"{way} | {sum(spent):.0f} | {max(spent):.0f} | {sum(middle[name, way] <= best[name] + 2 for name in unseen)}")
    print(f"the best of three each time | {sum(best.values()):.0f} | {max(best.values()):.0f} | {len(unseen)}")
    worst = sorted(unseen, key=lambda name: best[name] - middle[name, "the rule"])[:5]
    print("where the rule loses most: " + "; ".join(f"{name}, {middle[name, 'the rule']:.0f} for {best[name]:.0f}" for name in worst))


def live(program: Path) -> None:
    print("most live kB that a collection saw, one process each, -A64k -G1")
    for (name, way), (line, want) in jobs(program).items():
        if name in FAMILIES or name == "nothing":
            print(f"{name} | {way} | {int(once(program, line, want, '-A64k', '-G1')[1]['max_bytes_used']) // 1000}")


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca37q"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "ca37q", capture_output=True, text=True)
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
            print("ca37q: ok")
        else:
            fail(f"what is {way!r}?")


if __name__ == "__main__":
    main(*sys.argv[1:])
