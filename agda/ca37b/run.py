#!/usr/bin/env python3
"""Step CA37B: guards that a request doesn't write, compiled (doc/reports/REPORT-CA37B.md). Run by hand; the study's
check covers agda/clients/CA37B and agda/test/refused/CA37B.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37b/run.py check'                 the replies, against tables, and the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37b/run.py record'                the same, but write agda/ca37b/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37b/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37b/run.py live'                  the most live data of one run each
    python3 agda/ca37b/run.py table <raw.csv>                                            the summary, from the raw samples

The requests are explained in agda/clients/CA37B/Program.agda. The model here lists the triples (x, y, z). It decides what names can say by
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
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
from typing import Final, NamedTuple, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca37b" / "recorded.txt"
LIMIT, HEAP = 120, "-M4g"                                # seconds and bytes of one run


class Query(NamedTuple):
    b: int
    t: int
    c: int
    said: tuple[tuple[int, int, int], ...]               # kind and two values, as in Program.agda


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37b: {message}")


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

KINDS: Final = "lrqotds"
BUDGETS: Final = (0, 1, 2, 5, 20, 1000)
FUEL: Final = 1000


def classes(b: int) -> str:
    """How many meanings each class has, by the model alone"""
    pairs = (b + 1) * (b + 2) // 2
    names = nameable(b)
    guard = {m & ~(1 << i) for m in names for i in range(pairs) if m >> i & 1} - names
    return f"  x up to {b}: {1 << pairs:,} sets of pairs, {len(names):,} said by names, {len(guard):,} more with one guard"


def report(program: Path) -> str:
    r = Random(37)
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
    count = {"names": 0, "guard": 0, "beside": 0, "none": 0, "cut": 0, "cut beside": 0, "empty": 0}
    for i, (q, fuel) in enumerate(todo):
        selected, route, landed, *now = (reply.strip() for reply in replies[size * i:size * (i + 1)])
        _, written = ways_to_say(q)
        wanted, line, kind = mask(q.b, q.said), asked[size * i], route.split()[0]
        if len(set(now)) != 1:
            fail(f"{line}: the replies differ, {now}")
        if written and (selected != route or landed != now[0]):
            fail(f"{line}: supported before, with {selected!r} and {landed!r}, and now {route!r} and {now[0]!r}")
        if (selected != "none") != written or (kind == "beside") != (not written and one_guard(q.b, wanted)) or (kind == "none") != (now[0] == "unsupported"):
            fail(f"{line}: the routes are {selected!r} and {route!r}, not as the model says")
        count[kind] += 1
        count["empty"] += kind == "beside" and not wanted
        if kind != "none":
            ended, *got = now[0].split(" ")
            count["cut"] += ended == "c"
            count["cut beside"] += ended == "c" and kind == "beside"
            want = rows(q)
            if ended == "e" and got != want or ended == "c" and (fuel >= 2 * q.b + q.c or not in_order(got, want)):
                fail(f"{line} gives {now[0]!r}, all rows are {want}")
    malformed = ["r", "r 1 2 3", request("x", Query(1, 1, 1, ()), 1, 1), request("r", Query(1, 1, 1, ((8, 1, 1),)), 1, 1)]
    if run(program, malformed) != ["not a request"] * 4:
        fail("a malformed request is answered")
    out = ["3,000 requests with up to four statements, x up to 4",
           f"  names {count['names']:,}, a written guard {count['guard']:,}, a guard beside the request {count['beside']:,}, unsupported {count['none']:,}, as the model says",
           f"  {count['empty']:,} of those with a guard beside them are contradictions",
           "  what CA36Q supports keeps its route and its reply",
           f"  the ordinary search and the three helpers give one reply, {count['cut']:,} of them incomplete, {count['cut beside']:,} with a guard beside the request",
           "  rows and order as the model says",
           "4 malformed requests refused", "", *presentations(program), "",
           "how much one guard can say, by the model", *(classes(b) for b in (1, 2, 3, 4))]
    return "\n".join(out) + "\n"


def presentations(program: Path) -> list[str]:
    """Requests of up to two statements, and three exclusions in all orders. Those of one meaning, at every fuel."""
    out = ["requests of the same meaning, with every fuel from 0 to 7, every target to 13 and z up to 1"]
    for b in (2, 3, 4):
        pairs = [(7, u, v) for u in range(b + 1) for v in range(u + 1)]
        one = [(k, u, 0) for k in range(1, 7) for u in range(b + 1)] + pairs
        said: list[Said] = [(), *((a,) for a in one), *combinations(one, 2), *permutations(pairs, 2), *permutations(pairs, 3)]
        routes: dict[int, dict[str, Said]] = {}
        for how, route in zip(said, run(program, [request("r", Query(b, 0, 0, a), 0, 0) for a in said]), strict=True):
            if route != "none":
                routes.setdefault(mask(b, how), {}).setdefault(route.removeprefix("guard").removeprefix("beside"), how)
        several = {m: list(found.values()) for m, found in routes.items() if len(found) > 1}
        for hows in several.values():
            for fuel in range(8):
                for t in range(14):
                    if len(set(run_once(program, tuple(request("d", Query(b, t, 1, how), 20, fuel) for how in hows)))) != 1:
                        fail(f"{hows} differ at fuel {fuel} and target {t}")
        out.append(f"  x up to {b}: {len(said):,} requests, {len(routes):,} supported meanings, {len(several)} of them with more than one guard; the replies are alike")
    return out


@cache
def run_once(program: Path, lines: tuple[str, ...]) -> tuple[str, ...]:
    return tuple(run(program, lines))


# ---------------------------------------------------------------------------------------------------------------------
# Time and space

Job = tuple[str, str, int]
DECIDED: Final[dict[str, tuple[Callable[[int], Said], tuple[int, ...]]]] = {
    "names": (lambda b: ((2, 1, 0),), (10, 20, 30)),
    "a written guard": (lambda b: ((7, b, b),), (10, 20, 30)),
    "y isn't x's bound": (lambda b: ((4, b, 0),), (10, 20, 30)),
    "x is 0 and x is 1": (lambda b: ((1, 0, 0), (1, 1, 0)), (10, 20, 30)),
    "y isn't 1, beyond": (lambda b: ((4, 1, 0),), (10, 20, 30)),
    "y is 1, beyond": (lambda b: ((3, 1, 0),), (10, 20, 30)),
}
SHORT: Final = Query(2, 4, 80, ((4, 1, 0),))
LONG: Final = Query(10, 31, 0, ((4, 10, 0),))


def jobs(program: Path) -> dict[Job, tuple[str, str]]:
    """The line of a process, and what it should print"""
    found: dict[Job, tuple[str, str]] = {("nothing", "-", 0): ("", "")}
    for name, (said, bounds) in DECIDED.items():
        for b in bounds:
            for way, title in {"l": "CA36A's selection", "r": "with all pairs"}.items():
                line = request(way, Query(b, 0, 0, said(b)), 0, FUEL)
                found[name, title, b] = line, run(program, [line])[0]
    for name, q in {"y isn't 1, a long z": SHORT, "y isn't 10, one target": LONG}.items():
        for way, title in {"r": "the route alone", "o": "ordinary search", "t": "target only", "d": "exclusion when decided", "s": "exclusion when known"}.items():
            line = request(way, q, 1000, FUEL)
            found[name, title, q.b] = line, run(program, [line])[0] if way == "r" else " ".join(["e", *rows(q)])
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
    for part in ("src", "clients", "ca37b"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "ca37b", capture_output=True, text=True)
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
            print("ca37b: ok")
        else:
            fail(f"what is {way!r}?")


if __name__ == "__main__":
    main(*sys.argv[1:])
