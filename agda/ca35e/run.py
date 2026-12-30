#!/usr/bin/env python3
"""Step CA35E: certificates for contradictory conditions of a joint block, compiled (doc/reports/REPORT-CA35E.md). Run by hand; the study's
check covers agda/clients/CA35E and agda/test/refused/CA35E.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35e/run.py check'                 the replies, against tables, and the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35e/run.py record'                the same, but write agda/ca35e/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35e/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35e/run.py live'                  the most live data of one run each
    python3 agda/ca35e/run.py table <raw.csv>                                            the summary, from the raw samples

The requests are explained in agda/clients/CA35E/Program.agda. The account here lists the rows of each block and intersects sets of tuples. It
walks along a certificate over names that are pairs of a block and its own name, so it doesn't use the renaming that it checks.
"""
import csv
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import deque
from collections.abc import Sequence
from itertools import product
from pathlib import Path
from random import Random
from typing import Final, NamedTuple, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca35e" / "recorded.txt"
LIMIT, HEAP = 120, "-M4g"                                # seconds and bytes of one run

Condition = tuple[int, ...]                              # as in a request: (0 or 1, x), (2, x, y), (3, x, y)
Point = tuple[int, int] | None                           # a block and its name, or the constant 0
Edge = tuple[Point, Point, int]


class Block(NamedTuple):
    names: int
    shown: tuple[int, ...]                               # the last position first
    says: tuple[Condition, ...]


Family = tuple[Block, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35e: {message}")


def run(program: Path, lines: Sequence[str], *flags: str) -> list[str]:
    try:
        done = subprocess.run([program, "+RTS", HEAP, *flags, "-RTS"], input="".join(f"{line}\n" for line in lines), capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        fail(f"{lines[0][:80]!r} isn't done after {LIMIT} s")
    if done.returncode:
        fail(f"{lines[0][:80]!r}: {done.stderr[-300:]}")
    return done.stdout.split("\n")[:-1]


def request(way: str, family: Family, certificate: Sequence[int] = ()) -> str:
    numbers = [len(certificate), *certificate, len(family[0].shown), len(family) - 1]
    for b in family:
        numbers += [b.names, *b.shown, len(b.says), *(n for c in b.says for n in c)]
    return f"{way} {' '.join(map(str, numbers))}"


# ---------------------------------------------------------------------------------------------------------------------
# The account

def holds(c: Condition, row: Sequence[int]) -> bool:
    return row[c[1]] == c[0] if c[0] < 2 else (row[c[1]] == row[c[2]]) == (c[0] == 2)


def tuples(b: Block) -> set[tuple[int, ...]]:
    return {tuple(row[x] for x in reversed(b.shown)) for row in product((0, 1), repeat=b.names) if all(holds(c, row) for c in b.says)}


def edges(family: Family) -> list[Edge]:
    """The conditions of CA27F's joint block in its order: the equations, what was joined before, and the last block"""
    found: list[Edge] = []
    for i, b in enumerate(family):
        own: list[Edge] = [((i, c[1]), None, c[0]) if c[0] < 2 else ((i, c[1]), (i, c[2]), c[0] - 2) for c in b.says]
        ties: list[Edge] = [((0, x), (i, y), 0) for x, y in zip(family[0].shown, b.shown, strict=True)] if i else []
        found = ties + found + own
    return found


def walks(es: Sequence[Edge], certificate: Sequence[int]) -> bool:
    """Is it a closed walk with an odd number of differences?"""
    if not certificate or max(certificate) >= len(es):
        return False
    for start in es[certificate[0]][:2]:
        here, odd = start, 0
        for n in certificate:
            a, b, d = es[n]
            if here not in (a, b):
                break
            here, odd = (b if here == a else a), odd ^ d
        else:
            if odd and here == start:
                return True
    return False


def shortest(es: Sequence[Edge]) -> int:
    """The fewest conditions of such a walk; 0 if there is none"""
    beside: dict[Point, list[tuple[Point, int]]] = {}
    for a, b, d in es:
        beside.setdefault(a, []).append((b, d))
        beside.setdefault(b, []).append((a, d))
    best = 0
    for start in beside:
        far, queue = {(start, 0): 0}, deque([(start, 0)])
        while queue and (start, 1) not in far:
            here, odd = queue.popleft()
            if best and far[here, odd] + 1 >= best:
                break
            for there, d in beside[here]:
                if (there, odd ^ d) not in far:
                    far[there, odd ^ d] = far[here, odd] + 1
                    queue.append((there, odd ^ d))
        best = far.get((start, 1), best)
    return best


# ---------------------------------------------------------------------------------------------------------------------
# The replies

def a_block(r: Random, positions: int) -> Block:
    w = r.randint(1, 4)
    def condition() -> Condition:
        kind = r.randrange(4)
        return (kind, r.randrange(w)) if kind < 2 else (kind, r.randrange(w), r.randrange(w))
    return Block(w, tuple(r.randrange(w) for _ in range(positions)), tuple(condition() for _ in range(r.randint(0, 3))))


def spoilt(r: Random, certificate: Sequence[int], places: int) -> list[int]:
    ns = list(certificate)
    at = r.randrange(len(ns))
    match r.randrange(4):
        case 0: del ns[at]
        case 1: ns[at] = r.randrange(places + 2)
        case 2: ns.insert(at, r.randrange(places))
        case _: r.shuffle(ns)
    return ns


def report(program: Path) -> str:
    r = Random(35)
    families: list[Family] = []
    for _ in range(12_000):
        j = r.randint(0, 3)
        families.append(tuple(a_block(r, j) for _ in range(r.randint(1, 4))))
    common = [set.intersection(*map(tuples, f)) for f in families]
    asked = [request(way, f) for f in families for way in "nsfu"]
    got = [[int(n) for n in line.split()] for line in run(program, asked)]
    empty, longest, extra, again, expected, limits = 0, 0, 0, [], [], []
    for i, (family, both) in enumerate(zip(families, common, strict=True)):
        number, stored, found, walk = got[4 * i:4 * i + 4]
        es = edges(family)
        if number != [len(both)] or found[0] != bool(both) or walk[0] != bool(both):
            fail(f"{asked[4 * i]}: {number} {stored} {found} {walk}, and {len(both)} tuples")
        if stored != [int(bool(both))]:
            fail(f"{asked[4 * i + 1]}: {stored}")
        if both:
            if tuple(found[1:]) not in both:
                fail(f"{asked[4 * i + 2]} gives {found}")
            continue
        ns = found[1:]
        if not walks(es, ns) or not walks(es, walk[1:]) or len(set(ns)) != len(ns) or len(ns) > sum(b.names for b in family) + 1:
            fail(f"{asked[4 * i + 2]} gives {found} and {walk}")
        empty, longest, extra = empty + 1, max(longest, len(ns)), extra + (len(ns) > shortest(es))
        for certificate in (ns, *(spoilt(r, ns, len(es)) for _ in range(3))):
            again.append(request("c", family, certificate))
            expected.append(str(int(walks(es, certificate))))
        limits += [request("t", family, [max(ns)]), request("t", family, [max(ns) + 1])]
    replies = run(program, again)
    if wrong := [q for q, a, b in zip(again, replies, expected, strict=True) if a.strip() != b]:
        fail(f"{wrong[0]}: not the account's answer")
    if not all(a.strip() == "2" or a.split()[0] == "0" for a in run(program, limits)):
        fail("a search with a limit")
    early = [line.strip() for line in run(program, limits)]
    if any(a == "2" for a in early[1::2]):
        fail("a search that reads the whole cycle finds nothing")
    malformed = ["f", "f 0", "x 0 1 0 1 0 0", "f 0 1 0 1 1 0", "f 0 1 0 1 0 1 4 0", "f 0 1 0 1 0 0 7", "c 2 1 1 0 1 0 0", "f 0 1 1 1 0 0"]
    if run(program, malformed) != ["not a request"] * len(malformed):
        fail("a malformed request is answered")
    lines = [f"{len(families):,} families of one to four blocks, four questions each: number, store, search, walk; all as the tables say",
             f"  {empty:,} have no common tuple. Each has a certificate without a repeated condition, at most one condition more than names, and {longest} conditions at most.",
             f"  {extra:,} of these certificates aren't the shortest ones",
             f"{len(again):,} certificates checked, {expected.count('1'):,} of them accepted; the account agrees on each",
             f"{len(limits) // 2:,} searches that stop before the last condition of the certificate find nothing in {early[0::2].count('2'):,} cases; with that condition all find one",
             f"{len(malformed)} malformed requests refused", "", "the large cases: names, conditions of the joint block, the certificate found, the shortest one"]
    for what, family in large().items():
        reply = run(program, [request("f", family)])[0].split()
        es = edges(family)
        ns = list(map(int, reply[1:])) if reply[0] == "0" else []
        if ns and not walks(es, ns) or (not ns) != (shortest(es) == 0):
            fail(what)
        lines.append(f"  {what}: {sum(b.names for b in family)}, {len(es)}, {len(ns) or 'a tuple'}, {shortest(es) or 'none'}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------------------------------------------------
# Large cases

def chain(n: int, last: int, order: str) -> Family:
    says: list[Condition] = [(0, 0), *((2, i, i + 1) for i in range(n - 1)), (last, n - 1)]
    if order == "mixed":
        Random(1).shuffle(says)
    return (Block(n, (0, 1, 2), tuple(says if order != "backwards" else says[::-1])),)


def planted(n: int, many: int, seed: int, clash: int) -> Family:
    """Four blocks with three positions. All conditions hold in one row, but for the last four, if `clash`: they are the brief's."""
    r, family = Random(seed), []
    for i in range(4):
        row = [0, 0, 0, *(r.randrange(2) for _ in range(n - 3))]
        says: list[Condition] = []
        while len(says) < many:
            x, y = r.randrange(3, n), r.randrange(3, n)
            says.append((row[x], x) if r.random() < 0.05 else (2 if row[x] == row[y] else 3, x, y))
        says.append(((0, 0), (2, 0, 1), (2, 1, 2), (clash, 2))[i])
        family.append(Block(n, (0, 1, 2), tuple(says)))
    return tuple(family)


def tangled(n: int, many: int) -> Family:
    """One block, all of whose conditions but the last hold in one row"""
    r = Random(5)
    row = [r.randrange(2) for _ in range(n)]
    says: list[Condition] = [(2 if row[x] == row[y] else 3, x, y) for x, y in ((r.randrange(n), r.randrange(n)) for _ in range(many))]
    x, y = 1, next(i for i in range(n - 1, 0, -1) if any(i in c[1:] for c in says))
    return (Block(n, (0, 1, 2), (*says, (3 if row[x] == row[y] else 2, x, y))),)


def large() -> dict[str, Family]:
    return {"a chain, in order": chain(800, 1, "in order"), "a chain, mixed": chain(800, 1, "mixed"), "a chain, backwards": chain(800, 1, "backwards"), "a chain without a contradiction": chain(800, 0, "mixed"),
            "four blocks, x = 0, x = y, y = z, z = 1 among others": planted(200, 200, 2, 1), "the same with z = 0": planted(200, 200, 2, 0), "one block, one wrong condition among many": tangled(800, 1600)}


WHAT: Final = {"r": "read only", "s": "is there a row", "n": "the number", "f": "the search", "c": "the check"}


def jobs(program: Path) -> dict[tuple[str, str], str]:
    found = {("nothing", "read only"): request("r", (Block(1, (), ()),))}
    for what, family in large().items():
        reply = run(program, [request("f", family)])[0].split()
        for way, name in WHAT.items():
            if way != "c" or reply[0] == "0":
                found[what, name] = request(way, family, list(map(int, reply[1:])) if reply[0] == "0" else [])
    return found


def allocated(program: Path, line: str) -> tuple[float, str, int]:
    start = time.perf_counter()
    done = subprocess.run([program, "+RTS", HEAP, "-t", "--machine-readable", "-RTS"], input=line + "\n", capture_output=True, text=True, timeout=LIMIT)
    spent = time.perf_counter() - start
    if done.returncode:
        fail(done.stderr[-300:])
    return spent, done.stdout, int(re.search(r'"bytes allocated", "(\d+)"', done.stderr)[1])  # type: ignore[index]


def measure(program: Path, rounds: int, raw: Path) -> None:
    todo, r = jobs(program), Random(7)
    first = {job: allocated(program, line)[1] for job, line in todo.items()}
    with raw.open("w", newline="") as file:
        out = csv.writer(file, lineterminator="\n")
        out.writerow(["case", "way", "round", "ms", "bytes"])
        for i in range(rounds):
            order = list(todo)
            r.shuffle(order)
            for job in order:
                spent, printed, bytes_ = allocated(program, todo[job])
                if printed != first[job]:
                    fail(f"{job}: another reply")
                out.writerow([*job, i, f"{spent * 1000:.3f}", bytes_])


def table(raw: Path) -> None:
    samples: dict[tuple[str, str], list[tuple[float, int]]] = {}
    with raw.open(newline="") as file:
        for row in csv.DictReader(file):
            samples.setdefault((row["case"], row["way"]), []).append((float(row["ms"]), int(row["bytes"])))
    order = ["nothing", *large()]
    print("ms for a process, the start included: median (range); allocated MB")
    for (case, way), got in sorted(samples.items(), key=lambda job: (order.index(job[0][0]), list(WHAT.values()).index(job[0][1]))):
        ms = [a for a, _ in got]
        print(f"{case} | {way} | {statistics.median(ms):.1f} ({min(ms):.1f} to {max(ms):.1f}); {got[0][1] / 1e6:.1f}")


def live(program: Path) -> None:
    print("most live kB that a collection saw, one process each, -A64k -G1")
    for (case, way), line in jobs(program).items():
        done = subprocess.run([program, "+RTS", HEAP, "-A64k", "-G1", "-t", "--machine-readable", "-RTS"], input=line + "\n", capture_output=True, text=True, timeout=LIMIT)
        print(f"{case} | {way} | {int(re.search(r'"max_bytes_used", "(\d+)"', done.stderr)[1]) // 1000}")  # type: ignore[index]


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca35e"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "ca35e", capture_output=True, text=True)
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
            print("ca35e: ok")
        else:
            fail(f"what is {way!r}?")


if __name__ == "__main__":
    main(*sys.argv[1:])
