#!/usr/bin/env python3
"""Step CA35R: cycle certificates for four blocks of which each three share something, compiled (doc/reports/REPORT-CA35R.md). Run by hand; the
study's check covers agda/clients/CA35R and agda/test/refused/CA35R.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca35r/run.py check'                 the replies, against tables, and the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35r/run.py record'                the same, but write agda/ca35r/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35r/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds; needs an idle machine
    nix-shell agda/toolchain.nix --run 'python3 agda/ca35r/run.py live'                  the most live data of one run each
    python3 agda/ca35r/run.py table <raw.csv>                                            the summary, from the raw samples

The requests are explained in agda/clients/CA35R/Program.agda. The account lists the rows of each block and intersects sets of tuples. It walks along
certificates with the functions of agda/ca35e/run.py, which don't use CA27F's renaming.
"""
import csv
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections.abc import Iterator, Sequence
from concurrent.futures import ThreadPoolExecutor
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from random import Random
from types import ModuleType
from typing import Any, Final, NamedTuple, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca35r" / "recorded.txt"
LIMIT, HEAP = 120, "-M4g"                                # seconds and bytes of one run

Four = tuple[int, int, int, int]                         # members as the program numbers them, the newest is 0; the oldest first
Entry = tuple[Four, tuple[int, ...]]
Row = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca35r: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


cycles: Final = landed("ca35e")
Block: Final = cycles.Block
Family = tuple[Any, ...]                                 # of ca35e's blocks, the oldest first


def run(program: Path, lines: Sequence[str], *flags: str) -> list[str]:
    try:
        done = subprocess.run([program, "+RTS", HEAP, *flags, "-RTS"], input="".join(f"{line}\n" for line in lines), capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        fail(f"{lines[0][:80]!r} isn't done after {LIMIT} s")
    if done.returncode:
        fail(f"{lines[0][:80]!r}: {done.stderr[-300:]}")
    return done.stdout.split("\n")[:-1]


def side_by_side(program: Path, lines: Sequence[str]) -> list[str]:
    parts = [lines[i:i + 2000] for i in range(0, len(lines), 2000)]
    with ThreadPoolExecutor(3) as pool:
        return [reply for part in pool.map(lambda part: run(program, part), parts) for reply in part]


def request(way: str, family: Family, entries: Sequence[Entry] = ()) -> str:
    numbers = [len(entries)]
    for four, places in entries:
        numbers += [*four, len(places), *places]
    numbers += [len(family[0].shown), len(family)]
    for b in family:
        numbers += [b.names, *b.shown, len(b.says), *(n for c in b.says for n in c)]
    return f"{way} {' '.join(map(str, numbers))}"


# ---------------------------------------------------------------------------------------------------------------------
# The account

class Account(NamedTuple):
    union: int
    formula: int
    named: list[Four]                                    # each three of them share something, in the order of the test
    shared: list[Four]                                   # those of them that share a tuple


def account(images: Sequence[frozenset[Row]]) -> Account:
    newest = images[::-1]
    pairs = {(i, j): newest[i] & newest[j] for i, j in combinations(range(len(newest)), 2)}
    triples = {(i, j, k): pairs[i, j] & newest[k] for i, j, k in combinations(range(len(newest)), 3)}
    named = [(m, k, j, i) for i, j, k, m in combinations(range(len(newest)), 4) if triples[i, j, k] and triples[i, j, m] and triples[i, k, m] and triples[j, k, m]]
    formula = sum(map(len, newest)) + sum(map(len, triples.values())) - sum(map(len, pairs.values()))
    return Account(len(frozenset().union(*newest)), formula, named, [(m, k, j, i) for m, k, j, i in named if triples[i, j, k] & newest[m]])


def of_four(family: Family, four: Four) -> Family:
    return tuple(family[-1 - a] for a in four)


def verdict(of: Account, left: Sequence[Four]) -> str:
    return " ".join(map(str, (1, *left[0], len(left) - 1) if left else (0, of.formula)))


def entries_of(numbers: Iterator[int], many: int) -> list[Entry]:
    found: list[Entry] = []
    for _ in range(many):
        m, k, j, i = (next(numbers) for _ in range(4))
        found.append(((m, k, j, i), tuple(next(numbers) for _ in range(next(numbers)))))
    return found


# ---------------------------------------------------------------------------------------------------------------------
# The replies

def on_three_bits() -> dict[frozenset[Row], Any]:
    """A block for each set of tuples of three bits that conditions can describe"""
    says = [(b, x) for b in (0, 1) for x in range(3)] + [(k, x, y) for k in (2, 3) for x, y in combinations(range(3), 2)]
    found: dict[frozenset[Row], Any] = {}
    for many in range(4):
        for chosen in combinations(says, many):
            b = Block(3, (0, 1, 2), chosen)
            found.setdefault(frozenset(cycles.tuples(b)), b)
    return found


def checked(program: Path, families: Sequence[Family], accounts: Sequence[Account]) -> tuple[int, int, int, int]:
    """Every way, for each family. Then the certificate that was made is given back, and once with a fault."""
    r = Random(3)
    lines = side_by_side(program, [request(way, f) for f in families for way in "tpmn"])
    again, expected = [], []
    whole, many, longest, extra = 0, 0, 0, 0
    for i, (family, of) in enumerate(zip(families, accounts, strict=True)):
        plain, made, used, solved = (line.strip() for line in lines[4 * i:4 * i + 4])
        said = f"{request('p', family)}: {made}"
        if not of.shared and of.formula != of.union:
            fail(f"{said}: the formula says {of.formula}")
        if plain != verdict(of, of.named) or solved != verdict(of, of.shared):
            fail(f"{said}; {plain}; {solved}")
        numbers = iter(map(int, made.split()))
        if next(numbers):
            four = tuple(next(numbers) for _ in range(4))
            tuple_ = tuple(numbers)
            if four != of.shared[0] or any(tuple_ not in cycles.tuples(b) for b in of_four(family, of.shared[0])) or used != f"1 {' '.join(map(str, four))}":
                fail(said)
            continue
        entries = entries_of(numbers, next(numbers))
        if [four for four, _ in entries] != of.named or of.shared or used != f"0 {of.union}":
            fail(f"{said}; {used}")
        for four, places in entries:
            edges = cycles.edges(of_four(family, four))
            if not cycles.walks(edges, places):
                fail(said)
            longest, extra = max(longest, len(places)), extra + (len(places) > cycles.shortest(edges))
        whole, many = whole + bool(entries), many + len(entries)
        if entries:
            at = r.randrange(len(entries))
            four, places = entries[at]
            spoilt = cycles.spoilt(r, places, len(cycles.edges(of_four(family, four))))
            good = cycles.walks(cycles.edges(of_four(family, four)), spoilt)
            again += [request("c", family, entries), request("c", family, [*entries[:at], (four, tuple(spoilt)), *entries[at + 1:]]), request("c", family, [*entries[:at], *entries[at + 1:]])]
            expected += [f"0 {of.union}", verdict(of, [] if good else [four]), verdict(of, [four])]
    replies = side_by_side(program, again)
    if wrong := [q for q, a, b in zip(again, replies, expected, strict=True) if a.strip() != b]:
        fail(f"{wrong[0]}: not the account's answer")
    return whole, many, longest, extra


def hidden(r: Random, b: Any) -> Any:
    """The same tuples, said about other names that are tied to the shown ones"""
    if not b.says:
        return b
    n = len(b.shown)
    moved = tuple((c[0], *(x + n for x in c[1:])) for c in b.says)
    ties = [(2, x, x + n) for x in range(n)]
    r.shuffle(ties)
    return Block(2 * n, b.shown, (*moved, *ties))


def report(program: Path) -> str:
    r, blocks = Random(35), on_three_bits()
    images = list(blocks)
    lines = [f"{len(images)} sets of tuples of three bits are the tuples of a block"]
    families: list[Family] = []
    accounts: list[Account] = []
    total = 0
    for chosen in combinations_with_replacement(images, 4):
        total += 1
        of = account(chosen)
        if of.named or r.random() < 0.02:
            order = list(chosen)
            r.shuffle(order)
            families.append(tuple(blocks[i] if r.random() < 0.5 else hidden(r, blocks[i]) for i in order))
            accounts.append(account(order))
    told = lambda whole, many, longest, extra: f"  a certificate gives the number for {whole:,} families that CA35D stops at: {many:,} entries of up to {longest} places, {extra:,} of them not the shortest"
    lines.append(f"all {total:,} families of four of them; asked: {sum(bool(a.named) for a in accounts):,} in which each three share a tuple, all four in all but {sum(bool(a.named) and not a.shared for a in accounts)}, and {sum(not a.named for a in accounts):,} others")
    lines.append(told(*checked(program, families, accounts)))
    rows = [image for image in images if image]
    rare = [order for order in combinations_with_replacement(rows, 4) if (a := account(order)).named and not a.shared]
    families, accounts = [], []
    tried = 0
    while len(families) < 1500:                         # five to seven blocks: such a family of four, and others
        tried += 1
        order = [*r.choice(rare), *(r.choice(rows) for _ in range(r.randint(1, 3)))]
        r.shuffle(order)
        of = account(order)
        if not of.shared or tried % 40 == 0:
            families.append(tuple(hidden(r, blocks[i]) if r.random() < 0.5 else blocks[i] for i in order))
            accounts.append(of)
    lines.append(f"{len(families):,} families of five to seven blocks: {sum(bool(a.named) and not a.shared for a in accounts):,} in which four are named and none share a tuple, {sum(bool(a.shared) for a in accounts):,} in which some four do")
    lines.append(told(*checked(program, families, accounts)))
    malformed = ["m", "m 0", "m 1 0 0 0 1 1 0 1 1 1 0 0", "x 0 1 1 1 0 0", "m 0 1 1 1 0 0 5", "c 1 0 0 0 0 2 1", "m 0 1 2 1 0 0"]
    if run(program, malformed) != ["not a request"] * len(malformed):
        fail("a malformed request is answered")
    lines += [f"{len(malformed)} malformed requests refused", "", "the large cases: blocks, conditions, groups of four that are named, places in all certificates, numbers in the text of the certificate, the answer"]
    for what, family in large().items():
        plain, made, used, solved = (run(program, [request(way, family)])[0].strip() for way in "tpmn")
        numbers = iter(map(int, made.split()))
        entries = [] if next(numbers) else entries_of(numbers, next(numbers))
        again = run(program, [request("c", family, entries)])[0].strip()
        if entries and not used == solved == again:
            fail(f"{what}: {used}, {solved}, {again}")
        lines.append(f"  {what}: {len(family)}, {sum(len(b.says) for b in family):,}, {int(plain.split()[-1]) + 1}, {sum(len(p) for _, p in entries) or 'none'}, {sum(5 + len(p) for _, p in entries) or 'none'}, {used}")
        if entries and used != f"0 {union_of_groups(family)}":
            fail(f"{what}: {used}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------------------------------------------------
# Large cases: groups of four in a row. Fixed bits keep the blocks of two groups apart.

def groups(many: int, names: int, conditions: int, ring: int | None = None) -> Family:
    r, codes, family = Random(many), 6, []
    for g in range(many):
        for i in range(4):
            row = [0] * (3 + codes) + [r.randrange(2) for _ in range(names)]
            n = len(row)
            says: list[tuple[int, ...]] = [(g >> b & 1, 3 + b) for b in range(codes)]
            says += [(2 if row[x] == row[y] else 3, x, y) for x, y in ((r.randrange(3 + codes, n), r.randrange(3 + codes, n)) for _ in range(conditions if names else 0))]
            says.insert(r.randrange(len(says) + 1), ((0, 0), (2, 0, 1), (2, 1, 2), (0 if g == ring else 1, 2))[i])
            family.append(Block(n, tuple(range(3 + codes)), tuple(says)))
    return tuple(family)


def union_of_groups(family: Family) -> int:
    return 8 * (len(family) // 4)                        # each group shows all rows of its three bits


def large() -> dict[str, Family]:
    return {"32 groups, no hidden names": groups(32, 0, 0), "32 groups, 60 hidden names": groups(32, 60, 60), "8 groups, 240 hidden names": groups(8, 240, 240),
            "32 groups, 60 hidden names, the last group shares a tuple": groups(32, 60, 60, 31), "the same, but the first group": groups(32, 60, 60, 0)}


WHAT: Final = {"t": "CA35D's verdict", "n": "each fourfold intersection solved", "m": "certificate made and used", "c": "certificate given"}


def jobs(program: Path) -> dict[tuple[str, str], str]:
    found: dict[tuple[str, str], str] = {}
    for what, family in large().items():
        numbers = iter(map(int, run(program, [request("p", family)])[0].split()))
        entries = [] if next(numbers) else entries_of(numbers, next(numbers))
        for way, name in WHAT.items():
            if way != "c" or entries:
                found[what, name] = request(way, family, entries if way == "c" else [])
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
    order = list(large())
    print("ms for a process, the start included: median (range); allocated MB")
    for (case, way), got in sorted(samples.items(), key=lambda job: (order.index(job[0][0]), list(WHAT.values()).index(job[0][1]))):
        ms = [a for a, _ in got]
        print(f"{case} | {way} | {statistics.median(ms):.1f} ({min(ms):.1f} to {max(ms):.1f}); {got[0][1] / 1e6:.1f}")


def live(program: Path) -> None:
    print("most live kB that a collection saw, one process each, -A1m -G1")
    for (case, way), line in jobs(program).items():
        done = subprocess.run([program, "+RTS", HEAP, "-A1m", "-G1", "-t", "--machine-readable", "-RTS"], input=line + "\n", capture_output=True, text=True, timeout=LIMIT)
        print(f"{case} | {way} | {int(re.search(r'"max_bytes_used", "(\d+)"', done.stderr)[1]) // 1000}")  # type: ignore[index]


def build(root: Path) -> Path:
    for part in ("src", "clients", "ca35r"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "ca35r", capture_output=True, text=True)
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
            print("ca35r: ok")
        else:
            fail(f"what is {way!r}?")


if __name__ == "__main__":
    main(*sys.argv[1:])
