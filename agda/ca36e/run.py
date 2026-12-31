#!/usr/bin/env python3
"""Step CA36E: unions counted with the fours, compiled (doc/reports/REPORT-CA36E.md). Run by hand; the study's check covers agda/clients/CA36E and
agda/test/refused/CA36E.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36e/run.py check'     the replies, against sets of tuples, and the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36e/run.py record'    the same, but write agda/ca36e/recorded.txt
    python3 agda/ca36e/run.py masks                                         only the count over all families of five, without the program

The requests are explained in agda/clients/CA36E/Program.agda. The account knows sets of tuples only, as bits of a number. The blocks, the 66,372 families
that stand for all, and the client whose open cases are looked up are those of CA35D's and CA35S's run.py.
"""
import random
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ThreadPoolExecutor
from functools import reduce
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
from types import ModuleType
from typing import Any, Final, NamedTuple, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca36e" / "recorded.txt"
LIMIT, HEAP, LOTS = 120, "-M3g", 1000                     # seconds and bytes of one run, and more solves than any family has fours
FAMILIES: Final = 2_869_685                               # C(49 + 4, 5)

Members = tuple[int, ...]                                 # as the program numbers them, the newest is 0; the oldest first


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36e: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(f"{step}_run", HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[f"{step}_run"] = module
    spec.loader.exec_module(module)
    return module


# ---------------------------------------------------------------------------------------------------------------------
# All families of five, from masks alone. Nothing of an earlier step is used here.

def masks() -> list[int]:
    """The rows of three bits, then either side of each test of a bit and of each equality, until nothing new comes"""
    rows = list(product((0, 1), repeat=3))
    tests = [[row[x] for row in rows] for x in range(3)] + [[int(row[x] == row[y]) for row in rows] for x, y in combinations(range(3), 2)]
    sides = [sum(1 << i for i, v in enumerate(test) if v == side) for test in tests for side in (0, 1)]
    found = {255}
    while more := {m & s for m in found for s in sides} - found - {0}:
        found |= more
    return sorted(found)


class Counted(NamedTuple):
    families: Counter[int]                                # by the number of candidates
    none_shared: Counter[int]                             # those of them in which no four share a tuple
    fewer_than_five: int


def all_families() -> Counted:
    """Five masks a <= b <= c <= d <= e. A candidate is four of them, by occurrence, of which each three share a tuple. With fewer than five candidates
    the equation is compared with the union, and with any number the lower limit is."""
    of, size = masks(), [m.bit_count() for m in range(256)]
    if len(of) != 49:
        fail(f"{len(of)} masks")
    families, none_shared = Counter[int](), Counter[int]()
    fewer = 0
    for i, a in enumerate(of):
        for j, b in enumerate(of[i:], i):
            ab = a & b
            for k, c in enumerate(of[j:], j):
                ac, bc = a & c, b & c
                abc, u3 = ab & c, a | b | c
                s3 = size[a] + size[b] + size[c] + size[abc] - size[ab] - size[ac] - size[bc]
                for l, d in enumerate(of[k:], k):
                    ad, bd, cd, abd, acd, bcd = a & d, b & d, c & d, ab & d, ac & d, bc & d
                    abcd, u4 = abc & d, u3 | d
                    first = bool(abc and abd and acd and bcd)
                    s4 = s3 + size[d] + size[abd] + size[acd] + size[bcd] - size[ad] - size[bd] - size[cd] - size[abcd]
                    for e in of[l:]:
                        abe, ace, bce, ade, bde, cde = ab & e, ac & e, bc & e, ad & e, bd & e, cd & e
                        candidates = first + (1 if abc and abe and ace and bce else 0) + (1 if abd and abe and ade and bde else 0) + (1 if acd and ace and ade and cde else 0) + (1 if bcd and bce and bde and cde else 0)
                        families[candidates] += 1
                        if not (abcd or abc & e or abd & e or acd & e or bcd & e):
                            none_shared[candidates] += 1
                        formula = s4 + size[e] + size[abe] + size[ace] + size[bce] + size[ade] + size[bde] + size[cde] - size[a & e] - size[b & e] - size[c & e] - size[d & e] - size[abc & e] - size[abd & e] - size[acd & e] - size[bcd & e]
                        union = size[u4 | e]
                        if formula != union if candidates < 5 else formula > union:
                            fail(f"{(a, b, c, d, e)}: the sums give {formula}, and the union has {union}")
                        fewer += candidates < 5
    if families.total() != FAMILIES:
        fail(f"{families.total()} families")
    return Counted(families, none_shared, fewer)


# ---------------------------------------------------------------------------------------------------------------------
# The account of one family

class Account(NamedTuple):
    union: int
    candidates: list[Members]                             # in the order of the test
    positive: set[Members]                                # those that share a tuple
    fives: list[Members]                                  # each four of them share a tuple
    lowest: Callable[[int], int]                          # the lower limit, if so many candidates are solved
    before: list[int]                                     # CA35D's verdict


def account(images: Sequence[int]) -> Account:
    """Each image is a set of tuples, the oldest block first."""
    newest = images[::-1]
    everyone = range(len(newest))

    def shared(members: Sequence[int]) -> int:
        return reduce(lambda a, b: a & b, (newest[m] for m in members))

    def total(k: int) -> int:
        return sum(shared(m).bit_count() for m in combinations(everyone, k))
    fours: list[Members] = [f for f in combinations(everyone, 4) if all(shared(t) for t in combinations(f, 3))]
    positive: set[Members] = {f for f in fours if shared(f)}
    fives: list[Members] = [f for f in combinations(everyone, 5) if all(g in positive for g in combinations(f, 4))]

    def lowest(solved: int) -> int:
        taken = sum(shared(f).bit_count() if i < solved else min(shared(t).bit_count() for t in combinations(f, 3)) for i, f in enumerate(fours))
        return max(0, total(1) + total(3) - total(2) - taken)
    before = [1, *fours[0][::-1], len(fours) - 1] if fours else [0, total(1) + total(3) - total(2)]
    return Account(reduce(lambda a, b: a | b, newest, 0).bit_count(), fours, positive, fives, lowest, before)


def expected(of: Account, solved: int) -> list[int]:
    """Five are only named if the answers show it. The last two numbers are the lower limit and how many candidates there are."""
    known = set(of.candidates[:solved]) & of.positive
    fives = [f for f in of.fives if all(g in known for g in combinations(f, 4))]
    end = [of.lowest(solved), len(of.candidates)]
    if fives:
        return [1, *fives[0][::-1], len(fives) - 1, *end]
    if left := of.candidates[solved:]:
        return [3, *left[0][::-1], len(left) - 1, *end]
    return [0, of.union, *end]


# ---------------------------------------------------------------------------------------------------------------------
# The program

def run(program: Path, lines: Sequence[str]) -> list[str]:
    try:
        done = subprocess.run([program, "+RTS", HEAP, "-RTS"], input="".join(f"{line}\n" for line in lines), capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        fail(f"{lines[0][:80]!r} isn't done after {LIMIT} s")
    if done.returncode:
        fail(f"{lines[0][:80]!r}: {done.stderr[-300:]}")
    return done.stdout.split("\n")[:-1]


def side_by_side(program: Path, lines: Sequence[str]) -> list[str]:
    parts = [lines[i:i + 4000] for i in range(0, len(lines), 4000)]
    with ThreadPoolExecutor(4) as pool:
        return [reply for part in pool.map(lambda part: run(program, part), parts) for reply in part]


def request(way: str, solves: int, family: Any) -> str:
    return " ".join([way, *map(str, (solves, family.positions, len(family.blocks), *(n for b in family.blocks for n in b.numbers())))])


def as_bits(family: Any) -> list[int]:
    rows = list(product((0, 1), repeat=family.positions))
    return [sum(1 << i for i, row in enumerate(rows) if row in shown) for shown in (b.tuples() for b in family.blocks)]


def looked_at(program: Path, families: Sequence[Any], r: random.Random) -> list[Account]:
    """All fours solved, then only some of them, and CA35D's verdict"""
    accounts = [account(as_bits(family)) for family in families]
    some = [r.randrange(len(of.candidates)) if of.candidates else 0 for of in accounts]
    replies = side_by_side(program, [request(way, k, family) for family, few in zip(families, some, strict=True) for way, k in (("e", LOTS), ("e", few), ("d", 0))])
    for i, (family, of, few) in enumerate(zip(families, accounts, some, strict=True)):
        full, part, before = ([int(n) for n in line.split()] for line in replies[3 * i:3 * i + 3])
        if full != expected(of, LOTS) or part != expected(of, few) or before != of.before:
            fail(f"{request('e', few, family)}: {full}, {part} and {before}, and not {expected(of, LOTS)}, {expected(of, few)} and {of.before}")
        if full[-2] > of.union or part[-2] > full[-2]:
            fail(f"{request('e', few, family)}: a limit is wrong")
    return accounts


def build(root: Path, step: str) -> Path:
    for part in ("src", "clients", step):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", ".hpc"), dirs_exist_ok=True)
    out = root / f"out-{step}"
    done = subprocess.run(["agda", "--compile", f"--compile-dir={out}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / step, capture_output=True, text=True)
    if done.returncode:
        fail(f"the driver is not compiled: {done.stdout[-1500:]}{done.stderr[-500:]}")
    return out / "Main"


# ---------------------------------------------------------------------------------------------------------------------

def table(title: str, columns: Sequence[str], rows: Iterator[Sequence[object]]) -> list[str]:
    return ["", title, " | ".join(columns), *(" | ".join(f"{cell:,}" if isinstance(cell, int) else str(cell) for cell in row) for row in rows)]


def report(program: Path, client: Path) -> str:
    counted = all_families()
    lines = [f"all {FAMILIES:,} families of five of the 49 masks, without the program: the equation holds for the {counted.fewer_than_five:,} with fewer than five candidates, and the lower limit for all"]
    lines += table("by the number of candidates", ("candidates", "families", "no four share a tuple"), ((c, counted.families[c], counted.none_shared[c]) for c in range(6)))

    triples, resumed = landed("ca35d"), landed("ca35s")
    shown = triples.images()
    images = list(shown)
    r = random.Random(36)
    standing = [(triples.family_of(3, tuple(shown[images[i]] for i in chosen)), many) for chosen, many in triples.families_of_five(images)]
    families, weights = [f for f, _ in standing], [many for _, many in standing]
    accounts = looked_at(program, families, r)
    by_candidates, exact = Counter[int](), Counter[int]()
    for of, many in zip(accounts, weights, strict=True):
        by_candidates[len(of.candidates)] += many
        exact[len(of.candidates)] += many * (not of.fives)
    if by_candidates != counted.families:
        fail(f"the families that stand for all give {by_candidates}")

    # CA35S's client with all the credit and all the probes that it wants: is the number known in the end?
    credit = (100,)                                       # five blocks have 5 singles, 10 pairs and 10 triples
    known: dict[int, list[bool]] = {}
    for budget in (0, 100):
        replies = side_by_side(client, [resumed.request("c", family, budget, credit) for family in families])
        known[budget] = [resumed.answer(line, 1, False).end.known for line in replies]
    crossed: dict[tuple[str, int], list[int]] = {}
    for i, (of, many) in enumerate(zip(accounts, weights, strict=True)):
        state = "known without probes" if known[0][i] else "known with probes" if known[100][i] else "still open"
        cell = crossed.setdefault((state, len(of.candidates)), [0, 0, 0, 0])
        for at, add in enumerate((1, many, not of.fives, many * (not of.fives))):
            cell[at] += add
    order = ("known without probes", "known with probes", "still open")
    lines += table("CA35S's client, beside this test with all answers. Representatives are families up to the order of bits, of blocks, and opposite bits",
                   ("CA35S's client", "candidates", "representatives", "families", "representatives with a number here", "families with a number here"),
                   ((*key, *crossed[key]) for key in sorted(crossed, key=lambda key: (order.index(key[0]), key[1]))))
    for state in order:
        rows = [cell for key, cell in crossed.items() if key[0] == state]
        lines.append(f"{state}: " + " | ".join(f"{sum(row[at] for row in rows):,}" for at in range(4)))

    others = [*triples.small(random.Random(360))]
    more = [triples.family_of(3, tuple(shown[r.choice(images)] for _ in range(r.choice((6, 7))))) for _ in range(3000)]
    for what, some in (("CA35D's other families, with up to 6 blocks and hidden names", others), ("families of six or seven blocks on three bits", more)):
        got = looked_at(program, some, r)
        sizes = Counter(len(of.candidates) for of in got)
        lines += ["", f"{len(some):,} {what}: {sum(not of.candidates for of in got):,} without candidates, {sum(bool(of.candidates) and not of.fives for of in got):,} with candidates and a number, "
                  f"{sum(bool(of.fives) for of in got):,} in which five are named; at most {max(sizes)} candidates"]
    malformed = ["e", "e 1", "e 1 1 1", "x 1 1 1 1 0 0", "e 1 1 1 1 0 0 5", "e 1 1 2 1 0 0"]
    if run(program, malformed) != ["not a request"] * len(malformed):
        fail("a malformed request is answered")
    lines += ["", f"{len(malformed)} malformed requests refused"]
    return "\n".join(lines) + "\n"


def main(way: str) -> None:
    if way == "masks":
        print(all_families())
        return
    with tempfile.TemporaryDirectory() as name:
        with ThreadPoolExecutor(2) as pool:
            text = report(*pool.map(lambda step: build(Path(name) / step, step), ("ca36e", "ca35s")))
    if way == "record":
        RECORDED.write_text(text)
    elif way != "check":
        fail(f"what is {way!r}?")
    elif text != RECORDED.read_text():
        fail("not the recorded text")
    else:
        print("ca36e: ok")


if __name__ == "__main__":
    main(*sys.argv[1:])
