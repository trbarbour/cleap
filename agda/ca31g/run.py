#!/usr/bin/env python3
"""Step CA31G: limits for the mass of a union of blocks, if each tuple weighs something, compiled. What is printed is compared with an
account that lists the rows of each block and knows no classes, and what the program does is counted and timed
(doc/reports/REPORT-CA31G.md).
Run by hand; the study's check covers agda/clients/CA31G and agda/test/refused/CA31G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31g/run.py check'   answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31g/run.py record'  the same, but write agda/ca31g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31g/run.py time'    times: a warm-up and 7 rounds; writes times.txt and raw.csv

The counting is GHC's own (`-fhpc`): each process writes down how often each function was entered. The program that is timed is
built apart, without it. The Agda sources and the code that Agda generates are not changed. Needs `agda` of the study's pin on the
PATH, and works on a copy.
"""
import csv
import importlib.util
import math
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from collections.abc import Iterator, Sequence
from dataclasses import dataclass, replace
from itertools import combinations, product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca31g"
ROUNDS: Final = 7
MALFORMED: Final = ("m", "m 1", "m 1 0 1", "m 1 0 1 2 3", "m 1 1 0 1 0 0 1", "m 1 1 1 1 0 0 1 2", "m 1 1 0 1 1 0 1 2", "o 1 1 0 1 0 0", "o 1 1 0 1 0 0 0", "o 1 1 0 1 0 0 1 0 1 1 2",
                    "o 1 1 0 1 0 0 1 0 0 1", "o 1 1 0 1 0 0 1 0 0 1 2 3", "o 1 1 0 1 0 1 0 0 1 0 0 1 2", "q 1 0 1 2")

_spec = importlib.util.spec_from_file_location("ca30d_run", HERE / "ca30d" / "run.py")
assert _spec and _spec.loader
blocks_of = importlib.util.module_from_spec(_spec)
sys.modules["ca30d_run"] = blocks_of
_spec.loader.exec_module(blocks_of)
Block, Fixed, Related = blocks_of.Block, blocks_of.Fixed, blocks_of.Related

type Row = tuple[int, ...]
type Mass = dict[Row, int]
type Parents = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31g: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account, from rows. A tuple is written with its last position first.

@dataclass(frozen=True)
class Table:
    """Blocks, a forest, and one weight for each tuple"""
    positions: int
    blocks: tuple[Block, ...]
    forest: Parents
    weights: tuple[int, ...]

    def __post_init__(self) -> None:
        if len(self.weights) != 2 ** self.positions or not blocks_of.is_forest(self.forest, len(self.blocks)):
            raise ValueError("not a table for these blocks")

    def text(self, engine: str) -> str:
        return " ".join(map(str, [engine, self.positions, len(self.blocks), *(n for k, b in zip(self.forest, self.blocks) for n in (k, *b.numbers())), *self.weights]))

    def mass(self, shown: frozenset[Row]) -> int:
        return sum(self.weights[int("0" + "".join(map(str, row)), 2)] for row in shown)

    def answers(self) -> dict[str, str]:
        images = [b.tuples() for b in self.blocks]
        sums = self.sums(images, self.mass)
        return {"m": spaced(sums), "l": spaced(sums[4:]), "e": str(self.mass(frozenset().union(*images))), "d": spaced(self.sums(images, len)[4:])}

    def sums(self, images: Sequence[frozenset[Row]], mass) -> list[int]:
        edges = blocks_of.edges(self.forest)
        single, joined = sum(map(mass, images)), sum(mass(images[a] & images[b]) for a, b in edges)
        pairs = sum(mass(a & b) for a, b in combinations(images, 2))
        triples = sum(mass(images[a] & images[b] & images[i]) for i in range(len(images)) for a, b in blocks_of.edges(self.forest[:i]))
        return [single, joined, pairs, triples, max(0, single + triples - pairs), max(0, single - joined)]


@dataclass(frozen=True)
class Owner:
    """A block and, for each free group of its names, one signed name with the weights of its bit"""
    block: Block
    given: tuple[tuple[int, int, int, int], ...]     # 1 for negated, the name, and the weights for false and true

    def numbers(self) -> list[int]:
        return [*self.block.numbers(), len(self.given), *(n for g in self.given for n in g)]

    def masses(self) -> Mass:
        found = Counter[Row]()
        for row in product((0, 1), repeat=self.block.names):
            if all(c.holds(row) for c in self.block.says):
                found[tuple(row[x] for x in self.block.selected)] += math.prod((p, q)[row[x] ^ t] for t, x, p, q in self.given)
        return dict(found)


@dataclass(frozen=True)
class Owners:
    positions: int
    members: tuple[Owner, ...]
    forest: Parents

    def text(self, engine: str) -> str:
        return " ".join(map(str, [engine, self.positions, len(self.members), *(n for k, m in zip(self.forest, self.members) for n in (k, *m.numbers()))]))


def spaced(numbers: Sequence[int]) -> str:
    return " ".join(map(str, numbers))


def groups(block: Block) -> list[set[int]] | None:
    """The free groups of names, the newest oldest name first, or None if no row is left. From the table of all rows: two names are
    in one group if they are always equal or always different."""
    rows = [row for row in product((0, 1), repeat=block.names) if all(c.holds(row) for c in block.says)]
    if not rows:
        return None
    loose = [x for x in range(block.names) if len({row[x] for row in rows}) == 2]
    found: list[set[int]] = []
    for x in loose:
        for g in found:
            if len({row[x] ^ row[min(g)] for row in rows}) == 1:
                g.add(x)
                break
        else:
            found.append({x})
    return sorted(found, key=max)


def judged(q: Owners, masses: list[Mass], got: str) -> bool:
    """Is the answer right? True if there is a common weight. A clash must be real, and limits are for no clash only."""
    clash = any(a[v] != b[v] for a, b in combinations(masses, 2) for v in a.keys() & b.keys())
    if not clash:
        common: Mass = {v: k for m in masses for v, k in m.items()}
        table = Table(q.positions, tuple(m.block for m in q.members), q.forest, tuple(common.get(v, 0) for v in product((0, 1), repeat=q.positions)))
        if got != spaced(table.sums([frozenset(m) for m in masses], lambda s: sum(common[v] for v in s))[4:]):
            fail(f"{q.text('o')}: the program prints {got}")
        low, high = map(int, got.split())
        if not low <= sum(common.values()) <= high:
            fail(f"{q.text('o')}: the limits are wrong")
        return True
    words = got.split()
    if words[0] != "clash":
        fail(f"{q.text('o')}: the program prints {got}, but there is a clash")
    i, k, g, h, *bits = map(int, words[1:])
    first, second = masses[-1 - i], masses[-1 - k]
    if first.get(tuple(bits)) != g or second.get(tuple(bits)) != h or g == h or i <= k:
        fail(f"{q.text('o')}: {got} isn't a clash")
    return False


# ---------------------------------------------------------------------------------------------------------------------
# Requests

def forest(rng: random.Random, size: int) -> Parents:
    return tuple(rng.randrange(i + 1) if rng.random() < .3 else min(i, 1) for i in range(size))


def tables(rng: random.Random) -> Iterator[Table]:
    for family in rng.sample(list(blocks_of.small(random.Random(30))), 2500):
        kind = rng.randrange(4)
        yield Table(family.positions, family.blocks, family.forest,
                    tuple(1 if kind == 0 else rng.choice((0, 0, 1, 7)) if kind == 1 else rng.randrange(1, 10) for _ in range(2 ** family.positions)))


def signed(rng: random.Random, name: int, pair: tuple[int, int]) -> tuple[int, int, int, int]:
    """The pair is about the name. With a sign its two weights change places."""
    return (1, name, *pair[::-1]) if rng.random() < .5 else (0, name, *pair)


def member(rng: random.Random, pairs: Sequence[tuple[int, int]], numbered: bool) -> Owner:
    """A block that shows some tuples, each with the product of the pairs of its bits. Each position is free, or it has a preset bit, or
    it follows an earlier free one. A preset bit's weight goes to a hidden name. More names repeat others with a sign. Names in any order."""
    names, says, given, seen = 0, [], [], []

    def fresh() -> int:
        nonlocal names
        names += 1
        return names - 1

    free: list[tuple[int, list[int]]] = []           # a name, and its two weights
    for pair in pairs:
        x, kind = fresh(), rng.random()
        if kind < .25:
            bit = rng.randrange(2)
            says.append(Fixed(x, bit))
            free.append((fresh(), [pair[bit], 0]))
        elif kind < .4 and free and seen:
            y, both = rng.choice(free)
            if y in seen:
                differ = rng.random() < .5
                says.append(Related(differ, x, y))
                both[0] *= pair[differ]
                both[1] *= pair[1 - differ]
            else:
                free.append((x, list(pair)))
        else:
            free.append((x, list(pair)))
        seen.append(x)
    if numbered:                                     # a hidden name that adds up to 1, or not
        free.append((fresh(), list(rng.choice(((1, 0), (0, 1), (1, 1))))))
    out = []
    for x, both in free:
        if names < 7 and rng.random() < .4:
            z, differ = fresh(), rng.random() < .5
            says.append(Related(differ, z, x))
            if x in seen and rng.random() < .5 and not differ:
                seen[seen.index(x)] = z
            x, both = z, both[::-1] if differ else both
        out.append((x, (both[0], both[1])))
    order = rng.sample(range(names), names)
    moved = lambda c: Fixed(order[c.name], c.bit) if isinstance(c, Fixed) else Related(c.differ, order[c.left], order[c.right])
    block = Block(names, tuple(order[x] for x in seen), tuple(moved(c) for c in rng.sample(says, len(says))))
    found = groups(block)
    assert found is not None and len(found) == len(out)
    at = {order[x]: pair for x, pair in out}
    named = [next(x for x in g if x in at) for g in found]
    return Owner(block, tuple(signed(rng, x, at[x]) for x in named))


def owners(rng: random.Random) -> Iterator[tuple[str, Owners]]:
    for n in range(3000):
        positions, size = rng.randrange(4), rng.randrange(1, 6)
        pairs = [(rng.choice((0, 1, 2, 3)), rng.choice((1, 2, 3, 5))) for _ in range(positions)]
        kind = ("made to fit", "a pair is turned by mistake", "one more hidden name")[n % 3]
        members = [member(rng, pairs, kind == "one more hidden name" and i == 0) for i in range(size)]
        if kind == "a pair is turned by mistake":
            i = rng.randrange(size)
            if given := members[i].given:
                k = rng.randrange(len(given))
                t, x, p, q = given[k]
                members[i] = replace(members[i], given=(*given[:k], (t, x, q, p), *given[k + 1:]))
        yield kind, Owners(positions, tuple(members), forest(rng, size))
    for n in range(500):                             # weights at random
        family = rng.choice(FAMILIES)
        given = [Owner(b, tuple((rng.randrange(2), rng.choice(sorted(g)), rng.randrange(3), rng.randrange(1, 3)) for g in groups(b) or [])) for b in family.blocks]
        yield "weights at random", Owners(family.positions, tuple(given), family.forest)


FAMILIES: Final = [f for f in blocks_of.small(random.Random(31)) if f.blocks]


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca31g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={'-fhpc' if counting else '-rtsopts'}", "Main.agda"], cwd=root / "ca31g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return blocks_of.Program(root / "out" / "Main", root / "ca31g" / ".hpc")


def compared(program) -> list[str]:
    every = program.path.parent / "all.tix"
    asked = list(tables(random.Random(31)))
    want = [t.answers() for t in asked]
    for engine in "mled":
        for t, w, got in zip(asked, want, program.ask([t.text(engine) for t in asked], every), strict=True):
            if got != w[engine]:
                fail(f"{t.text(engine)}: the program prints {got}; expected {w[engine]}")
    seen = Counter[str]()
    for t, w in zip(asked, want):
        low, high, all_of = *map(int, w["m"].split()[4:]), int(w["e"])
        images = [b.tuples() for b in t.blocks]
        union = sorted(frozenset().union(*images))
        linked = {v: all(blocks_of.in_one_piece(images[:i], t.forest[:i], v) for i, im in enumerate(images) if v in im) for v in union}
        weighs = {v: t.mass(frozenset([v])) > 0 for v in union}
        exact = all(linked[v] for v in union if weighs[v])
        single, _, pairs, triples = map(int, w["m"].split()[:4])
        if not low <= all_of <= high or (single + triples == all_of + pairs) != exact or (set(t.weights) == {1} and w["m"].split()[4:] != w["d"].split()):
            fail(f"{t}: the account disagrees with a theorem")
        seen["  all weights 1, and the limits are CA30D's"] += set(t.weights) == {1}
        seen["  a tuple of the union weighs 0"] += not all(weighs.values())
        seen["  the lower limit is the mass"] += low == all_of > 0
        seen["  the sums are equal, though a tuple that weighs 0 isn't linked"] += exact and not all(linked.values())
        seen["  a tuple that weighs something isn't linked"] += not exact
    kinds = Counter[tuple[str, bool]]()
    wrong = low_wrong = 0
    owned = list(owners(random.Random(32)))
    for (kind, q), got, blind in zip(owned, program.ask([q.text("o") for _, q in owned], every), program.ask([q.text("n") for _, q in owned], every), strict=True):
        fits = judged(q, [m.masses() for m in q.members], got)
        kinds[kind, fits] += 1
        if fits != (got == blind):
            fail(f"{q.text('o')}: limits {blind} without a look at the weights")
        if kind == "made to fit" and not fits:
            fail(f"{q.text('o')}: made to fit, and refused")
    if refused := [(a, got) for a, got in zip(MALFORMED, program.ask(list(MALFORMED), every), strict=True) if got != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    good = ["m 1 0 2 3", "m 1 1 0 1 0 0 1 2", "o 1 1 0 1 0 0 1 0 0 1 2"]
    if program.ask(good, every) != ["0 0 0 0 0 0", "3 0 0 0 3 3", "3 3"]:
        fail("a well-formed neighbour of the malformed requests is refused")
    if not all(seen.values()) or not all(kinds[k, False] for k in ("a pair is turned by mistake", "one more hidden name", "weights at random")):
        fail("the cases are too weak")
    names = ("made to fit", "a pair is turned by mistake", "one more hidden name", "weights at random")
    return [f"compared: {len(asked)} families of blocks with a table of weights: the masses of blocks, edges, pairs and triples, both limits, and the mass of the union",
            *(f"{name}: {n}" for name, n in seen.items()),
            f"compared: {len(owned)} families whose blocks have weights of their own. Limits if there is one weight for each tuple, or else two blocks and a tuple with two weights",
            "how they were made | limits | refused", *(f"  {k} | {kinds[k, True]} | {kinds[k, False]}" for k in names),
            f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

def loads() -> Iterator[tuple[str, str, str, str]]:
    """The families of CA30D's comparison, with the weight 1 + a mod 5 for the tuple with number a. The account's sums are by sets, not by rows."""
    for size in (3, 10, 20):
        for name, family in ((f"{size} blocks with the same 256 tuples", blocks_of.same(size)), (f"{size} blocks, two images of 128 tuples in turn", blocks_of.in_turn(size, 2))):
            table = Table(8, family.blocks, family.forest, tuple(1 + a % 5 for a in range(256)))
            half = lambda bit: frozenset(v for v in product((0, 1), repeat=8) if bit is None or v[-1] == bit)
            images = [half(None if "same" in name else i % 2) for i in range(size)]
            sums = table.sums(images, table.mass)
            counts = table.sums(images, len)
            for engine, want in (("l", spaced(sums[4:])), ("e", str(table.mass(frozenset().union(*images)))), ("d", spaced(counts[4:]))):
                yield name, engine, table.text(engine), want
        yield f"{size} blocks with their own weights for 256 tuples", "o", fitting(size).text("o"), spaced([math.prod(1 + x % 3 + 2 for x in range(8))] * 2)


def fitting(size: int) -> Owners:
    """All show the same 256 tuples. Every second block has a hidden name more, whose weights are 1 together, and is negated."""
    def one(i: int) -> Owner:
        more = i % 2
        given = [(more, more + x, *((2, 1 + x % 3) if more else (1 + x % 3, 2))) for x in range(8)]
        return Owner(Block(8 + more, tuple(more + x for x in range(8)), ()), (*([(0, 0, 1, 0)] if more else []), *given))
    return Owners(8, tuple(one(i) for i in range(size)), blocks_of.below(1, size))


COUNTED: Final = (("CA27F.Union", "joint"), ("CA13H.Store", "tell"), ("CA18H.Lists", "total"), ("CA31G.OfBlocks", "mass"), ("CA29F.Weights", "fibre"))


def counted(program) -> list[str]:
    lines = ["what one request enters: joint blocks made (CA27F.Union.joint), conditions told to the store (CA13H.Store.tell), steps along lists of tuples to add up weights (CA18H.Lists.total),",
             "l the limits, e the mass of the listed union, d the limits for numbers, o the limits by the blocks' own weights, after the comparison",
             "family; engine | joint | tell | total | mass | fibre"]
    for name, engine, text, want in loads():
        answer, counts = program.work(text)
        if answer != want:
            fail(f"{name}, {engine}: {answer}; expected {want}")
        lines.append(f"{name}; {engine} | " + " | ".join(str(program.functions(counts, module).get(f, 0)) for module, f in COUNTED))
    return lines


HEADER: Final = ("family", "engine", "round", "milliseconds")


def saved(path: Path, raw: list[tuple[str, str, int, float]]) -> None:
    """Write the samples and read them again. The names of the cases have commas, so the reader must see the quotes."""
    rows = [HEADER, *raw]
    with path.open("w", newline="") as file:
        csv.writer(file).writerows(rows)
    with path.open(newline="") as file:
        again = list(csv.reader(file))
    if again != [[str(field) for field in row] for row in rows] or any(len(row) != len(HEADER) for row in again):
        fail(f"{path.name} has other samples or fields than were written")


def timed(program) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [*loads(), ("nothing", "-", "", "")]
    raw: list[tuple[str, str, int, float]] = []

    def once(text: str, want: str) -> float:
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=text, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if done.stdout.splitlines() != ([want] if text else []):
            fail(f"{text}: {done.stdout}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for name, engine, text, want in random.Random(number).sample(every, len(every)):
            taken = once(text, want)
            if number >= 0:
                raw.append((name, engine, number, taken))
    lines = [f"milliseconds for one request in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "family; engine | time | allocated | live"]
    for name, engine, text, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (name, engine)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input=text, capture_output=True, text=True, check=True)
        found = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{name}; {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {found['bytes allocated']} | {found['max_bytes_used']}")
    return "\n".join(lines) + "\n", raw


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" | "time" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name), command != "time")
        if command == "time":
            load = os.getloadavg()[0]
            text, raw = timed(program)
            text = f"processors {os.cpu_count()}, load before {load:.2f}\n{text}"
            (STUDY / "times.txt").write_text(text)
            saved(STUDY / "raw.csv", raw)
            print(text, end="")
            return
        report = "\n".join([*compared(program), *counted(program)]) + "\n"
    print(report, end="")
    recorded = STUDY / "recorded.txt"
    if command == "record":
        recorded.write_text(report)
    elif report != recorded.read_text():
        fail(f"this isn't what {recorded.name} says")


if __name__ == "__main__":
    main()
