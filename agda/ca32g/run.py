#!/usr/bin/env python3
"""Step CA32G: the mass of a pair of blocks as a product over free classes, compiled. The masses and limits are compared with an account
that lists the rows of each block and knows no classes, and for wide blocks with one that ties names together and lists
nothing. What the program does is counted and timed (doc/reports/REPORT-CA32G.md).
Run by hand; the study's check covers agda/clients/CA32G and agda/test/refused/CA32G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca32g/run.py check'   answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32g/run.py record'  the same, but write agda/ca32g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca32g/run.py time'    times: a warm-up and 7 rounds; writes times.txt and raw.csv

The blocks, the forests and the account from rows are those of agda/ca31g/run.py and what it loads. Needs `agda` of the study's
pin on the PATH, and works on a copy.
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
from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca32g"
ROUNDS: Final = 7
MALFORMED: Final = ("m", "m 1", "m 1 0 1", "m 1 0 1 2 3", "m 1 1 0 1 0 0 1", "m 1 1 1 1 0 0 1 2", "m 1 1 0 1 1 0 1 2", "q 1 0 1 2")

_spec = importlib.util.spec_from_file_location("ca31g_run", HERE / "ca31g" / "run.py")
assert _spec and _spec.loader
weighed = importlib.util.module_from_spec(_spec)
sys.modules["ca31g_run"] = weighed
_spec.loader.exec_module(weighed)
blocks_of, spaced = weighed.blocks_of, weighed.spaced
Block, Fixed, Related = blocks_of.Block, blocks_of.Fixed, blocks_of.Related

type Pairs = tuple[tuple[int, int], ...]
type Parents = tuple[int, ...]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca32g: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# Two accounts. A tuple is written with its last position first, and so are the pairs of weights.

@dataclass(frozen=True)
class Request:
    blocks: tuple[Block, ...]
    forest: Parents
    pairs: Pairs

    def text(self, engine: str) -> str:
        return " ".join(map(str, [engine, len(self.pairs), len(self.blocks), *(n for k, b in zip(self.forest, self.blocks) for n in (k, *b.numbers())), *(n for p in self.pairs for n in p)]))

    def by_rows(self) -> dict[str, str]:
        """CA31G's account, with the product as the weight of each tuple"""
        weights = tuple(math.prod(p[b] for p, b in zip(self.pairs, row)) for row in product((0, 1), repeat=len(self.pairs)))
        table = weighed.Table(len(self.pairs), self.blocks, self.forest, weights)
        found, images = table.answers(), [b.tuples() for b in self.blocks]
        return {"m": found["m"], "l": found["l"], "k": found["l"], "e": found["e"], "s": self.sizes([len(a & b) for a, b in combinations(images, 2)])}

    def sizes(self, shared: list[int]) -> str:
        """The names and conditions of a joint block are those of both, and one condition for each position. n tuples have log2 n classes."""
        both = list(combinations(self.blocks, 2))
        return spaced([sum(a.names + b.names for a, b in both), sum(len(a.says) + len(b.says) + len(self.pairs) for a, b in both), sum(n.bit_length() - 1 for n in shared if n), sum(shared)])

    def by_groups(self) -> dict[str, str]:
        """Names that depend on each other are in one group, of all blocks in question at once."""
        def of(*blocks: Block) -> tuple[int, int]:
            return grouped(blocks, self.pairs)

        edges = blocks_of.edges(self.forest)
        single, joined = sum(of(b)[0] for b in self.blocks), sum(of(self.blocks[a], self.blocks[b])[0] for a, b in edges)
        two = [of(a, b) for a, b in combinations(self.blocks, 2)]
        pairs = sum(m for m, _ in two)
        triples = sum(of(self.blocks[a], self.blocks[b], self.blocks[i])[0] for i in range(len(self.blocks)) for a, b in blocks_of.edges(self.forest[:i]))
        sums = [single, joined, pairs, triples, max(0, single + triples - pairs), max(0, single - joined)]
        return {"m": spaced(sums), "l": spaced(sums[4:]), "k": spaced(sums[4:]), "s": self.sizes([n for _, n in two])}


def grouped(blocks: Sequence[Block], pairs: Pairs) -> tuple[int, int]:
    """The mass of the tuples that all of these blocks show, and their number. The nodes are the positions, the names of each
    block, and the constant 0. Each group is walked through once, with a sign for each node."""
    links: dict[object, list[tuple[object, bool]]] = {("position", k): [] for k in range(len(pairs))} | {"zero": []}

    def link(a: object, b: object, differ: bool) -> None:
        links.setdefault(a, []).append((b, differ))
        links.setdefault(b, []).append((a, differ))

    for i, block in enumerate(blocks):
        for k, x in enumerate(block.selected):
            link(("position", k), (i, x), False)
        for c in block.says:
            if isinstance(c, Fixed):
                link((i, c.name), "zero", bool(c.bit))
            else:
                link((i, c.left), (i, c.right), bool(c.differ))
    signs: dict[object, bool] = {}
    mass = number = 1
    for root in ["zero", *(n for n in links if n != "zero")]:
        if root in signs:
            continue
        signs[root], group = False, [root]
        for node in group:                           # grows as it is walked
            for other, differ in links[node]:
                if other not in signs:
                    signs[other] = signs[node] ^ differ
                    group.append(other)
                elif signs[other] != signs[node] ^ differ:
                    return 0, 0
        seen = [(pairs[n[1]], signs[n]) for n in group if isinstance(n, tuple) and n[0] == "position"]
        if root == "zero":
            mass *= math.prod(p[s] for p, s in seen)
        elif seen:
            mass *= sum(math.prod(p[s ^ turned] for p, s in seen) for turned in (False, True))
            number *= 2
    return mass, number


# ---------------------------------------------------------------------------------------------------------------------

def requests(rng: random.Random) -> Iterator[Request]:
    for family in rng.sample(list(blocks_of.small(random.Random(32))), 3000):
        some = rng.choice(((1,), (0, 1, 2, 3), (0, 0, 1), tuple(range(1, 10))))
        yield Request(family.blocks, family.forest, tuple((rng.choice(some), rng.choice(some)) for _ in range(family.positions)))


def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca32g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={'-fhpc' if counting else '-rtsopts'}", "Main.agda"], cwd=root / "ca32g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return blocks_of.Program(root / "out" / "Main", root / "ca32g" / ".hpc")


def compared(program) -> list[str]:
    every = program.path.parent / "all.tix"
    asked = list(requests(random.Random(33)))
    want = [r.by_rows() for r in asked]
    for r, w in zip(asked, want):
        if any(got != w[engine] for engine, got in r.by_groups().items()):
            fail(f"{r}: the two accounts disagree")
    for engine in "mlkes":
        for r, w, got in zip(asked, want, program.ask([r.text(engine) for r in asked], every), strict=True):
            if got != w[engine]:
                fail(f"{r.text(engine)}: the program prints {got}; expected {w[engine]}")
    wrong = sum(got != w["l"] for w, got in zip(want, program.ask([r.text("w") for r in asked], every), strict=True))
    if refused := [(a, got) for a, got in zip(MALFORMED, program.ask(list(MALFORMED), every), strict=True) if got != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    seen = Counter[str]()
    for r, w in zip(asked, want):
        sums, tuples = list(map(int, w["m"].split())), int(w["s"].split()[3])
        seen["  a block shows one name at two positions"] += any(len(set(b.selected)) < len(b.selected) for b in r.blocks)
        seen["  a block has a name that isn't shown"] += any(len(set(b.selected)) < b.names for b in r.blocks)
        seen["  two names differ by a condition"] += any(isinstance(c, Related) and c.differ and c.left != c.right for b in r.blocks for c in b.says)
        seen["  a position has the weight 0 for one bit"] += any(0 in p for p in r.pairs)
        seen["  pairs have tuples in common, and all of these weigh 0"] += tuples > 0 == sums[2]
        seen["  no pair has a tuple in common"] += len(r.blocks) > 1 and tuples == 0
    if not wrong or not all(seen.values()):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(asked)} families of blocks with two weights for each position: the masses of blocks, edges, pairs and triples and both limits, as products and from lists, the mass of the union, and the sizes",
            *(f"{name}: {n}" for name, n in seen.items()), f"noticed: hidden classes count with the weights 1 and 1, other limits for {wrong} families", f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

def weights(positions: int) -> Pairs:
    return tuple((1 + k % 3, k % 4) for k in range(positions))


def tied(positions: int, i: int) -> Block:
    """As many hidden names as positions, each tied to a shown one, by its own signs in each block. Every fourth position follows the one before it."""
    half = tuple(Related(bool(i >> (x % 5) & 1), x, x + positions) for x in range(positions))
    return Block(2 * positions, tuple(range(positions, 2 * positions)), (*half, *(Related(False, positions + x, positions + x + 1) for x in range(0, positions - 1, 4))))


def loads() -> Iterator[tuple[str, str, str, str]]:
    """8 positions: CA30D's families. More positions can't be listed any more."""
    for size in (3, 10, 20):
        for name, family in ((f"{size} blocks with the same 256 tuples", blocks_of.same(size)), (f"{size} blocks, two images of 128 tuples in turn", blocks_of.in_turn(size, 2))):
            r = Request(family.blocks, family.forest, weights(8))
            want = r.by_groups()
            half = lambda bit: [v for v in product((0, 1), repeat=8) if bit is None or v[-1] == bit]
            union = sum(math.prod(p[b] for p, b in zip(r.pairs, v)) for v in half(None))
            for engine in "lkes" if size < 20 else "les":
                yield name, engine, r.text(engine), str(union) if engine == "e" else want[engine]
    for positions in (16, 32, 64):
        r = Request(tuple(tied(positions, i) for i in range(3)), blocks_of.below(1, 3), weights(positions))
        want = r.by_groups()
        for engine in "ls":
            yield f"3 blocks of {positions} positions", engine, r.text(engine), want[engine]


COUNTED: Final = (("CA27F.Union", "joint"), ("CA13H.Store", "tell"), ("CA18H.Lists", "total"), ("CA32G.Product", "seen'45'pair"), ("CA32G.Product", "others"), ("CA24K.Classes", "older"))


def counted(program) -> list[str]:
    lines = ["what one request enters: joint blocks made (CA27F.Union.joint), conditions told to the store (CA13H.Store.tell), steps along lists of tuples to add up weights (CA18H.Lists.total), and steps along the positions:",
             "for the weights of a class (CA32G.Product.seen-pair), for the table of the others (its others), and to put an older name in (CA24K.Classes.older). l the limits as products, k from lists, e the mass of the listed union",
             "family; engine | joint | tell | total | seen-pair | others | older"]
    sizes = ["over all pairs of a family: names of the joint blocks | their conditions | their free classes that are seen | their tuples | digits of the greatest limit"]
    greatest: dict[str, int] = {}
    for name, engine, text, want in loads():
        answer, counts = program.work(text)
        if answer != want:
            fail(f"{name}, {engine}: {answer}; expected {want}")
        if engine == "s":
            sizes.append(f"{name} | " + " | ".join(want.split()) + f" | {greatest[name]}")
            continue
        if engine == "l":
            greatest[name] = len(want.split()[1])
        lines.append(f"{name}; {engine} | " + " | ".join(str(program.functions(counts, module)[f]) for module, f in COUNTED))
    return [*lines, *sizes]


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
    every = [*(load for load in loads() if load[1] != "s"), ("nothing", "-", "", "")]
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
