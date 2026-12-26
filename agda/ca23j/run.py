#!/usr/bin/env python3
"""Step CA23J: an order of the request that puts the rows of all paths in the order of the table, compiled. What is printed is
compared with an account that tries every order of the request, lists the rows each time and shares no code with it, and what the
program does is counted (doc/reports/REPORT-CA23J.md). Run by hand; the study's check covers agda/clients/CA23J and
agda/test/refused/CA23J only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca23j/run.py check'     answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23j/run.py record'    the same, but write agda/ca23j/recorded.txt

The counting is GHC's own (`-fhpc`): each process writes down how often each function was entered. The Agda sources and the code that
Agda generates are not changed. Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from itertools import permutations, product
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca23j" / "recorded.txt"
MALFORMED: Final = ("c", "c 0 1", "c 1 1 0", "c 1 1 0 0", "c 1 2 0 0 0 7", "c 1 1 0 1 0 0 7", "c 1 1 0 0 2 0 0 7", "c 1 1 0 0 0 7 0", "c 1 1 0 0 0", "o 1 1 0 0 0 7")

type Fate = Literal["won", "lost", "halted"]
NONE: Final = "none"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca23j: {message}")


@dataclass(frozen=True)
class Leaf:
    value: int | None


@dataclass(frozen=True)
class Draw:
    key: int
    left: "Tree"
    right: "Tree"


type Tree = Leaf | Draw


def written(t: Tree) -> list[int]:
    match t:
        case Leaf(value):
            return [1] if value is None else [0, value]
        case Draw(key, left, right):
            return [2, key, *written(left), *written(right)]


@dataclass(frozen=True)
class Query:
    fuel: int
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    tree: Tree

    def text(self, engine: str) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and followed on its own, and then all are sorted by the bits that their paths paid
# for. Rows of the same path keep the table's order. It knows no blocks and no sizes.

@dataclass(frozen=True)
class Followed:
    fate: Fate
    value: int | None
    route: tuple[tuple[int, int], ...]


def followed(t: Tree, value: Mapping[int, int], given: Mapping[int, int], fuel: int) -> Followed:
    route: dict[int, int] = {}
    while isinstance(t, Draw):
        if t.key not in given and t.key not in route:
            if len(route) == fuel:
                return Followed("halted", None, tuple(route.items()))
            route[t.key] = value[t.key]
        t = t.right if value[t.key] else t.left
    return Followed("lost" if t.value is None else "won", t.value, tuple(route.items()))


@dataclass(frozen=True)
class Listed:
    row: tuple[int, ...]
    end: Followed


def table(q: Query) -> list[Listed]:
    """In the lexicographic order of the rows"""
    given = dict(q.given)
    listed: list[Listed] = []
    for row in product((0, 1), repeat=len(q.keys)):
        value = dict(zip(q.keys, row, strict=True))
        if all(value[k] == b and given.get(k, b) == b for k, b in zip(q.keys, row, strict=True)):
            listed.append(Listed(row, followed(q.tree, given | value, given, q.fuel)))
    return listed


def by_path(rows: list[Listed]) -> list[Listed]:
    return sorted(rows, key=lambda r: tuple(b for _, b in r.end.route))


def covered(t: Tree, known: frozenset[int]) -> bool:
    return isinstance(t, Leaf) or (t.key in known and covered(t.left, known) and covered(t.right, known))


def small(rng: random.Random) -> Iterator[Query]:
    def tree(depth: int) -> Tree:
        if depth == 0 or rng.random() < .15:
            return Leaf(rng.choice((None, None, 7, 7, 8)))
        return Draw(rng.randrange(4), tree(depth - 1), tree(depth - 1))

    def level(depth: int) -> Tree:
        """One key for each depth, here and there with an early end, so that an order exists often."""
        keys = rng.sample(range(4), 4)

        def below(d: int) -> Tree:
            if d == depth or d and rng.random() < .25:
                return Leaf(rng.choice((None, 7, 8)))
            return Draw(keys[d], below(d + 1), below(d + 1))

        return below(0)

    words = ((0, 1, 2, 3), (3, 1, 0, 2), (2, 0, 3, 0, 1), (1, 0), (2, 2, 1), ())
    presets: tuple[tuple[tuple[int, int], ...], ...] = ((), ((1, 1),), ((0, 0), (2, 1)), ((3, 0), (1, 0), (1, 1)))
    for n in range(240):
        t = tree(1 + n % 4) if n % 2 else level(4)
        for keys, given in product(words, presets):
            # The latest decision on a key comes first, and the first one counts.
            settled = tuple(dict(reversed(given)).items())
            if covered(t, frozenset(keys) | {k for k, _ in given}):
                yield from (Query(fuel, keys, settled, t) for fuel in range(5))


# ---------------------------------------------------------------------------------------------------------------------
# The program, and what one run of it does

@dataclass(frozen=True)
class Program:
    path: Path
    mixes: Path

    def ask(self, requests: list[str], counts: Path) -> list[str]:
        counts.unlink(missing_ok=True)
        done = subprocess.run([str(self.path)], input="\n".join(requests), capture_output=True, text=True, timeout=600,
                              env={**os.environ, "HPCTIXFILE": str(counts)}, cwd=self.path.parent)
        if done.returncode != 0:
            fail(f"the program stopped: {done.stderr}")
        answers = done.stdout.splitlines()
        if len(answers) != len(requests):
            fail(f"{len(requests)} requests, {len(answers)} lines")
        return answers

    def functions(self, counts: str, module: str) -> dict[str, int]:
        """How often each function of the generated module was entered."""
        name = f"MAlonzo.Code.{module}"
        boxes = re.findall(r"\(\d+:\d+-\d+:\d+,(\w+ (?:\[[^]]*\]|\w+)|\w+)", (self.mixes / f"{name}.mix").read_text())
        ticks = re.search(rf'TixModule "{re.escape(name)}" \d+ (\d+) \[([\d,]*)\]', counts)
        if not ticks or int(ticks[1]) != len(boxes):
            fail(f"the counts of {module} can't be read")
        entered = Counter[str]()
        for box, n in zip(boxes, ticks[2].split(","), strict=True):
            if found := re.fullmatch(r'''TopLevelBox \["(?:du|d)_([\w']+?)_\d+"\]''', box):
                entered[found[1]] += int(n)
        return entered

    def work(self, request: str) -> tuple[str, str]:
        counts = self.path.parent / "one.tix"
        answer = self.ask([request], counts)[0]
        return answer, counts.read_text()


def build(root: Path, flag: str) -> Program:
    for part in ("src", "clients", "ca23j"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca23j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca23j" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def in_order(q: Query, keys: tuple[int, ...]) -> bool:
    """Are the rows path after path the table, if the request names the keys in this order?"""
    rows = table(Query(q.fuel, keys, q.given, q.tree))
    return [r.row for r in by_path(rows)] == [r.row for r in rows]


def read(answer: str) -> tuple[int, ...]:
    return tuple(int(key) for key in answer.split(";")[:-1])


def compared(program: Program) -> list[str]:
    asked = list(small(random.Random(23)))
    every = program.path.parent / "all.tix"
    seen = Counter[str]()
    first_path = 0
    known: dict[Query, tuple[int, ...] | None] = {}
    chosen = program.ask([q.text("c") for q in asked], every)
    for q, got, left in zip(asked, chosen, program.ask([q.text("f") for q in asked], every), strict=True):
        some = next((keys for keys in sorted(set(permutations(q.keys))) if in_order(q, keys)), None)
        known[q] = some
        if got == NONE:
            if some is not None:
                fail(f"{q.text('c')}: the program says that there is no order, and {some} is one")
        elif sorted(read(got)) != sorted(q.keys) or not in_order(q, read(got)):
            fail(f"{q.text('c')}: the program gives {got}")
        seen["with an order"] += got != NONE
        seen["  the request was in order as it stood"] += in_order(q, q.keys)
        seen["  the request had to be changed"] += got != NONE and not in_order(q, q.keys)
        seen["without any order"] += got == NONE
        seen["  though the results rise or stay equal"] += got == NONE and (values := [r.end.value or 0 for r in by_path(table(q)) if r.end.fate == "won"]) == sorted(values)
        first_path += not in_order(q, read(left)) and some is not None
    for q in asked:
        if q.fuel and known[q] is not None and known[less := Query(q.fuel - 1, q.keys, q.given, q.tree)] is None:
            fail(f"{less.text('c')}: no order, and with one unit more there is one")
        seen["an order is lost with one unit more"] += q.fuel > 0 and known[q] is None and known[Query(q.fuel - 1, q.keys, q.given, q.tree)] is not None
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not first_path or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} requests, with every order of their keys",
            *(f"  {name}: {amount}" for name, amount in seen.items()),
            f"noticed: the order of the first path alone, at {first_path} requests that have an order",
            f"refused: {len(MALFORMED)} malformed requests"]


# A comb draws its keys one after the other, and each succeeds at once if it is false. A full tree has all combinations.
def comb(keys: tuple[int, ...]) -> Tree:
    tree: Tree = Leaf(None)
    for key in reversed(keys):
        tree = Draw(key, Leaf(7), tree)
    return tree


def full(keys: tuple[int, ...]) -> Tree:
    if not keys:
        return Leaf(7)
    below = full(keys[1:])
    return Draw(keys[0], below, below)


def split(keys: tuple[int, ...], late: tuple[int, int]) -> Tree:
    """A full tree on the keys, but the last draw is on another key on the last path."""
    def below(d: int, last: bool) -> Tree:
        if d == len(keys):
            deep = late[1] if last else late[0]
            return Draw(deep, Leaf(7), Leaf(8))
        return Draw(keys[d], below(d + 1, False), below(d + 1, last))

    return below(0, True)


@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    want: str


def loads() -> Iterator[Load]:
    def load(name: str, width: int, drawn: tuple[int, ...], tree: Tree, found: bool) -> Load:
        rest = tuple(key for key in range(width) if key not in drawn)
        return Load(name, Query(len(drawn), tuple(range(width)), (), tree), "".join(f"{key};" for key in drawn + rest) if found else NONE)

    for width, depth in ((8, 4), (16, 8), (64, 8)):
        drawn = tuple(range(width - 1, width - 1 - depth, -1))
        yield load(f"{width} keys, the last {depth} drawn in a full tree, backwards", width, drawn, full(drawn), True)
    for width, teeth in ((64, 16), (64, 64)):
        drawn = tuple(range(width - 1, width - 1 - teeth, -1))
        yield load(f"{width} keys, the last {teeth} drawn in a row, backwards", width, drawn, comb(drawn), True)
    for width, depth in ((8, 4), (16, 8), (64, 8)):
        drawn = tuple(range(depth - 1))
        yield load(f"{width} keys, {depth} draws in a full tree, only the last path differs", width, (*drawn, depth), split(drawn, (depth, depth + 1)), False)


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: steps of the search for the order (levels), pairs of keys put side by side (joined), and keys passed",
             "while the request is put in order (sink)", "request | levels | joined | sink | answer"]
    for load in loads():
        answer, text = program.work(load.query.text("c"))
        if answer != load.want:
            fail(f"{load.name}: {answer}; expected {load.want}")
        choose, front = program.functions(text, "CA23J.Choose"), program.functions(text, "CA23J.Front")
        lines.append(" | ".join([load.name, *map(str, (choose["levels"], choose["joined"], front["sink"])), "none" if answer == NONE else "an order"]))
    return lines


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = build(Path(name), "-fhpc")
                report = "\n".join([*compared(program), *counted(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
