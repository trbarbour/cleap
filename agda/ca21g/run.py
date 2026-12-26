#!/usr/bin/env python3
"""Step CA21G: the completion at a position, compiled. What is printed is compared with an account that lists the assignments,
sorts them by their own paths and shares no code with it, and what the program does is counted (doc/reports/REPORT-CA21G.md).
Run by hand; the study's check covers agda/clients/CA21G and agda/test/refused/CA21G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca21g/run.py check'     everything below, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca21g/run.py record'    the same, but write agda/ca21g/recorded.txt

The counting is GHC's own (`-fhpc`): each process writes down how often each function was entered. The Agda sources and the code
that Agda generates are not changed for it. No time is measured. Needs `agda` of the study's pin on the PATH, and works on a
copy.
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
from itertools import product
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca21g" / "recorded.txt"
MALFORMED: Final = ("s", "s 0 1", "s 0 1 1 0", "s 0 1 1 0 0", "s 0 1 2 0 0 0", "s 0 1 1 0 1 0 0", "s 0 1 1 0 0 2 0 0", "s 0 1 1 0 0 0 0", "c 0 1 1 0 0 0", "s 0 1 1 0 0 3")

type Fate = Literal["won", "lost", "halted"]
FATES: Final[tuple[Fate, ...]] = ("won", "lost", "halted")
PAST: Final = "out of range"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca21g: {message}")


@dataclass(frozen=True)
class Leaf:
    wins: bool


@dataclass(frozen=True)
class Draw:
    key: int
    left: "Tree"
    right: "Tree"


type Tree = Leaf | Draw


def written(t: Tree) -> list[int]:
    match t:
        case Leaf(wins):
            return [0 if wins else 1]
        case Draw(key, left, right):
            return [2, key, *written(left), *written(right)]


@dataclass(frozen=True)
class Query:
    fuel: int
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    tree: Tree

    def text(self, engine: str, place: int) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [place, self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and followed on its own, and then all are sorted by the bits that their paths paid
# for. Rows of the same path keep the table's order. It knows no blocks and no sizes.

@dataclass(frozen=True)
class Followed:
    fate: Fate
    route: tuple[tuple[int, int], ...]


def followed(t: Tree, value: Mapping[int, int], given: Mapping[int, int], fuel: int) -> Followed:
    route: dict[int, int] = {}
    while isinstance(t, Draw):
        if t.key not in given and t.key not in route:
            if len(route) == fuel:
                return Followed("halted", tuple(route.items()))
            route[t.key] = value[t.key]
        t = t.right if value[t.key] else t.left
    return Followed("won" if t.wins else "lost", tuple(route.items()))


@dataclass(frozen=True)
class Listed:
    row: tuple[int, ...]
    end: Followed

    def bits(self) -> str:
        return "".join(map(str, self.row))

    def text(self) -> str:
        return " ".join([self.bits(), self.end.fate, *(f"{k}:{b}" for k, b in self.end.route)])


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
            return Leaf(rng.random() < .5)
        return Draw(rng.randrange(4), tree(depth - 1), tree(depth - 1))

    words = ((0, 1, 2, 3), (3, 1, 0, 2), (0, 1, 0, 2, 3, 3), (1, 0), (2, 2, 1), ())
    presets: tuple[tuple[tuple[int, int], ...], ...] = ((), ((1, 1),), ((0, 0), (2, 1)), ((3, 0), (1, 0), (1, 1)))
    for _ in range(120):
        t = tree(4)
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


def build(root: Path) -> Program:
    for part in ("src", "clients", "ca21g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-fhpc", "Main.agda"], cwd=root / "ca21g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca21g" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked: list[tuple[Query, int]] = []
    selected: list[str] = []
    listed: list[str] = []
    lexicographic: list[str] = []
    fates = Counter[Fate]()
    queries = moved = 0
    for q in small(random.Random(21)):
        rows = table(q)
        paths = by_path(rows)
        queries += 1
        moved += rows != paths
        fates.update(r.end.fate for r in paths)
        for place in range(len(paths) + 2):
            asked.append((q, place))
            inside = place < len(paths)
            selected.append(f"{paths[place].text()} @{place}" if inside else PAST)
            listed.append(paths[place].text() if inside else PAST)
            lexicographic.append(paths[place].bits() if inside else PAST)
    every = program.path.parent / "all.tix"
    for engine, wanted in (("s", selected), ("l", listed)):
        for (q, place), got, want in zip(asked, program.ask([q.text(engine, k) for q, k in asked], every), wanted, strict=True):
            if got != want:
                fail(f"{q.text(engine, place)}: the program prints {got}; expected {want}")
    wrong = sum(got != want for got, want in zip(program.ask([q.text("x", k) for q, k in asked], every), lexicographic, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not (wrong and moved and all(fates[f] for f in FATES)):
        fail("the cases are too weak")
    return [f"compared: {queries} queries at each position and two past the end, {len(asked)} in all, by selection with the rank back, and in the list",
            *(f"  rows {f}: {fates[f]}" for f in FATES),
            f"  queries whose two orders differ: {moved}",
            f"noticed: the lexicographic selector, at {wrong} positions",
            f"refused: {len(MALFORMED)} malformed requests"]


# Two draws, the second key of the request and the last. Three paths, whatever the width.
def wide(width: int) -> Query:
    return Query(2, tuple(range(width)), (), Draw(1, Leaf(False), Draw(width - 1, Leaf(True), Leaf(True))))


def wide_row(width: int, place: int) -> str:
    """The row, its path and its rank, worked out for this one tree"""
    half = 2 ** (width - 1)
    route, rest, left = ((1, 0),), place, width - 1
    if place >= half:
        late = int(place >= half + half // 2)
        route, rest, left = ((1, 1), (width - 1, late)), place - half - late * (half // 2), width - 2
    free = iter(f"{rest:0{left}b}")
    fixed = dict(route)
    bits = "".join(str(fixed[k]) if k in fixed else next(free) for k in range(width))
    return " ".join([bits, "won" if len(route) == 2 else "lost", *(f"{k}:{b}" for k, b in route), f"@{place}"])


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: comparisons with a block's size, blocks (rank included), the list's own steps, and all functions",
             "of the solver that lists completions (CA15A.Solve, CA13H.Enumerate)",
             "keys, position | s: comparisons | blocks | solver | l: list steps | solver"]
    for width in (4, 8, 12, 64, 256):
        last = 2 ** width - 1
        for name, place in (("first", 0), ("middle", 2 ** (width - 1)), ("last", last)):
            want = wide_row(width, place)
            cells: list[str] = []
            for engine in "sl" if width <= 12 else "s":
                answer, text = program.work(wide(width).text(engine, place))
                if answer != (want if engine == "s" else want.rsplit(" ", 1)[0]):
                    fail(f"{width} keys, {name}: {answer}; expected {want}")
                own = program.functions(text, "CA21G.Position")
                solver = sum(sum(program.functions(text, module).values()) for module in ("CA15A.Solve", "CA13H.Enumerate"))
                if engine == "s":
                    comparisons = own["place'45'in"] + own["row'45'in"]
                    if solver or comparisons != width:
                        fail(f"{width} keys, {name}: {comparisons} comparisons, and the solver is entered {solver} times")
                    cells += [str(comparisons), str(own["block"]), str(solver)]
                else:
                    steps = program.functions(text, "CA21G.Exact")["_'33'_"]
                    if steps != place + 1:
                        fail(f"{width} keys, {name}: {steps} steps in the list; expected {place + 1}")
                    cells += [str(steps), str(solver)]
            lines.append(" | ".join([f"{width}, {name}", *cells, *([] if width <= 12 else ["not run"])]))
    return lines


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            pass
        case _:
            sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        program = build(Path(name))
        report = "\n".join([*compared(program), *counted(program)]) + "\n"
    print(report, end="")
    if command == "record":
        RECORDED.write_text(report)
    elif report != RECORDED.read_text():
        fail(f"this isn't what {RECORDED.name} says")


if __name__ == "__main__":
    main()
