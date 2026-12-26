#!/usr/bin/env python3
"""Step CA21E: the counts of winning, losing and halted assignments, compiled. What is printed is compared with an account that
lists every assignment and shares no code with it, and what the program does is counted (doc/reports/REPORT-CA21E.md). Run by
hand; the study's check covers agda/clients/CA21E and agda/test/refused/CA21E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca21e/run.py check'     everything below, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca21e/run.py record'    the same, but write agda/ca21e/recorded.txt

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
from collections.abc import Callable, Iterator, Mapping
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca21e" / "recorded.txt"
MALFORMED: Final = ("c", "c 1", "c 1 1 0", "c 1 1 0 0", "c 1 2 0 0 0", "c 1 1 0 1 0 0", "c 1 1 0 0 2 0 0", "c 1 1 0 0 0 0", "x 1 1 0 0 0", "c 1 1 0 0 3")

type Fate = Literal["won", "lost", "halted"]
FATES: Final[tuple[Fate, ...]] = ("won", "lost", "halted")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca21e: {message}")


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

    def text(self, engine: str) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and followed on its own. It knows no ends, routes or weights.

def followed(t: Tree, value: Mapping[int, int], given: Mapping[int, int], fuel: int) -> Fate:
    paid: set[int] = set()
    while isinstance(t, Draw):
        if t.key not in given and t.key not in paid:
            if len(paid) == fuel:
                return "halted"
            paid.add(t.key)
        t = t.right if value[t.key] else t.left
    return "won" if t.wins else "lost"


def enumerated(q: Query) -> Counter[Fate]:
    given = dict(q.given)
    different = sorted(set(q.keys))
    fates = Counter[Fate]()
    for bits in product((0, 1), repeat=len(different)):
        value = dict(zip(different, bits, strict=True))
        if all(given.get(k, b) == b for k, b in value.items()):
            fates[followed(q.tree, given | value, given, q.fuel)] += 1
    return fates


def covered(t: Tree, known: frozenset[int]) -> bool:
    return isinstance(t, Leaf) or (t.key in known and covered(t.left, known) and covered(t.right, known))


def printed(fates: Mapping[Fate, int]) -> str:
    return " ".join(str(fates.get(f, 0)) for f in FATES)


# Weights that are wrong in one thing each. The cases have to notice them.
def by_ends(q: Query, weigh: Callable[[Query, dict[int, int]], int]) -> Counter[Fate]:
    fates = Counter[Fate]()

    def walk(t: Tree, route: dict[int, int], fuel: int) -> None:
        known = dict(q.given) | route
        while isinstance(t, Draw) and t.key in known:
            t = t.right if known[t.key] else t.left
        if isinstance(t, Leaf):
            fates["won" if t.wins else "lost"] += weigh(q, route)
        elif fuel == 0:
            fates["halted"] += weigh(q, route)
        else:
            walk(t.left, route | {t.key: 0}, fuel - 1)
            walk(t.right, route | {t.key: 1}, fuel - 1)

    walk(q.tree, {}, q.fuel)
    return fates


FAULTS: Final[dict[str, Callable[[Query, dict[int, int]], int]]] = {
    "each end counts once": lambda q, r: 1,
    "a repeated key counts twice": lambda q, r: 2 ** sum(k not in r and k not in dict(q.given) for k in q.keys),
    "the presets are forgotten": lambda q, r: 2 ** len(set(q.keys) - set(r)),
    "the route is forgotten": lambda q, r: 2 ** len(set(q.keys) - set(dict(q.given))),
}


def small(rng: random.Random) -> Iterator[Query]:
    def tree(depth: int) -> Tree:
        if depth == 0 or rng.random() < .15:
            return Leaf(rng.random() < .5)
        return Draw(rng.randrange(4), tree(depth - 1), tree(depth - 1))

    words = ((0, 1, 2, 3), (3, 1, 0, 2), (0, 1, 0, 2, 3, 3), (1, 0), (2, 2, 1), ())
    presets: tuple[tuple[tuple[int, int], ...], ...] = ((), ((1, 1),), ((0, 0), (2, 1)), ((3, 0), (1, 0), (1, 1)))
    for _ in range(600):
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
    for part in ("src", "clients", "ca21e"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-fhpc", "Main.agda"], cwd=root / "ca21e", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca21e" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    queries = list(small(random.Random(21)))
    wanted = [enumerated(q) for q in queries]
    noticed = {name: sum(printed(by_ends(q, weigh)) != printed(want) for q, want in zip(queries, wanted, strict=True)) for name, weigh in FAULTS.items()}
    for engine in "ct":
        for q, got, want in zip(queries, program.ask([q.text(engine) for q in queries], program.path.parent / "all.tix"), wanted, strict=True):
            if got != printed(want):
                fail(f"{q.text(engine)}: the program prints {got}; expected {printed(want)}")
    if refused := [line for line in program.ask(list(MALFORMED), program.path.parent / "all.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    present = {f"with {f} assignments": sum(want[f] > 0 for want in wanted) for f in FATES} | {"with all three": sum(all(want[f] for f in FATES) for want in wanted)}
    for name, amount in {**present, **noticed}.items():
        if amount == 0:
            fail(f"the cases have nothing for: {name}")
    return [f"compared: {len(queries)} queries, by the weights and by the listed table",
            *(f"  {name}: {amount}" for name, amount in present.items()),
            *(f"noticed: {name}, at {amount} queries" for name, amount in noticed.items()),
            f"refused: {len(MALFORMED)} malformed requests"]


# One failure, and two answers below a second draw. Three ends, whatever the width.
def wide(width: int, fuel: int) -> Query:
    return Query(fuel, tuple(range(width)), (), Draw(1, Leaf(False), Draw(width - 1, Leaf(True), Leaf(True))))


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: weights, two^, and all functions of the solver that lists completions (CA15A.Solve, CA13H.Enumerate)",
             "keys fuel | won lost halted | c: ends weighted | multiplications | solver | t: rows added | solver"]
    for width, fuel in ((4, 2), (8, 2), (12, 2), (12, 1), (64, 2), (256, 2)):
        q = wide(width, fuel)
        half = 2 ** (width - 1)
        want = printed({"won": half, "lost": half} if fuel == 2 else {"lost": half, "halted": half})
        cells = []
        for engine in "ct" if width <= 12 else "c":
            answer, text = program.work(q.text(engine))
            if answer != want:
                fail(f"{q.text(engine)}: {answer}; expected {want}")
            own = program.functions(text, "CA21E.Fates")
            solver = sum(sum(program.functions(text, module).values()) for module in ("CA15A.Solve", "CA13H.Enumerate"))
            if engine == "c":
                ends = fuel + 1
                steps = 2 * (width - 1) if fuel == 1 else (width - 1) + 2 * (width - 2)
                if (own["weight"], own["two'94'"], solver) != (ends, ends + steps, 0):
                    fail(f"{width} keys: entered {own}, solver {solver}; expected {ends} weights, {ends + steps} powers and no solver")
                cells += [str(ends), str(steps), str(solver)]
            else:
                if own["add"] != 2 ** width or solver < 2 ** width:
                    fail(f"{width} keys: the control adds {own['add']} rows and enters the solver {solver} times")
                cells += [str(own["add"]), str(solver)]
        lines.append(" | ".join([f"{width} {fuel}", want, *cells, *([] if width <= 12 else ["not run", ""])]).rstrip(" |"))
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
