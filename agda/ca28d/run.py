#!/usr/bin/env python3
"""Step CA28D: new results and kept paths in one pass, compiled. What is printed is compared with an account that lists the
assignments, follows each one anew for every amount of fuel and shares no code with it, and what the program does is counted and timed
(doc/reports/REPORT-CA28D.md).
Run by hand; the study's check covers agda/clients/CA28D and agda/test/refused/CA28D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28d/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28d/run.py record'         the same, but write agda/ca28d/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28d/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The counting is GHC's own (`-fhpc`): each process writes down how often each function was entered. The program that is timed is
built apart, without it. The Agda sources and the code that Agda generates are not changed. Needs `agda` of the study's pin on the
PATH, and works on a copy.
"""
import csv
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from ast import literal_eval
from collections import Counter
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass
from itertools import accumulate, pairwise, product
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca28d" / "recorded.txt"
MALFORMED: Final = ("c", "c 0", "c 0 1", "c 0 2 1", "c 0 1 1 1 0", "c 0 1 1 1 0 0", "c 0 1 1 2 0 0 0 7", "c 0 1 1 1 0 1 0 0 7", "c 0 1 1 1 0 0 2 0 0 7", "c 0 1 1 1 0 0 0 7 0", "q 0 1 1 1 0 0 0 7", "c 0 1 1 1 0 0 3")

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28d: {message}")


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
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    tree: Tree

    def text(self, engine: str, fuel: int, amounts: tuple[int, ...]) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [fuel, len(amounts), *amounts, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and followed on its own, with each amount of fuel. It keeps nothing between them.

@dataclass(frozen=True)
class Followed:
    fate: Fate
    value: int | None
    route: tuple[tuple[int, int], ...]

    def text(self) -> str:
        end = f"won={self.value}" if self.fate == "won" else self.fate
        return " ".join([end, *(f"{k}:{b}" for k, b in self.route)])


def followed(t: Tree, value: Mapping[int, int], given: Mapping[int, int], fuel: int) -> Followed:
    route: dict[int, int] = {}
    while isinstance(t, Draw):
        if t.key not in given and t.key not in route:
            if len(route) == fuel:
                return Followed("halted", None, tuple(route.items()))
            route[t.key] = value[t.key]
        t = t.right if value[t.key] else t.left
    return Followed("lost" if t.value is None else "won", t.value, tuple(route.items()))


def shown(rows: list[str]) -> str:
    return "".join(f"{row};" for row in rows)


def table(q: Query, fuel: int) -> list[Followed]:
    """In the lexicographic order of the rows"""
    given = dict(q.given)
    listed: list[Followed] = []
    for row in product((0, 1), repeat=len(q.keys)):
        value = dict(zip(q.keys, row, strict=True))
        if all(value[k] == b and given.get(k, b) == b for k, b in zip(q.keys, row, strict=True)):
            listed.append(followed(q.tree, given | value, given, fuel))
    return listed


@dataclass(frozen=True)
class Change:
    number: int
    end: Followed

    def text(self) -> str:
        return f"{self.number} {self.end.text()}"


def changed(old: list[Followed], new: list[Followed], *, settled: bool) -> list[Change]:
    """The halted rows that are settled now, or that aren't, in the order of the request"""
    return [Change(k, b) for k, (a, b) in enumerate(zip(old, new, strict=True)) if a.fate == "halted" and (b.fate != "halted") == settled]


def by_path(changes: list[Change]) -> list[Change]:
    return sorted(changes, key=lambda c: tuple(b for _, b in c.end.route))


def texts(changes: list[Change]) -> str:
    return shown([c.text() for c in changes])


def each_path(rows: Iterable[Followed]) -> list[Followed]:
    """The paths of some rows, each once, in the order of the paths"""
    return sorted(set(rows), key=lambda e: tuple(b for _, b in e.route))


def ends(paths: Iterable[Followed]) -> str:
    return shown([e.text() for e in paths])


def steps(parts: Iterable[str]) -> str:
    return "".join(f"{part}|" for part in parts)


def answers(q: Query, tables: list[list[Followed]], fuel: int, amounts: tuple[int, ...]) -> dict[str, str]:
    """What each small letter must print, from the tables for each amount of fuel"""
    at = [fuel, *accumulate(amounts, initial=fuel)][1:]
    news = [(changed(tables[f], tables[g], settled=True), changed(tables[f], tables[g], settled=False)) for f, g in pairwise(at)]
    new = [ends(each_path(c.end for c in settled)) for settled, _ in news]
    kept = [ends(each_path(e for e in tables[f] if e.fate == "halted")) for f in at]
    return {"c": steps(new), "k": kept[-1], "a": steps(f"{n}/{k}" for n, k in zip(new, kept[1:], strict=True)),
            "s": steps(f"{n.count(';')} {k.count(';')}" for n, k in zip(new, kept[1:], strict=True)),
            "u": steps(texts(by_path(settled)) for settled, _ in news),
            "b": steps(f"{texts(by_path(settled))}/{texts(by_path(longer))}" for settled, longer in news),
            "p": ends(tables[at[-1]]),
            "e": steps(ends(each_path(c.end for part in both for c in part)) for both in news)}


def covered(t: Tree, known: frozenset[int]) -> bool:
    return isinstance(t, Leaf) or (t.key in known and covered(t.left, known) and covered(t.right, known))


def small(rng: random.Random) -> Iterator[Query]:
    def tree(depth: int) -> Tree:
        if depth == 0 or rng.random() < .15:
            return Leaf(rng.choice((None, None, 7, 7, 8)))
        return Draw(rng.randrange(4), tree(depth - 1), tree(depth - 1))

    words = ((0, 1, 2, 3), (3, 1, 0, 2), (0, 1, 0, 2, 3, 3), (1, 0), (2, 2, 1), ())
    presets: tuple[tuple[tuple[int, int], ...], ...] = ((), ((1, 1),), ((0, 0), (2, 1)), ((3, 0), (1, 0)))
    for _ in range(60):
        t = tree(4)
        for keys, given in product(words, presets):
            if covered(t, frozenset(keys) | {k for k, _ in given}):
                yield Query(keys, given, t)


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
    for part in ("src", "clients", "ca28d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca28d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca28d" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

SEQUENCES: Final[tuple[tuple[int, ...], ...]] = ((), (0,), (1, 1, 1), (0, 2, 0, 1), (2, 1), (4,), (1, 0, 1, 2))
BOTH_WAYS: Final = "ckasub"


def compared(program: Program) -> list[str]:
    asked: list[tuple[Query, int, tuple[int, ...]]] = []
    wanted: list[dict[str, str]] = []
    seen = Counter[str]()
    queries = list(small(random.Random(28)))
    for q in queries:
        tables = [table(q, fuel) for fuel in range(7)]
        for fuel, amounts in product(range(3), SEQUENCES):
            asked.append((q, fuel, amounts))
            want = answers(q, tables, fuel, amounts)
            wanted.append(want)
            by_step = want["a"].split("|")[:-1]
            seen["sequences"] += 1
            seen["  with a new end"] += want["c"].count(";") > 0
            seen["  with an increase that finishes some paths and keeps others"] += any(not step.startswith("/") and not step.endswith("/") for step in by_step)
            seen["  with new units that finish nothing, though paths are kept"] += any(g > 0 and step.startswith("/") and step != "/" for g, step in zip(amounts, by_step, strict=True))
            seen["  with an increase of 0 while paths are kept"] += any(g == 0 and step != "/" for g, step in zip(amounts, by_step, strict=True))
            seen["  with fewer new ends than new rows"] += want["c"].count(";") < want["u"].count(";")
    every = program.path.parent / "all.tix"

    def ask(engine: str) -> list[str]:
        return program.ask([q.text(engine, fuel, amounts) for q, fuel, amounts in asked], every)

    for letter in wanted[0]:
        for engine in (letter, letter.upper()) if letter in BOTH_WAYS else (letter,):
            for (q, fuel, amounts), got, want in zip(asked, ask(engine), wanted, strict=True):
                if got != want[letter]:
                    fail(f"{q.text(engine, fuel, amounts)}: the program prints {got}; expected {want[letter]}")

    def noticed(engine: str, right: str) -> int:
        return sum(got != want[right] for got, want in zip(ask(engine), wanted, strict=True))

    old, order = noticed("x", "c"), noticed("y", "e")
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not old or not order or not all(seen.values()):
        fail("the cases are too weak")
    for one in loads():
        for letter, text in one.want.items():
            for engine in (letter, letter.upper()):
                if program.ask([one.text(engine)], every) != [text]:
                    fail(f"{one.name}, {engine}: another answer")
    totals = {letter: sum(want[letter].count(";") for want in wanted) for letter in "cub"}
    return [f"compared: {len(queries)} searches with {len(SEQUENCES)} sequences of increases from 3 amounts of fuel: six answers by both ways, two by the single pass alone",
            f"compared: {totals['c']} new ends, {totals['u']} rows with a result, {totals['b'] - totals['u']} rows with a longer route",
            f"compared: the {len(list(loads()))} larger requests that are counted or timed",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: the old list kept if nothing is new, in {old} sequences; kept paths put after the finished ones, in {order}",
            f"refused: {len(MALFORMED)} malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------
# Larger requests. Their answers come from a list of all paths, since the assignments are too many. A path with a route of
# more than `f` draws was halted at `f`.

def paths(t: Tree, fuel: int, route: tuple[tuple[int, int], ...] = ()) -> list[Followed]:
    if isinstance(t, Leaf):
        return [Followed("lost" if t.value is None else "won", t.value, route)]
    drawn = dict(route)
    if t.key in drawn:
        return paths(t.right if drawn[t.key] else t.left, fuel, route)
    if len(route) == fuel:
        return [Followed("halted", None, route)]
    return [*paths(t.left, fuel, (*route, (t.key, 0))), *paths(t.right, fuel, (*route, (t.key, 1)))]


def rows(width: int, path: Followed) -> list[str]:
    """For a request of the keys 0, 1, .. in this order"""
    drawn = dict(path.route)
    bits = [(drawn[k],) if k in drawn else (0, 1) for k in range(width)]
    return [f"{sum(b << (width - 1 - k) for k, b in enumerate(row))} {path.text()}" for row in product(*bits)]


@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    fuel: int
    amounts: tuple[int, ...]
    want: Mapping[str, str]

    def text(self, engine: str) -> str:
        return self.query.text(engine, self.fuel, self.amounts)


def load(name: str, width: int, t: Tree, fuel: int, amounts: tuple[int, ...], letters: str) -> Load:
    at = list(accumulate(amounts, initial=fuel))
    all_paths = [paths(t, f) for f in at]
    new = [[p for p in later if p.fate != "halted" and len(p.route) > f] for f, later in zip(at[:-1], all_paths[1:], strict=True)]
    kept = [[p for p in some if p.fate == "halted"] for some in all_paths]

    def listed(some: list[Followed]) -> str:
        return shown([row for p in some for row in rows(width, p)])

    def answer(letter: str) -> str:
        match letter:
            case "c":
                return steps(ends(n) for n in new)
            case "k":
                return ends(kept[-1])
            case "a":
                return steps(f"{ends(n)}/{ends(k)}" for n, k in zip(new, kept[1:], strict=True))
            case "s":
                return steps(f"{len(n)} {len(k)}" for n, k in zip(new, kept[1:], strict=True))
            case "u":
                return steps(listed(n) for n in new)
            case "b":
                return steps(f"{listed(n)}/{listed(k)}" for n, k in zip(new, kept[1:], strict=True))
            case _:
                fail(f"no answer for {letter}")

    return Load(name, Query(tuple(range(width)), (), t), fuel, amounts, {letter: answer(letter) for letter in letters})


def full(depth: int, key: int = 0) -> Tree:
    return Leaf(key) if key == depth else Draw(key, full(depth, key + 1), full(depth, key + 1))


def chain(width: int) -> Tree:
    """Each key is false for a value at once, or true to go on"""
    t: Tree = Leaf(5)
    for key in reversed(range(width)):
        t = Draw(key, Leaf(key), t)
    return t


def loads() -> Iterator[Load]:
    yield load("longer halt: 12 keys, full tree, 6 and then 5 times 1", 12, full(12), 6, (1,) * 5, "cksab")
    yield load("all settled: 12 keys, full tree, 2 and then 5 times 2", 12, full(12), 2, (2,) * 5, "cksaub")
    yield load("no new unit: 12 keys, full tree, 10 and then 8 times 0", 12, full(12), 10, (0,) * 8, "cksa")
    yield load("no increase at all: the same", 12, full(12), 10, (), "s")
    yield load("wide: 256 keys, one path goes on, 0 and then 32 times 1", 256, chain(256), 0, (1,) * 32, "cksa")


def counted(program: Program) -> list[str]:
    lines = ["what one request does. Asked for: c the new ends, k what is kept at last, a both of each increase, s how many of both, u rows with a result, b these and rows",
             "with a longer route. For each: how often a stopped path goes on (runs), draws and ends of the tree looked at below stopped paths (nodes),",
             "decisions looked up (decided, those for the first list and for numbers included), and calls for numbers (spots)",
             "request | asked for | way | runs | nodes | decided | spots"]
    for one in (one for one in loads() if one.amounts):
        for letter, want in one.want.items():
            for engine, way in ((letter, "one pass"), (letter.upper(), "CA26G")):
                answer, text = program.work(one.text(engine))
                if answer != want:
                    fail(f"{one.name}, {engine}: another answer")
                fused, own, landed = (program.functions(text, f"{module}") for module in ("CA28D.Fused", "CA28D.Program", "CA26G.Update"))
                first, _ = first_list(one)
                nodes = fused["events"] + landed["stops"] - first + program.functions(text, "CA20C.Ends")["ends"]
                runs = fused["onward"] + own["on'45'for'45'ends"] + own["on'45'for'45'stops"]
                cells = (runs, nodes, program.functions(text, "Kics.Runtime")["decided"], landed["spots"])
                lines.append(" | ".join([one.name, letter, way, *map(str, cells)]))
    return lines


def first_list(one: Load) -> tuple[int, int]:
    """Draws and ends that are looked at for the first list of stopped paths, and how many paths are in it"""
    def looked(t: Tree, fuel: int) -> int:
        return 1 if isinstance(t, Leaf) or fuel == 0 else 1 + looked(t.left, fuel - 1) + looked(t.right, fuel - 1)
    return looked(one.query.tree, one.fuel), sum(p.fate == "halted" for p in paths(one.query.tree, one.fuel))


# ---------------------------------------------------------------------------------------------------------------------
# Times

LIMIT: Final = 60.0
HEAP: Final = "2g"


@dataclass(frozen=True)
class Sample:
    elapsed: float
    allocated: float
    live: float


def timed(program: Path, requests: list[str], want: list[str], *options: str) -> Sample:
    with tempfile.TemporaryDirectory() as name:
        numbers = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{HEAP}", f"-t{numbers}", "--machine-readable", *options, "-RTS"], input="\n".join(requests),
                              capture_output=True, text=True, timeout=LIMIT)
        if done.returncode != 0 or done.stdout.splitlines() != want:
            fail(f"{requests[0]}: the timed program stopped or prints something else: {done.stderr}")
        table: dict[str, str] = dict(literal_eval("\n".join(numbers.read_text().splitlines()[1:])))
    return Sample(1000 * float(table["total_wall_seconds"]), int(table["bytes allocated"]) / 1e6, int(table["max_bytes_used"]) / 1e6)


def spread(values: list[float]) -> str:
    return f"{statistics.median(values):.2f} ({min(values):.2f}-{max(values):.2f})"


def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, list[str], list[str]]] = [("start and stop", "-", [], [])]
    for one in loads():
        for letter, answer in one.want.items():
            plan += [(one.name, engine, [one.text(engine)], [answer]) for engine in (letter, letter.upper())]
    taken: dict[tuple[str, str], list[Sample]] = {(name, engine): [] for name, engine, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "engine", "requests", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 5 % len(plan)
            for name, engine, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, engine].append(sample)
                    table.writerow([turn, name, engine, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1, which takes too long for rows")
    print("request | engine | requests | elapsed ms: median (range) | allocated MB | live MB")
    for name, engine, requests, want in plan:
        runs = taken[name, engine]
        live = "not measured" if engine in "uUbB" else f"{timed(program, requests, want, '-G1', '-A64k', '-F0.1').live:.2f}"
        print(f"{name} | {engine} | {len(requests)} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live}")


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
        case ["measure", number, file] if number.isdigit() and int(number) >= 5:
            with tempfile.TemporaryDirectory() as name:
                measured(build(Path(name), "-rtsopts").path, int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
