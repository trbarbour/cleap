#!/usr/bin/env python3
"""Step CA30T: three ways to answer many numbers of one request, and two rules that choose between them, compiled. What is printed is compared
with an account that makes every assignment and follows it on its own, and what the program does is counted and timed (doc/reports/REPORT-CA30T.md).
Run by hand; the study's check covers agda/clients/CA30T and agda/test/refused/CA30T only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30t/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30t/run.py record'         the same, but write agda/ca30t/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30t/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from functools import partial
from itertools import count, product
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca30t" / "recorded.txt"
MALFORMED: Final = ("b", "b 1", "b 1 0 1 1", "b 9 0 1 1 1 0 0 0 7 0 0", "b 1 0 1 1 1 0 0 0 7 1 0", "b 1 0 1 1 1 0 0 0 7 1 0 1 0 2", "b 1 0 1 1 1 0 0 0 7 1 0 1 0 3 0",
                    "b 1 0 1 1 1 0 1 0 2 0 7 0 0", "b 1 0 1 1 1 0 0 1 0 0 7 0 0", "b 1 0 1 1 1 0 0 0 7 0 0 0", "v 1 0 1 1 1 0 0 0 7 0 0", "w 32 9", "q 1 0 1 1 1 0 0 0 7 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30t: {message}")


type Term = Literal["0", "1"] | int


@dataclass(frozen=True)
class Guard:
    """Two terms that are equal, or different. A term is a constant bit, or a position of the block."""
    differ: bool
    left: Term
    right: Term

    def numbers(self) -> list[int]:
        return [int(self.differ), *(int(t) if isinstance(t, str) else 2 + t for t in (self.left, self.right))]

    def holds(self, drawn: tuple[int, ...]) -> bool:
        left, right = (int(t) if isinstance(t, str) else drawn[t] for t in (self.left, self.right))
        return (left != right) == self.differ


@dataclass(frozen=True)
class Block:
    name: int
    drawn: tuple[int, ...]
    guards: tuple[Guard, ...]


@dataclass(frozen=True)
class Split:
    key: int
    left: "Plan"
    right: "Plan"


type Plan = Block | Split


def written(p: Plan) -> list[int]:
    match p:
        case Block(name, drawn, guards):
            return [0, name, len(drawn), *drawn, len(guards), *(n for g in guards for n in g.numbers())]
        case Split(key, left, right):
            return [1, key, *written(left), *written(right)]


def keys_of(p: Plan) -> set[int]:
    return set(p.drawn) if isinstance(p, Block) else {p.key} | keys_of(p.left) | keys_of(p.right)


@dataclass(frozen=True)
class Query:
    fuel: int
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    plan: Plan

    def text(self, engine: str, wanted: Sequence[int]) -> str:
        decided = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [len(wanted), *wanted, self.fuel, len(self.keys), *self.keys, len(self.given), *decided, *written(self.plan)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and followed on its own. It knows no store, no numbers of blocks and no order but its own.

@dataclass(frozen=True)
class Listed:
    row: tuple[int, ...]
    block: Block
    drawn: tuple[int, ...]
    route: tuple[tuple[int, int], ...]

    def bits(self) -> str:
        return "".join(map(str, self.row))

    def bare(self) -> str:
        return f"{self.bits()} {self.block.name}:{''.join(map(str, self.drawn))}"

    def text(self, names: list[int]) -> str:
        """The route shows each key by its first place among the requested and the decided ones."""
        route = "".join(f"{names.index(k) if k in names else len(names)}{'+' if b else '-'}" for k, b in self.route)
        return f"{self.bits()} {route} {self.block.name}:{''.join(map(str, self.drawn))}"


def assignments(q: Query) -> Iterator[tuple[tuple[int, ...], dict[int, int]]]:
    """In the lexicographic order of the rows, with the value of each requested or decided key"""
    given = dict(reversed(q.given))
    for row in product((0, 1), repeat=len(q.keys)):
        value = dict(zip(q.keys, row, strict=True))
        if all(value[k] == b and given.get(k, b) == b for k, b in zip(q.keys, row, strict=True)):
            yield row, given | value


def passes(b: Block, value: Mapping[int, int]) -> bool:
    drawn = tuple(value.get(k, 0) for k in b.drawn)
    return all(g.holds(drawn) for g in b.guards)


def winners(q: Query) -> list[Listed]:
    listed: list[Listed] = []
    for row, value in assignments(q):
        paid = {k for k, _ in q.given}
        left, p = q.fuel, q.plan
        route: list[tuple[int, int]] = []
        while isinstance(p, Split) and left >= 0:
            if p.key not in paid:
                left -= 1
                paid.add(p.key)
                route.append((p.key, value.get(p.key, 0)))
            p = p.right if value.get(p.key, 0) else p.left
        if isinstance(p, Block) and left >= len(set(p.drawn) - paid) and passes(p, value):
            route += [(k, value.get(k, 0)) for k in dict.fromkeys(p.drawn) if k not in paid]
            listed.append(Listed(row, p, tuple(value.get(k, 0) for k in p.drawn), tuple(route)))
    return listed


def shown(rows: Iterable[str | None]) -> str:
    return "".join(f"{'-' if row is None else row};" for row in rows)


def small(rng: random.Random) -> Iterator[Query]:
    words = ((0, 1, 2, 3), (3, 1, 0, 2), (0, 1, 0, 2, 3, 3), (1, 0), (2, 2, 1), ())
    presets: tuple[tuple[tuple[int, int], ...], ...] = ((), ((1, 1),), ((0, 0), (2, 1)), ((3, 0), (1, 0), (1, 1)))

    def plan(depth: int, names: Iterator[int]) -> Plan:
        if depth and rng.random() < .8:
            return Split(rng.randrange(4), plan(depth - 1, names), plan(depth - 1, names))
        drawn = tuple(rng.randrange(4) for _ in range(rng.randrange(4)))

        def term() -> Term:
            return rng.randrange(len(drawn)) if drawn and rng.random() < .85 else rng.choice(("0", "1"))

        return Block(next(names), drawn, tuple(Guard(rng.random() < .5, term(), term()) for _ in range(rng.randrange(3))))

    for _ in range(60):
        p = plan(3, count())
        yield from (Query(fuel, keys, given, p) for keys, given in product(words, presets) for fuel in (1, 2, 3, 5))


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
    for part in ("src", "clients", "ca30t"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca30t", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca30t" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def names_of(q: Query) -> list[int]:
    return [*q.keys, *(k for k, _ in q.given)]


@dataclass(frozen=True)
class Limits:
    few: int
    part: int
    held: int

    def text(self) -> str:
        return f"{self.few} {self.part} {self.held}"


USUAL: Final = Limits(32, 65536, 32)


def ends_of(q: Query) -> int:
    """How many ends the search has, stopped ones too. A block draws all its keys before it looks at a guard."""
    def go(p: Plan, known: Mapping[int, int], fuel: int) -> int:
        if isinstance(p, Block):
            still = len(set(p.drawn) - known.keys())
            return 1 << min(still, fuel)
        if p.key in known:
            return go(p.right if known[p.key] else p.left, known, fuel)
        return go(p.left, {**known, p.key: 0}, fuel - 1) + go(p.right, {**known, p.key: 1}, fuel - 1) if fuel else 1
    return go(q.plan, dict(reversed(q.given)), q.fuel)  # the first decision on a key counts


def covered(q: Query) -> bool:
    return keys_of(q.plan) <= {*q.keys, *(k for k, _ in q.given)}


def choice(q: Query, numbers: Sequence[int], rows: int, u: Limits) -> str:
    """What the two rules should choose, worked out apart from the program"""
    there = [k for k in numbers if k < rows]
    first = "b" if len(there) <= u.few or (max(there) - min(there)) * u.part < rows else "r"
    return first + ("s" if ends_of(q) <= u.held and covered(q) else first)


def compared(program: Program) -> list[str]:
    rng = random.Random(1202)
    asked: list[tuple[Query, list[int], Limits]] = []
    wanted: list[str] = []
    choices: list[str] = []
    seen = Counter[str]()
    for q in small(random.Random(1202)):
        rows = winners(q)
        whole = len(rows)
        # Numbers in no order, with repeats, and often one past the end as the last one
        numbers = [rng.randrange(whole + 1) for _ in range(rng.randrange(9))] + [whole + rng.randrange(3)] * rng.randrange(2)
        u = Limits(rng.randrange(6), rng.randrange(1, 5), rng.choice((0, 3, 8, 40)))
        picked = [rows[k] if k < whole else None for k in numbers]
        asked.append((q, numbers, u))
        wanted.append(shown(r.text(names_of(q)) if r else None for r in picked))
        choices.append(choice(q, numbers, whole, u))
        seen["queries"] += 1
        seen["  with a number twice"] += len(set(numbers)) < len(numbers)
        seen["  with a number past the end as the last of several"] += len(picked) > 1 and picked[-1] is None and any(picked)
        seen["  with numbers that aren't in rising order"] += numbers != sorted(numbers)
        seen["  that don't cover the plan"] += not covered(q)
        seen["numbers"] += len(numbers)
        for way, name in (("bb", "together by both rules"), ("rr", "one by one by both rules"), ("bs", "together, or by the search"), ("rs", "one by one, or by the search")):
            seen[f"  chosen: {name}"] += choices[-1] == way
    every = program.path.parent / "all.tix"

    def ask(engine: str) -> list[str]:
        return program.ask([q.text(f"{engine} {u.text()}" if engine in "wvz" else engine, numbers) for q, numbers, u in asked], every)

    searched = [want if covered(q) else "not covered" for (q, _, _), want in zip(asked, wanted, strict=True)]
    for engine, expected in (("s", searched), ("r", wanted), ("b", wanted), ("w", wanted), ("v", wanted), ("z", choices)):
        for (q, numbers, u), got, want in zip(asked, ask(engine), expected, strict=True):
            if got != want:
                fail(f"{q.text(engine, numbers)}, limits {u.text()}: the program prints {got}; expected {want}")
    wrong = [sum(got != want for got, want in zip(ask(engine), wanted, strict=True)) for engine in "xy"]
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not all(wrong) or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} queries: the three ways, the two rules with limits of all sizes, and what the rules choose",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: the search without the check, in {wrong[0]} queries; repeats left out, in {wrong[1]}",
            f"refused: {len(MALFORMED)} malformed requests"]


@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    numbers: list[int]
    engines: str
    chosen: str
    want: str


def comb(width: int, splits: int) -> Query:
    """Splits on the last keys of the request, in a full tree, so that the blocks take turns at every row. Each block draws the
    first four keys and wants the first two to differ. The other keys are asked by nobody."""
    names = count()

    def plan(keys: tuple[int, ...]) -> Plan:
        if not keys:
            return Block(next(names), (0, 1, 2, 3), (Guard(True, 0, 1),))
        return Split(keys[0], plan(keys[1:]), plan(keys[1:]))
    return Query(splits + 4, tuple(range(width)), (), plan(tuple(range(width - splits, width))))


def route_of(row: str, keys: Iterable[int]) -> str:
    return "".join(f"{key}{'+' if row[key] == '1' else '-'}" for key in keys)


def comb_row(width: int, splits: int, k: int) -> str:
    """Worked out for this plan, with the route and without: the first key decides the second, and the last bits are the block."""
    digits = f"{k:0{width - 1}b}"
    row = digits[0] + str(1 - int(digits[0])) + digits[1:]
    label = f"{int(row[width - splits:] or "0", 2)}:{row[:4]}"
    return f"{row} {route_of(row, (*range(width - splits, width), *range(4)))} {label}"


def deep(width: int, splits: int) -> Query:
    """The same, but each block draws all other keys. So the search has very many paths."""
    names = count()
    inner = tuple(range(width - splits))

    def plan(keys: tuple[int, ...]) -> Plan:
        if not keys:
            return Block(next(names), inner, (Guard(True, 0, 1),))
        return Split(keys[0], plan(keys[1:]), plan(keys[1:]))
    return Query(width, tuple(range(width)), (), plan(tuple(range(width - splits, width))))


def deep_row(width: int, splits: int, k: int) -> str:
    row = comb_row(width, splits, k).split()[0]
    label = f"{int(row[width - splits:] or "0", 2)}:{row[:width - splits]}"
    return f"{row} {route_of(row, (*range(width - splits, width), *range(width - splits)))} {label}"


def loads() -> Iterator[Load]:
    rng = random.Random(30)

    def mixed(numbers: Iterable[int]) -> list[int]:
        """In no order"""
        return rng.sample(ordered := list(numbers), len(ordered))

    for name, query, row, small_search in (("64 keys, 1 block, 16 ends", comb(64, 0), partial(comb_row, 64, 0), True),
                                           ("256 keys, 2 blocks, 32 ends", comb(256, 1), partial(comb_row, 256, 1), True),
                                           ("64 keys, 32 blocks, 512 ends", comb(64, 5), partial(comb_row, 64, 5), True),
                                           ("64 keys, 4 blocks, 2^64 ends", deep(64, 2), partial(deep_row, 64, 2), False)):
        whole = 2 ** (len(query.keys) - 1)
        middle = whole // 2
        near = list(range(middle - 64, middle + 64))
        for what, numbers in (("1 row", [middle]),
                              ("16 far apart", mixed(whole // 16 * i + 5 * i % 7 for i in range(16))),
                              ("128 neighbours, each twice, then a miss", [*mixed(near + near), whole]),
                              ("256 far apart, then a miss", [*mixed(whole // 256 * i + 5 * i % 7 for i in range(256)), whole]),
                              ("255 neighbours and row 0", mixed([0, *range(middle - 127, middle + 128)])),
                              ("1 row 256 times", [middle] * 256),
                              ("256 misses", [whole + i for i in range(256)])):
            want = shown(row(k) if k < whole else None for k in numbers)
            chosen = choice(query, numbers, whole, USUAL) if small_search else 2 * choice(query, numbers, whole, Limits(USUAL.few, USUAL.part, 0))[0]
            yield Load(f"{name}, {what}", query, numbers, "srbwv" if small_search else "rbwv", chosen, want)


def text_of(item: Load, engine: str) -> str:
    return item.query.text(f"{engine} {USUAL.text()}" if engine in "wvz" else engine, item.numbers)


def counted(program: Program) -> list[str]:
    lines = ["what one request does. By the blocks: labels looked through (going), and draws followed (draws). By the search: paths looked at to make a side (halving). For",
             "the rule: numbers read (read), and keys of the request looked at to find those of the plan (sought). All: steps through decisions and routes (decided).",
             "Engines: s by the search, r one by one, b together, w the rule without the search, v the rule with it. The choice of w and of v follows the request",
             "request | chosen | engine | going | draws | halving | read | sought | decided"]
    every = program.path.parent / "all.tix"
    for item in loads():
        if (chosen := program.ask([text_of(item, "z")], every)[0]) != item.chosen:
            fail(f"{item.name}: the rules choose {chosen}; expected {item.chosen}")
        for engine in item.engines:
            answer, ticks = program.work(text_of(item, engine))
            if answer != item.want:
                fail(f"{item.name}, {engine}: {answer}; expected {item.want}")
            here = program.functions(ticks, "CA30T.Switch")
            cells = (program.functions(ticks, "CA27P.Merge")["going"], program.functions(ticks, "CA20C.Assign")["fateC"] + program.functions(ticks, "CA30H.Batch")["fatesC"],
                     program.functions(ticks, "CA25F.Select")["kept'45'one"], here["extent'45'of"], here["place'45'of"], program.functions(ticks, "Kics.Runtime")["decided"])
            lines.append(" | ".join([item.name, chosen, engine, *map(str, cells)]))
    return lines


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
    for item in loads():
        for engine in item.engines:
            plan.append((item.name, engine, [text_of(item, engine)], [item.want]))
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
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | engine | requests | elapsed ms: median (range) | allocated MB | live MB")
    for name, engine, requests, want in plan:
        runs = taken[name, engine]
        live = timed(program, requests, want, "-G1", "-A64k", "-F0.1").live
        print(f"{name} | {engine} | {len(requests)} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live:.2f}")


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
