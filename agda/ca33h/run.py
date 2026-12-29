#!/usr/bin/env python3
"""Step CA33H: kept levels of halved blocks give way when they are no longer used, compiled. What is printed is compared with an account
that makes every assignment and follows it on its own. What the program does and what a tree has is counted, and the time to the first
reply, the whole time and the memory are measured (doc/reports/REPORT-CA33H.md). Run by hand; the study's check covers
agda/clients/CA33H and agda/test/refused/CA33H only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca33h/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33h/run.py record'         the same, but write agda/ca33h/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca33h/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from functools import partial
from itertools import count, product
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca33h" / "recorded.txt"
MALFORMED: Final = ("i", "i 3", "i 1 0 1 1 1 0 0 0 7 0 0", "u 0 1 0 1 1 1 0 0 0 7 0 0", "n 0", "v", "v 0 1 1", "v 0 1 1 1 1 0 1 1 1 0 0 0 7 0 0 0", "m 0 1 1 1", "q 0 1 1 1 1 0 1 1 1 0 0 0 7 0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca33h: {message}")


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
    for part in ("src", "clients", "ca33h"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca33h", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca33h" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def names_of(q: Query) -> list[int]:
    return [*q.keys, *(k for k, _ in q.given)]


SIZES: Final = (1, 2, 3, 9)
LEVELS: Final = (0, 1, 2, 9)
# How many earlier chunks count, and how many of the numbers a half needs
RULES: Final = ((0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (3, 2), (9, 3))


def windows(numbers: list[int], size: int, earlier: int) -> list[list[int]]:
    """The numbers that count for the tree of each chunk"""
    starts = range(0, len(numbers), size)
    return [numbers[max(0, at - earlier * size):at + size] for at in starts]


def compared(program: Program) -> list[str]:
    rng = random.Random(1378)
    asked: list[tuple[Query, list[int]]] = []
    wanted: list[str] = []
    seen = Counter[str]()
    for q in small(random.Random(1378)):
        rows = winners(q)
        whole = len(rows)
        # Numbers in no order, with repeats and numbers past the end
        numbers = [rng.randrange(whole + 2) for _ in range(rng.randrange(12))]
        if len(numbers) > 2 and rng.random() < .5:
            numbers.insert(k := rng.randrange(len(numbers)), numbers[k])
        picked = [rows[k] if k < whole else None for k in numbers]
        asked.append((q, numbers))
        wanted.append(shown(r.text(names_of(q)) if r else None for r in picked))
        seen["queries"] += 1
        seen["  with a first decision"] += bool(q.given)
        seen["  without a number"] += not numbers
        seen["  with a number twice in a row"] += any(j == k for j, k in zip(numbers, numbers[1:]))
        seen["  with a miss between two rows"] += any(picked[i] is None and any(picked[:i]) and any(picked[i:]) for i in range(len(picked)))
        seen["  with a cut search"] += len(rows) < len(winners(Query(99, q.keys, q.given, q.plan)))
        seen["numbers"] += len(numbers)
    every = program.path.parent / "all.tix"

    def ask(engine: str) -> list[str]:
        return program.ask([q.text(engine, numbers) for q, numbers in asked], every)

    kept = [(size, d, w, u) for size in SIZES for d in LEVELS for w, u in RULES]
    for engine in (*(f"i {size - 1}" for size in SIZES), *(f"v {size - 1} {d} {w} {u}" for size, d, w, u in kept)):
        for (q, numbers), got, want in zip(asked, ask(engine), wanted, strict=True):
            if got != want:
                fail(f"{q.text(engine, numbers)}: the program prints {got}; expected {want}")
    largest = {rule: [0, 0, 0] for rule in RULES}
    idle = 0
    for size, d, w, u in kept:
        before = ask(f"n {size - 1} {d}")
        for (q, numbers), line, old in zip(asked, ask(f"m {size - 1} {d} {w} {u}"), before, strict=True):
            halvings, passed, entries = map(int, line.split())
            keys, blocks = len(q.keys), blocks_of(q.plan)
            window = max(map(len, windows(numbers, size, w)), default=0)
            if halvings >= 2 ** min(d, keys) or passed > 2 ** d * keys or entries > (2 ** (d + 1) - 1) * blocks or halvings and u * (halvings + 1) > window:
                fail(f"{q.text(f'm {size - 1} {d} {w} {u}', numbers)}: {line} is above the limits")
            largest[w, u] = [max(a, b) for a, b in zip(largest[w, u], (halvings, passed, entries), strict=True)]
            idle += (w, u) == (1, 1) and int(old.split()[0]) > halvings
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not idle or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} queries, in chunks of {', '.join(map(str, SIZES))} numbers, with {', '.join(map(str, LEVELS))} levels and {len(RULES)} rules",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            *(f"largest tree, earlier chunks that count {w}, numbers that a half needs {u}: {a} levels with both halves, {b} passed, {c} blocks in its lists" for (w, u), (a, b, c) in largest.items()),
            f"CA32H's tree has more levels with both halves than the one with 1 earlier chunk and 1 number, in {idle} of {len(asked) * len(SIZES) * len(LEVELS)} runs",
            f"refused: {len(MALFORMED)} malformed requests"]


def blocks_of(p: Plan) -> int:
    return 1 if isinstance(p, Block) else blocks_of(p.left) + blocks_of(p.right)


@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    numbers: list[int]
    engines: tuple[str, ...]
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


def front(width: int, splits: int) -> Query:
    """The same with the splits on the first keys, so that each block has its rows in one piece. Each draws the four keys after them."""
    names = count()

    def plan(keys: tuple[int, ...]) -> Plan:
        if not keys:
            return Block(next(names), tuple(range(splits, splits + 4)), (Guard(True, 0, 1),))
        return Split(keys[0], plan(keys[1:]), plan(keys[1:]))
    return Query(splits + 4, tuple(range(width)), (), plan(tuple(range(splits))))


def front_row(width: int, splits: int, k: int) -> str:
    digits = f"{k:0{width - 1}b}"
    row = digits[:splits + 1] + str(1 - int(digits[splits])) + digits[splits + 1:]
    return f"{row} {route_of(row, range(splits + 4))} {int(row[:splits], 2)}:{row[splits:splits + 4]}"


CHUNKS: Final = ("i 15", "u 15 2", "u 15 4", "v 15 2 1 1", "v 15 2 1 2", "v 15 2 3 1", "v 15 2 9 1", "v 15 4 1 2")
SINGLE: Final = ("i 0", "u 0 2", "u 0 4", "v 0 2 3 2", "v 0 2 7 2", "v 0 4 7 2")


def loads() -> Iterator[Load]:
    rng = random.Random(33)

    def near(start: int, size: int) -> list[int]:
        """In no order"""
        return rng.sample(range(start, start + size), size)

    def region(i: int) -> int:
        return 2 ** 63 // 16 * i + 12345 * i

    far = region(12) + 3
    work: tuple[tuple[str, tuple[str, ...], list[int]], ...] = (
        ("a window that moves: 16 regions, 32 rows each", CHUNKS, [k for i in range(16) for k in near(region(i), 32)]),
        ("two regions, a chunk each in turn", CHUNKS, [k for i in range(16) for g in (1, 14) for k in near(region(g) + 16 * i, 16)]),
        ("three regions, a chunk each in turn", CHUNKS, [k for i in range(10) for g in (1, 7, 14) for k in near(region(g) + 16 * i, 16)]),
        ("256 neighbours and one far row once", CHUNKS, (once := near(region(5), 256))[:100] + [far] + once[100:]),
        ("15 neighbours and the same far row in each chunk", CHUNKS, [k for i in range(16) for k in [*near(region(5) + 15 * i, 15), far]]),
        ("two regions, a row each in turn", SINGLE, [region(g) + i for i in range(64) for g in (1, 14)]))
    for name, query, row in (("512 blocks, splits on the last keys", comb(64, 9), partial(comb_row, 64, 9)), ("512 blocks, splits on the first keys", front(64, 9), partial(front_row, 64, 9))):
        for what, engines, numbers in work:
            yield Load(f"{name}, {what}", query, numbers, engines, shown(row(k) for k in numbers))


def counted(program: Program) -> list[str]:
    lines = ["what one request does: labels looked through for the halves of the blocks (going), numbers compared with the size of a half (compared), of these for the choice of what is kept (choice),",
             "numbers counted to see if a half is used (used); and what a tree between two chunks has at most: levels with both halves, levels passed, blocks in its lists",
             "Engines: the first number is the size of a chunk less one. i has no level, u is CA32H's tree with so many levels, v the tree with the new rule: levels, earlier chunks that count, numbers that a half needs",
             "request | engine | going | compared | choice | used | both halves | passed | blocks"]
    for item in loads():
        plain = 0
        for engine in item.engines:
            answer, ticks = program.work(item.query.text(engine, item.numbers))
            if answer != item.want:
                fail(f"{item.name}, {engine}: {answer}; expected {item.want}")
            going = program.functions(ticks, "CA27P.Merge")["going"]
            below = program.functions(ticks, "CA30H.Batch")["below"]
            plain = plain or below
            if engine[0] == "i":
                lines.append(" | ".join([item.name, engine, str(going), str(below), "0", "0", "-", "-", "-"]))
                continue
            used = program.functions(ticks, "CA33H.Policy")["reaches"] if engine[0] == "v" else 0
            tree = program.work(item.query.text(("n" if engine[0] == "u" else "m") + engine[1:], item.numbers))[0].split()
            lines.append(" | ".join([item.name, engine, *map(str, (going, below, below - plain, used)), *tree]))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# Times

LIMIT: Final = 60.0
HEAP: Final = "2g"


@dataclass(frozen=True)
class Sample:
    first: float
    elapsed: float
    allocated: float
    live: float


def timed(program: Path, request: str, want: str, *options: str) -> Sample:
    with tempfile.TemporaryDirectory() as name:
        numbers = Path(name) / "rts"
        done = subprocess.run([str(program), "+RTS", f"-M{HEAP}", f"-t{numbers}", "--machine-readable", *options, "-RTS"], input=request,
                              capture_output=True, text=True, timeout=LIMIT)
        if done.returncode != 0 or done.stdout != (want + "\n" if request else ""):
            fail(f"{request[:200]}: the timed program stopped or prints something else: {done.stderr}")
        table: dict[str, str] = dict(literal_eval("\n".join(numbers.read_text().splitlines()[1:])))
    return Sample(int(done.stderr or "0") / 1e6, 1000 * float(table["total_wall_seconds"]), int(table["bytes allocated"]) / 1e6, int(table["max_bytes_used"]) / 1e6)


def spread(values: list[float]) -> str:
    return f"{statistics.median(values):.2f} ({min(values):.2f}-{max(values):.2f})"


def measured(program: Path, rounds: int, raw: Path) -> None:
    plan: list[tuple[str, str, str, str]] = [("start and stop", "-", "", "")]
    plan += [(item.name, engine, item.query.text(engine, item.numbers), item.want) for item in loads() for engine in item.engines]
    taken: list[list[Sample]] = [[] for _ in plan]
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "engine", "first reply ms", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 5 % len(plan)
            for at in [*range(shift, len(plan)), *range(shift)]:
                name, engine, request, want = plan[at]
                sample = timed(program, request, want)
                if turn:
                    taken[at].append(sample)
                    table.writerow([turn, name, engine, f"{sample.first:.3f}", f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none stopped or skipped")
    print("first reply: from the start of the program until the first reply is flushed; elapsed: the whole process, reading and printing included; live: the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | engine | first reply ms: median (range) | elapsed ms: median (range) | allocated MB | live MB")
    for (name, engine, request, want), runs in zip(plan, taken, strict=True):
        live = timed(program, request, want, "-G1", "-A64k", "-F0.1").live
        print(f"{name} | {engine} | {spread([s.first for s in runs])} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live:.2f}")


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
