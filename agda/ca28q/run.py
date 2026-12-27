#!/usr/bin/env python3
"""Step CA28Q: selections from one request with a limit on what is kept, compiled. What is printed is compared with an account that
lists the assignments, follows each one, and keeps a set of places for each session. It shares no code with the program. What all
sessions of a tree have in memory is counted, and the program is timed (doc/reports/REPORT-CA28Q.md).
Run by hand; the study's check covers agda/clients/CA28Q and agda/test/refused/CA28Q only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28q/run.py check'          answers, places and memory, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28q/run.py record'         the same, but write agda/ca28q/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28q/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

The memory is that of one copy in a compact region, made by the second driver (Held.agda). The work is counted by GHC (`-fhpc`). The
program that is timed is built apart. The Agda sources and the code that Agda generates are not changed. Needs `agda` of the study's pin on the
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
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca28q" / "recorded.txt"
MALFORMED: Final = ("b", "b 9", "b 9 0", "b 9 1 0 0 0 0 1 0 0 0", "b 9 1 0 0 0 1 1 0 0 0 7 0", "b 9 3 0 0 0 1 1 0 0 0 7", "b 9 2 2 1 0 0 1 1 0 0 0 7", "q 9 0 1 1 0 0 0 7",
                    "b 9 0 1 1 0 0 3")

type Fate = Literal["won", "lost", "halted"]


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28q: {message}")


@dataclass(frozen=True)
class Leaf:
    value: int | None


@dataclass(frozen=True)
class Draw:
    key: int
    left: "Tree"
    right: "Tree"


type Tree = Leaf | Draw


# What goes to one session: steps, each with the steps behind it. A step is a number, or the bits of a part to drop.
type Step = int | tuple[int, ...]


@dataclass(frozen=True)
class Node:
    step: Step
    below: "Forks"


type Forks = tuple[Node, ...]


def line(steps: tuple[Step, ...]) -> Forks:
    forks: Forks = ()
    for step in reversed(steps):
        forks = (Node(step, forks),)
    return forks


def steps_text(forks: Forks) -> list[int]:
    if not forks:
        return [0]
    head, *rest = forks
    first = [1, head.step] if isinstance(head.step, int) else [2, len(head.step), *head.step]
    return [*first, *steps_text(head.below), *steps_text(tuple(rest))]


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

    def text(self, engine: str, limit: int, asked: Forks) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [limit, *steps_text(asked), self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.tree)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and followed on its own, and the ones that win are kept. A session is the set of the places
# it has, each named by the bits that were taken at drawn keys. It keeps no tree.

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

    def bits(self) -> str:
        return "".join(map(str, self.row))

    def text(self) -> str:
        return " ".join([self.bits(), str(self.end.value), *(f"{k}:{b}" for k, b in self.end.route)])


def winners(q: Query) -> list[Listed]:
    """In the lexicographic order of the rows"""
    given = dict(q.given)
    listed: list[Listed] = []
    for row in product((0, 1), repeat=len(q.keys)):
        value = dict(zip(q.keys, row, strict=True))
        if all(value[k] == b and given.get(k, b) == b for k, b in zip(q.keys, row, strict=True)):
            end = followed(q.tree, given | value, given, q.fuel)
            if end.fate == "won":
                listed.append(Listed(row, end))
    return listed


type Taken = tuple[tuple[int, int], ...]
# A place: how many open keys were read before it, and the bits taken at those that a path there had drawn
type Spot = tuple[int, Taken]


@dataclass(frozen=True)
class Account:
    query: Query
    rows: list[Listed]

    @property
    def opens(self) -> list[int]:
        given = dict(self.query.given)
        return [n for n, k in enumerate(self.query.keys) if k not in given and k not in self.query.keys[:n]]

    def onward(self, at: Spot, bit: int) -> Spot:
        """The next place. Its name has the bit if some path that fits the bits so far drew the key."""
        key = self.query.keys[self.opens[at[0]]]
        drawn = any(key in dict(r.end.route) for r in self.rows if all(dict(r.end.route).get(k, b) == b for k, b in at[1]))
        return at[0] + 1, (*at[1], (key, bit)) if drawn else at[1]

    def way(self, k: int) -> list[Spot]:
        at: Spot = (0, ())
        way: list[Spot] = []
        for n in self.opens:
            way.append(at)
            at = self.onward(at, self.rows[k].row[n])
        return way

    def step(self, step: Step, held: frozenset[Spot], limit: int) -> tuple[frozenset[Spot], int]:
        """What the session behind a step has, and how many places are made for it"""
        if isinstance(step, int):
            if step >= len(self.rows):
                return held, 0
            way = self.way(step)
            new = held.union(way)
            return (new, len(way)) if len(held) < len(new) <= limit else (held, 0)
        at: Spot = (0, ())
        for passed, bit in enumerate(step):
            if at not in held:
                return held, passed
            at = self.onward(at, bit)
        depth, taken = at
        return frozenset(p for p in held if p[0] < depth or p[1][:len(taken)] != taken), len(step)

    def tree(self, forks: Forks, held: frozenset[Spot], limit: int) -> Iterator[tuple[str, int, int]]:
        """For each step: the reply (empty for a drop), the places of the session behind it, and those that were made"""
        for node in forks:
            after, made = self.step(node.step, held, limit)
            reply = "" if not isinstance(node.step, int) else (self.rows[node.step].text() if node.step < len(self.rows) else "none") + ";"
            yield reply, len(after), made
            yield from self.tree(node.below, after, limit)


def covered(t: Tree, known: frozenset[int]) -> bool:
    return isinstance(t, Leaf) or (t.key in known and covered(t.left, known) and covered(t.right, known))


def small(rng: random.Random) -> Iterator[Query]:
    def tree(depth: int) -> Tree:
        if depth == 0 or rng.random() < .15:
            return Leaf(rng.choice((None, None, 7, 7, 8)))
        return Draw(rng.randrange(4), tree(depth - 1), tree(depth - 1))

    words = ((0, 1, 2, 3), (3, 1, 0, 2), (0, 1, 0, 2, 3, 3), (1, 0), (2, 2, 1), ())
    presets: tuple[tuple[tuple[int, int], ...], ...] = ((), ((1, 1),), ((0, 0), (2, 1)), ((3, 0), (1, 0), (1, 1)))
    for _ in range(30):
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


def built(root: Path, driver: str, *flags: str) -> Program:
    place = root / driver
    for part in ("src", "clients", "ca28q"):
        shutil.copytree(HERE / part, place / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={place / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), f"{driver}.agda"], cwd=place / "ca28q",
                          capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{driver} is not compiled: {done.stdout}{done.stderr}")
    return Program(place / "out" / driver, place / "ca28q" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def some_steps(rng: random.Random, n: int, size: int) -> Forks:
    """A tree of so many steps: numbers, often equal ones or some past the end, and drops"""
    forks: list[Node] = []
    while size:
        below = rng.randrange(size)
        step: Step = tuple(rng.randrange(2) for _ in range(rng.randrange(4))) if rng.random() < .2 else rng.randrange(n + 3)
        forks.append(Node(step, some_steps(rng, n, below)))
        size -= below + 1
    return tuple(forks)


def compared(program: Program, memory: Program) -> list[str]:
    rng = random.Random(23)
    asked: list[tuple[Query, int, Forks]] = []
    answers: list[str] = []
    held: list[str] = []
    made: list[int] = []
    seen = Counter[str]()
    for q in small(random.Random(22)):
        account = Account(q, winners(q))
        n, width = len(account.rows), len(account.opens)
        seen["queries"] += 1
        for limit in (0, width, width + 2, 1000):
            for forks in (some_steps(rng, n, 9), line(tuple(rng.randrange(n + 1) for _ in range(6)))):
                told = list(account.tree(forks, frozenset(), limit))
                asked.append((q, limit, forks))
                answers.append("".join(reply for reply, _, _ in told))
                made.append(sum(new for _, _, new in told))
                held.append(" ".join([*(str(places) for _, places, _ in told), "/", str(made[-1])]))
                seen["trees of steps"] += 1
                seen["  steps in them"] += len(told)
                seen["  drops"] += sum(not reply for reply, _, _ in told)
                seen["  numbers past the end"] += sum(reply == "none;" for reply, _, _ in told)
                seen["  places of all sessions, each counted by itself"] += sum(places for _, places, _ in told)
                seen["  places that are made"] += made[-1]
                if any(places > limit for _, places, _ in told):
                    fail("the account passes its own limit")
    every = program.path.parent / "all.tix"
    for engine, wanted in (("b", answers), ("n", answers), ("f", answers), ("u", held)):
        for (q, limit, ks), got, want in zip(asked, program.ask([q.text(engine, limit, ks) for q, limit, ks in asked], every), wanted, strict=True):
            if got != want:
                fail(f"{q.text(engine, limit, ks)}: the program prints {got}; expected {want}")
    for (q, limit, ks), got, count in zip(asked, memory.ask([q.text("b", limit, ks) for q, limit, ks in asked], every), made, strict=True):
        if int(got.split()[0]) != count:
            fail(f"{q.text('b', limit, ks)}: {got.split()[0]} places in memory; expected {count}")
    wrong = sum(got != want for got, want in zip(program.ask([q.text("w", limit, ks) for q, limit, ks in asked], every), answers, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not wrong or not all(seen.values()):
        fail("the cases are too weak")
    return ["compared, each tree of steps: the replies with the limit, of CA27G's own sessions, and of selections from the start; the places of each session;",
            "and the distinct places that all sessions of the tree have in memory, which are the ones that are made",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: a drop that gives back all paths, in {wrong} trees",
            f"refused: {len(MALFORMED)} malformed requests"]


# Larger requests: a full tree over some keys. Its leaf number is made of the bits in the order of the draws, and every fourth
# leaf fails. The drawn keys are the last ones, the last first, or the first ones, in order.

@dataclass(frozen=True)
class Load:
    name: str
    engine: str
    limit: int
    query: Query
    asked: Forks
    want: str

    @property
    def way(self) -> str:
        return f"limit {self.limit}" if self.engine == "b" else {"n": "no limit", "f": "from the start"}[self.engine]

    def text(self, engine: str | None = None) -> str:
        return self.query.text(engine or self.engine, self.limit, self.asked)


def full(keys: tuple[int, ...], number: int = 0) -> Tree:
    if not keys:
        return Leaf(number if number % 4 else None)
    return Draw(keys[0], full(keys[1:], 2 * number), full(keys[1:], 2 * number + 1))


def winner(width: int, drawn: tuple[int, ...], k: int) -> str:
    """The k-th success, found by halving over the rows, whose winners are counted from the leaf numbers"""
    ends = [{key: end >> (len(drawn) - 1 - at) & 1 for at, key in enumerate(drawn)} for end in range(2 ** len(drawn)) if end % 4]

    def below(row: int) -> int:
        """How many successes stand before this row"""
        bits = [row >> (width - 1 - n) & 1 for n in range(width)]
        total, fitting = 0, ends
        for n, b in enumerate(bits):
            if b:
                total += sum(end.get(n, 0) == 0 for end in fitting) * 2 ** sum(m not in drawn for m in range(n + 1, width))
            fitting = [end for end in fitting if end.get(n, b) == b]
        return total

    low, high = 0, 2 ** width - 1
    # The last row that has no more than k successes before it
    while low < high:
        middle = (low + high + 1) // 2
        low, high = (middle, high) if below(middle) <= k else (low, middle - 1)
    row = f"{low:0{width}b}"
    number = int("".join(row[n] for n in drawn), 2)
    if number % 4 == 0:
        fail(f"number {k} isn't a success")
    return " ".join([row, str(number), *(f"{n}:{row[n]}" for n in drawn)])


def loads() -> Iterator[Load]:
    for width, drawn, title in ((256, tuple(range(255, 251, -1)), "256 keys, 16 paths, last ones drawn"),
                                (256, tuple(range(4)), "256 keys, 16 paths, first ones drawn"),
                                (64, tuple(range(63, 53, -1)), "64 keys, 1024 paths, last ones drawn")):
        query = Query(len(drawn), tuple(range(width)), (), full(drawn))
        total = 3 * 2 ** (width - 2)
        middle = total // 3
        far = tuple(total * n // 32 + n for n in range(32))
        known = {k: winner(width, drawn, k) for k in (middle, *far)}
        one = Node(middle, ())
        for kind, asked, replies in (("32 far apart", line(far), [known[k] for k in far]), ("cold fan of 32", (one,) * 32, [known[middle]] * 32),
                                     ("one, then a fan of 32", (Node(middle, (one,) * 32),), [known[middle]] * 33),
                                     ("32 past the end", line(tuple(total + n for n in range(32))), ["none"] * 32)):
            for engine, limit in (("b", 0), ("b", width), ("b", 100000), ("n", 0), ("f", 0)):
                yield Load(f"{title}, {kind}", engine, limit, query, asked, "".join(reply + ";" for reply in replies))


def counted(program: Program, memory: Program) -> list[str]:
    lines = ["what one request enters: paths looked at for a key's bit (is it drawn, a path halved, one side taken); then the sessions behind all steps:",
             "places, each session counted by itself; distinct places in memory; distinct objects; and their size in kB, paths and rows included",
             "request | way | paths looked at | places of all | places in memory | objects | kB"]
    for item in loads():
        answer, text = program.work(item.text())
        if answer != item.want:
            fail(f"{item.name}, {item.way}: {answer}; expected {item.want}")
        index = program.functions(text, "CA27G.Index")
        paths = index["drawn"] + index["halved"] + program.functions(text, "CA25F.Select")["kept'45'one"]
        cells = ["-"] * 4
        if item.engine == "b":
            *sessions, _, made = program.work(item.text("u"))[0].split()
            places, objects, size = map(int, memory.ask([item.text()], memory.path.parent / "one.tix")[0].split())
            if places != int(made):
                fail(f"{item.name}, {item.way}: {places} places in memory; expected {made}")
            cells = [str(sum(map(int, sessions))), str(places), str(objects), f"{size / 1000:.0f}"]
        lines.append(" | ".join([item.name, item.way, str(paths), *cells]))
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
    plan.extend((item.name, item.way, [item.text()], [item.want]) for item in loads())
    taken: dict[tuple[str, str], list[Sample]] = {(name, engine): [] for name, engine, _, _ in plan}
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "request", "way", "requests", "elapsed ms", "allocated MB"])
        for turn in range(rounds + 1):
            shift = turn * 5 % len(plan)
            for name, engine, requests, want in plan[shift:] + plan[:shift]:
                sample = timed(program, requests, want)
                if turn:
                    taken[name, engine].append(sample)
                    table.writerow([turn, name, engine, len(requests), f"{sample.elapsed:.3f}", f"{sample.allocated:.3f}"])
    print(f"limits: {LIMIT:.0f} s, heap {HEAP}; Agda's own GHC flags and -rtsopts; one warm-up, then {rounds} rounds, interleaved; none stopped or skipped")
    print("the whole process, reading and printing included; `live` is the largest seen in one more run with -G1 -A64k -F0.1")
    print("request | way | requests | elapsed ms: median (range) | allocated MB | live MB")
    for name, engine, requests, want in plan:
        runs = taken[name, engine]
        live = timed(program, requests, want, "-G1", "-A64k", "-F0.1").live
        print(f"{name} | {engine} | {len(requests)} | {spread([s.elapsed for s in runs])} | {statistics.median(s.allocated for s in runs):.2f} | {live:.2f}")


def main() -> None:
    match sys.argv[1:]:
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program, memory = built(Path(name), "Main", "-fhpc"), built(Path(name), "Held")
                report = "\n".join([*compared(program, memory), *counted(program, memory)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case ["measure", number, file] if number.isdigit() and int(number) >= 5:
            with tempfile.TemporaryDirectory() as name:
                measured(built(Path(name), "Main", "-rtsopts").path, int(number), Path(file).resolve())
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
