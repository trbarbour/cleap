#!/usr/bin/env python3
"""Step CA23F: bounds on the winners from one question per stopped block, compiled. What is printed is compared with an account
that tries every row and shares no code with the program, and what the program does is counted and timed
(doc/reports/REPORT-CA23F.md). Run by hand; the study's check covers agda/clients/CA23F and agda/test/refused/CA23F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca23f/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23f/run.py record'    the same, but write agda/ca23f/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca23f/run.py time'      write agda/ca23f/times.txt and raw.csv; needs an idle machine

The counting is GHC's own (`-fhpc`): each process writes down how often each function was entered. The timed program is built
without it. The Agda sources and the code that Agda generates are not changed. Needs `agda` of the study's pin on the PATH, and
works on a copy.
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
import time
from collections import Counter
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca23f"
MALFORMED: Final = ("i", "i 0", "i 0 1 5 0", "i 0 1 5 0 0 1 5 1 0 3 0", "i 0 1 5 0 0 1 5 0 9", "i 0 0 0 2", "i 0 0 0 1 5 0 0 0", "q 0 0 0 0 0 0")
ROUNDS: Final = 7
REPEATED: Final = 5


def fail(message: str) -> NoReturn:
    sys.exit(f"ca23f: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# Plans. A term is a bit, or a position of the block counted from 2, as in a request.

@dataclass(frozen=True)
class Guard:
    differ: bool
    left: int
    right: int

    def holds(self, row: tuple[int, ...]) -> bool:
        a, b = (t if t < 2 else row[t - 2] for t in (self.left, self.right))
        return (a != b) == self.differ


@dataclass(frozen=True)
class Block:
    keys: tuple[int, ...]
    guards: tuple[Guard, ...]


@dataclass(frozen=True)
class Split:
    key: int
    left: "Plan"
    right: "Plan"


type Plan = Block | Split


def written(p: Plan) -> list[int]:
    match p:
        case Block(keys, guards):
            return [0, len(keys), *keys, len(guards), *(n for g in guards for n in (int(g.differ), g.left, g.right))]
        case Split(key, left, right):
            return [1, key, *written(left), *written(right)]


type Bits = Mapping[int, int]


@dataclass(frozen=True)
class Query:
    fuel: int
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    plan: Plan

    def text(self, engine: str) -> str:
        flat = [n for pair in self.given for n in pair]
        return " ".join([engine, *map(str, [self.fuel, len(self.keys), *self.keys, len(self.given), *flat, *written(self.plan)])])


# ---------------------------------------------------------------------------------------------------------------------
# The account. It makes every assignment to the open requested keys below each stopped or finished item, and tries it.

@dataclass(frozen=True)
class Told:
    least: int
    most: int
    cut: bool
    questions: int

    def line(self) -> str:
        return f"{self.least} {self.most} {'cut' if self.cut else 'exhausted'} {self.questions}"


def assignments(keys: tuple[int, ...], known: Bits) -> Iterator[Bits]:
    free = sorted({k for k in keys if k not in known})
    return ({**known, **dict(zip(free, bits, strict=True))} for bits in product((0, 1), repeat=len(free)))


def wins(p: Plan, value: Bits) -> bool:
    while isinstance(p, Split):
        p = p.right if value[p.key] else p.left
    row = tuple(value[k] for k in p.keys)
    return all(g.holds(row) for g in p.guards)


def final(q: Query) -> int:
    return sum(wins(q.plan, value) for value in assignments(q.keys, dict(q.given)))


def told(p: Plan, keys: tuple[int, ...], known: Bits, fuel: int) -> Told:
    match p:
        case Split(key, left, right):
            if key in known:
                return told(right if known[key] else left, keys, known, fuel)
            if fuel == 0:
                return Told(0, sum(1 for _ in assignments(keys, known)), True, 0)
            a, b = (told(side, keys, {**known, key: bit}, fuel - 1) for bit, side in enumerate((left, right)))
            return Told(a.least + b.least, a.most + b.most, a.cut or b.cut, a.questions + b.questions)
        case Block(own, _):
            rows = list(assignments(keys, known))
            winners = sum(wins(p, value) for value in rows)
            if len({k for k in own if k not in known}) <= fuel:
                return Told(winners, winners, False, 0)
            one = len(rows) // 2 ** len({k for k in own if k not in known})
            return Told(one, len(rows), True, 1) if winners else Told(0, 0, True, 1)


def covered(p: Plan, known: frozenset[int]) -> bool:
    match p:
        case Split(key, left, right):
            return key in known and covered(left, known) and covered(right, known)
        case Block(keys, _):
            return known.issuperset(keys)


def small(rng: random.Random) -> Iterator[Query]:
    def block() -> Block:
        keys = tuple(rng.randrange(4) for _ in range(rng.randrange(4)))
        term = lambda: rng.randrange(2 + len(keys))
        return Block(keys, tuple(Guard(rng.random() < .4, term(), term()) for _ in range(rng.randrange(4))))

    def plan(depth: int) -> Plan:
        return block() if depth == 0 or rng.random() < .3 else Split(rng.randrange(4), plan(depth - 1), plan(depth - 1))

    words = ((0, 1, 2, 3), (3, 1, 0, 2), (0, 1, 0, 2, 3, 3), (1, 0), (2, 2, 1), ())
    presets: tuple[tuple[tuple[int, int], ...], ...] = ((), ((1, 1),), ((0, 0), (2, 1)), ((3, 0), (1, 0)))
    for n in range(240):
        p = plan(n % 4)
        for keys, given in product(words, presets):
            if covered(p, frozenset(keys) | {k for k, _ in given}):
                yield from (Query(fuel, keys, given, p) for fuel in range(6))


# ---------------------------------------------------------------------------------------------------------------------
# The program, and what one run of it does

@dataclass(frozen=True)
class Program:
    path: Path
    mixes: Path

    def ask(self, requests: list[str], counts: Path | None = None) -> list[str]:
        env = dict(os.environ)
        if counts:
            counts.unlink(missing_ok=True)
            env["HPCTIXFILE"] = str(counts)
        done = subprocess.run([str(self.path)], input="\n".join(requests), capture_output=True, text=True, timeout=600, env=env, cwd=self.path.parent)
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
            # `du_` does the work. `d_` only drops erased arguments, and is counted if there is no other.
            if found := re.fullmatch(r'''TopLevelBox \["(du?)_([\w']+?)_\d+"\]''', box):
                entered[found[2]] = max(entered[found[2]], int(n))
        return entered

    def work(self, request: str) -> tuple[str, str]:
        counts = self.path.parent / "one.tix"
        answer = self.ask([request], counts)[0]
        return answer, counts.read_text()


def build(root: Path, counting: bool) -> Program:
    for part in ("src", "clients", "ca23f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca23f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca23f" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    queries = list(small(random.Random(23)))
    every = program.path.parent / "all.tix"
    wants = [told(q.plan, q.keys, dict(q.given), q.fuel) for q in queries]
    finals = [final(q) for q in queries]
    for q, want, got in zip(queries, wants, program.ask([q.text("i") for q in queries], every), strict=True):
        if got != want.line():
            fail(f"{q.text('i')}: the program prints {got}; expected {want.line()}")
    if out := [q for q, w, n in zip(queries, wants, finals, strict=True) if not w.least <= n <= w.most]:
        fail(f"the final number isn't between the bounds: {out[0].text('i')}")
    for (q, w), (r, v) in zip(pairs := list(zip(queries, wants, strict=True)), pairs[1:]):
        if r.fuel and (q.keys, q.given, q.plan) == (r.keys, r.given, r.plan) and not (w.least <= v.least and v.most <= w.most):
            fail(f"wider with more fuel: {r.text('i')}")
    ended = [q for q in queries if q.fuel == 5]
    for q, got in zip(ended, program.ask([q.text("p") for q in ended], every), strict=True):
        if int(got) != final(q):
            fail(f"{q.text('p')}: by paths {got} win; expected {final(q)}")
    promised = [int(n) for n in program.ask([q.text("x") for q in queries], every)]
    wrong = sum(n > most for n, most in zip(promised, finals, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    stopped = [(w, n) for w, n in zip(wants, finals, strict=True) if w.cut]
    seen = {"stopped by fuel": len(stopped), "  with a question to a block": sum(w.questions > 0 for w, _ in stopped), "  one number already, and still cut": sum(w.least == w.most for w, _ in stopped),
            "  the lower number is the final one": sum(w.least == n for w, n in stopped), "  the upper number is the final one": sum(w.most == n for w, n in stopped)}
    if not (wrong and all(seen.values())):
        fail("the cases are too weak")
    return [f"compared: {len(queries)} requests, bounds, status and questions; {len(ended)} of them also by paths with fuel for everything",
            *(f"  {what}: {n}" for what, n in seen.items()), f"noticed: one winner for each stopped prefix, too many at {wrong} requests", f"refused: {len(MALFORMED)} malformed requests"]


WIDTH: Final = 12


def chained(differ_at_end: bool) -> tuple[Guard, ...]:
    """All bits equal: two winners. With the last one different from the first too, none."""
    return (*(Guard(False, k + 2, k + 3) for k in range(WIDTH - 1)), *([Guard(True, 2, WIDTH + 1)] if differ_at_end else []))


BLOCKS: Final[dict[str, tuple[Block, int]]] = {
    "every row wins": (Block(tuple(range(WIDTH)), ()), 2 ** WIDTH),
    "no row wins": (Block(tuple(range(WIDTH)), chained(True)), 0),
    "two rows win": (Block(tuple(range(WIDTH)), chained(False)), 2)}


def asked(block: Block, fuel: int) -> Query:
    return Query(fuel, tuple(range(WIDTH)), (), block)


def wanted(winners: int, fuel: int) -> str:
    if fuel >= WIDTH:
        return f"{winners} {winners} exhausted 0"
    return f"1 {2 ** WIDTH} cut 1" if winners else "0 0 cut 1"


SPLIT: Final = 6                            # a full tree of splits over the blocks


def under_splits(width: int) -> Plan:
    """All the splits, and under each way through them one block whose rows all win"""
    def go(key: int) -> Plan:
        return Block(tuple(range(SPLIT, width)), ()) if key == SPLIT else Split(key, go(key + 1), go(key + 1))
    return go(0)


def counted(program: Program) -> list[str]:
    lines = [f"what one request enters, for a block of {WIDTH} keys: calls of the solver (CA19B.Told.solved), rows it builds, whole or in part",
             "(CA13H.Enumerate.extend), and draws of the runtime's search (CA20C.Ends.endsC)", "block, engine, fuel | answer | solver | rows | draws"]

    def row(name: str, engine: str, q: Query, want: str) -> str:
        answer, text = program.work(q.text(engine))
        if answer != want:
            fail(f"{name}, {engine} {q.fuel}: {answer}; expected {want}")
        numbers = [program.functions(text, "CA19B.Told")["solved"], program.functions(text, "CA13H.Enumerate")["extend"], program.functions(text, "CA20C.Ends")["endsC"]]
        return f"{name}, {engine}, {q.fuel} | {answer} | " + " | ".join(map(str, numbers))

    for name, (block, winners) in BLOCKS.items():
        lines += [row(name, "i", asked(block, fuel), wanted(winners, fuel)) for fuel in (0, 6, 11, 12)]
        lines.append(row(name, "p", asked(block, WIDTH), str(winners)))
    many = under_splits(WIDTH)
    for fuel, want in ((0, "0 4096 cut 0"), (SPLIT, "64 4096 cut 64"), (WIDTH - 1, "64 4096 cut 64"), (WIDTH, "4096 4096 exhausted 0")):
        lines.append(row("64 blocks", "i", Query(fuel, tuple(range(WIDTH)), (), many), want))
    return lines


def timed(program: Program) -> tuple[str, list[tuple[str, str, int, int, float]]]:
    cases = [(name, engine, fuel, asked(block, fuel).text(engine), wanted(winners, fuel) if engine == "i" else str(winners))
             for name, (block, winners) in BLOCKS.items() for engine, fuel in (("i", 0), ("i", 6), ("i", 11), ("i", 12), ("p", 12))]
    cases.append(("nothing", "-", 0, "", ""))
    raw: list[tuple[str, str, int, int, float]] = []

    def once(text: str, want: str) -> float:
        requests = "\n".join([text] * REPEATED) if text else ""
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=requests, capture_output=True, text=True, check=True)
        taken = time.perf_counter() - begin
        if set(done.stdout.split("\n")[:-1]) != ({want} if text else set()):
            fail(f"{text}: {done.stdout}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        order = random.Random(number).sample(cases, len(cases))
        for name, engine, fuel, text, want in order:
            taken = once(text, want)
            if number >= 0:
                raw.append((name, engine, fuel, number, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "block, engine, fuel | time | allocated | live"]
    for name, engine, fuel, text, _ in cases:
        times = [t for a, b, c, _, t in raw if (a, b, c) == (name, engine, fuel)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([text] * REPEATED), capture_output=True, text=True, check=True)
        numbers = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{name}, {engine}, {fuel} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {numbers['bytes allocated']} | {numbers['max_bytes_used']}")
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
            with (STUDY / "raw.csv").open("w", newline="") as file:
                csv.writer(file).writerows([("block", "engine", "fuel", "round", "milliseconds"), *raw])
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
