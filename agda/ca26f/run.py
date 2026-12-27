#!/usr/bin/env python3
"""Step CA26F: the winners of a block by number, in the order of the request, compiled. What is printed is compared with an account
that tests every assignment and shares no code with it, and what the program does is counted and timed
(doc/reports/REPORT-CA26F.md).
Run by hand; the study's check covers agda/clients/CA26F and agda/test/refused/CA26F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26f/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26f/run.py record'         the same, but write agda/ca26f/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26f/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca26f" / "recorded.txt"
MALFORMED: Final = ("p", "p 0 1", "p 0 1 1 1 0 1", "p 0 1 1 1 0 1 1 1", "p 0 1 1 1 1 1 2 1 1 0", "p 0 1 1 1 0 1 1 1 0 3 0", "p 0 1 1 1 0 1 1 1 2 3 0", "p 0 1 1 1 0 1 1 1 0 2", "p 0 1 1 1 0 1 1 0 0", "q 0 1 1 1 0 1 1 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26f: {message}")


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
class Query:
    keys: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    drawn: tuple[int, ...]
    guards: tuple[Guard, ...]

    def text(self, engine: str, start: int, many: int) -> str:
        decided = [n for pair in self.given for n in pair]
        guards = [n for g in self.guards for n in g.numbers()]
        return " ".join([engine, *map(str, [start, many, len(self.keys), *self.keys, len(self.given), *decided, len(self.drawn), *self.drawn, len(self.guards), *guards])])

    def covered(self) -> bool:
        return set(self.drawn) <= set(self.keys) | {k for k, _ in self.given}


# ---------------------------------------------------------------------------------------------------------------------
# The account: every assignment is made and tested on its own. It knows no classes, no store and no digits.

@dataclass(frozen=True)
class Assigned:
    row: tuple[int, ...]
    wins: bool
    drawn: tuple[int, ...]

    def bits(self) -> str:
        return "".join(map(str, self.row))


def table(q: Query) -> list[Assigned]:
    """In the lexicographic order of the rows. A key that is neither requested nor decided is false."""
    given = dict(reversed(q.given))
    listed: list[Assigned] = []
    for row in product((0, 1), repeat=len(q.keys)):
        value = dict(zip(q.keys, row, strict=True))
        if all(value[k] == b and given.get(k, b) == b for k, b in zip(q.keys, row, strict=True)):
            known = given | value
            drawn = tuple(known.get(k, 0) for k in q.drawn)
            listed.append(Assigned(row, all(g.holds(drawn) for g in q.guards), drawn))
    return listed


def shown(rows: list[str]) -> str:
    return "".join(f"{row};" for row in rows)


def small(rng: random.Random) -> Iterator[Query]:
    words = ((0, 1, 2, 3), (3, 1, 0, 2), (0, 1, 0, 2, 3, 3), (1, 0), (2, 2, 1), ())
    presets: tuple[tuple[tuple[int, int], ...], ...] = ((), ((1, 1),), ((0, 0), (2, 1)), ((3, 0), (1, 0), (1, 1)))
    for _ in range(150):
        drawn = tuple(rng.randrange(4) for _ in range(rng.randrange(5)))

        def term() -> Term:
            return rng.randrange(len(drawn)) if drawn and rng.random() < .85 else rng.choice(("0", "1"))

        guards = tuple(Guard(rng.random() < .5, term(), term()) for _ in range(rng.randrange(4)))
        yield from (Query(keys, given, drawn, guards) for keys, given in product(words, presets))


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
    for part in ("src", "clients", "ca26f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca26f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca26f" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def compared(program: Program) -> list[str]:
    asked: list[tuple[Query, int, int]] = []
    plain: list[str] = []
    crossed: list[str] = []
    queries: list[Query] = []
    amounts: list[str] = []
    numbered: list[str] = []
    seen = Counter[str]()
    rng = random.Random(26)
    for q in small(random.Random(975)):
        rows = table(q)
        winners = [r for r in rows if r.wins]
        numbers = {r.row: k for k, r in enumerate(winners)}
        queries.append(q)
        if winners and len(winners) & (len(winners) - 1):
            fail(f"{q}: {len(winners)} winners, which is no power of two")
        amounts.append(str(len(winners).bit_length() - 1) if winners else "none")
        numbered.append(shown([f"{r.bits()} {numbers.get(r.row, 'none')}" for r in rows]))
        seen["queries"] += 1
        seen["  covered"] += q.covered()
        seen["  with a requested key that the block doesn't draw"] += not set(q.keys) <= set(q.drawn)
        seen["  with winners beside losers"] += 0 < len(winners) < len(rows)
        seen["  without a winner, though there are assignments"] += not winners and bool(rows)
        whole = len(winners)
        # All winners, one past the end, and four pages anywhere
        for start, many in sorted({(0, whole + 1), (whole, 2), *((rng.randrange(whole + 2), rng.randrange(6)) for _ in range(4))}):
            asked.append((q, start, many))
            part = winners[start:start + many]
            plain.append(shown([r.bits() for r in part]))
            crossed.append(shown([f"{r.bits()} {numbers[r.row]}" for r in part]))
    every = program.path.parent / "all.tix"

    def agree(texts: list[str], wanted: list[str]) -> None:
        for text, got, want in zip(texts, program.ask(texts, every), wanted, strict=True):
            if got != want:
                fail(f"{text}: the program prints {got}; expected {want}")

    for engine, wanted in (("p", plain), ("t", plain), ("l", plain), ("c", crossed)):
        agree([q.text(engine, start, many) for q, start, many in asked], wanted)
    agree([q.text("n", 0, 0) for q in queries], amounts)
    agree([q.text("a", 0, 0) for q in queries], numbered)
    inside = [(q.text("x", start, many), want) for (q, start, many), want in zip(asked, plain, strict=True) if q.covered()]
    along = sum(got != want for got, (_, want) in zip(program.ask([text for text, _ in inside], every), inside, strict=True))
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not along or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} pages, {sum(text.count(';') for text in plain)} rows: by their numbers, with the number of each row, from the table, and from the solver's list",
            f"compared: {len(queries)} counts, and the number or its absence for each of {sum(text.count(';') for text in numbered)} assignments",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: CA22G's numbers along the paths, in {along} of {len(inside)} covered pages",
            f"refused: {len(MALFORMED)} malformed requests"]


# Of the first half of the requested keys each second one is the complement of the one before it. The block draws these keys
# backwards. The keys of the other half aren't in the block.
def pairs(width: int) -> Query:
    drawn = tuple(reversed(range(width // 2)))
    return Query(tuple(range(width)), (), drawn, tuple(Guard(True, i, i + 1) for i in range(0, width // 2, 2)))


def pairs_text(width: int, start: int, many: int) -> str:
    """The rows, worked out for this one block"""
    half, free = width // 2, width - width // 4
    out: list[str] = []
    for k in range(start, min(start + many, 2 ** free)):
        digits = f"{k:0{free}b}"
        out.append("".join(d + str(1 - int(d)) for d in digits[:half // 2]) + digits[half // 2:])
    return shown(out)


@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    start: int
    many: int
    want: str


def loads(widths: tuple[int, ...], many: int) -> Iterator[Load]:
    for width in widths:
        winners = 2 ** (width - width // 4)
        for name, start in (("first", 0), ("across the middle", winners // 2 - many // 2), ("last", winners - many)):
            yield Load(f"{width} keys, {many} rows, {name}", pairs(width), start, many, pairs_text(width, start, many))


LISTED: Final = 16


def counted(program: Program) -> list[str]:
    lines = ["what one request enters: equations told to the store (tell), steps from a number to a row (unrank), assignments tested against the",
             "block (satisfies on the carried or the block's own guards, once for each guard and the end), and steps of the solver's list (grown)",
             "request | engine | tell | unrank | tested | grown"]
    for load in [*loads((8, 12, 16, 64, 256), 8), *loads((64,), 32)]:
        for engine in "ptl" if len(load.query.keys) <= LISTED else "p":
            answer, text = program.work(load.query.text(engine, load.start, load.many))
            if answer != load.want:
                fail(f"{load.name}: {answer}; expected {load.want}")
            cells = (program.functions(text, "CA13H.Store")["tell"], program.functions(text, "CA26F.Digits")["unrank"],
                     program.functions(text, "CA14C.Program")["satisfies"], program.functions(text, "CA13H.Enumerate")["extend"])
            if engine == "p" and (cells[1] != load.many * (len(load.query.keys) + 1) or cells[2] or cells[3]):
                fail(f"{load.name}: {cells}")
            lines.append(" | ".join([load.name, engine, *map(str, cells)]))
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
    for load in loads((8, 12, 16, 64, 256), 8):
        for engine in "ptl" if len(load.query.keys) <= LISTED else "p":
            plan.append((load.name, engine, [load.query.text(engine, load.start, load.many)], [load.want]))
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
