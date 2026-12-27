#!/usr/bin/env python3
"""Step CA28E: a cursor for a block's pages, compiled. What is printed is compared with an account that tests every assignment and
shares no code with it, and what the program does is counted and timed (doc/reports/REPORT-CA28E.md).
Run by hand; the study's check covers agda/clients/CA28E and agda/test/refused/CA28E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28e/run.py check'          answers and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28e/run.py record'         the same, but write agda/ca28e/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28e/run.py measure 7 FILE' times: a warm-up and 7 rounds, raw samples in FILE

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
from collections.abc import Callable, Iterator, Mapping
from dataclasses import dataclass
from itertools import accumulate, product
from pathlib import Path
from typing import Final, Literal, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca28e" / "recorded.txt"
MALFORMED: Final = ("s", "s 0 1 1", "s 0 1 1 1 1 0 1", "s 0 1 1 1 1 0 1 1 1", "s 0 1 1 1 1 1 1 2 1 1 0", "s 0 1 1 1 1 0 1 1 1 0 3 0", "s 0 1 1 1 1 0 1 1 1 2 3 0", "s 0 1 1 1 1 0 1 1 1 0 2", "s 0 1 1 1 1 0 1 1 0 0", "q 0 1 1 1 1 0 1 1 0", "s 0 2 1")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28e: {message}")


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

    def text(self, engine: str, start: int, sizes: tuple[int, ...]) -> str:
        decided = [n for pair in self.given for n in pair]
        guards = [n for g in self.guards for n in g.numbers()]
        return " ".join([engine, *map(str, [start, len(sizes), *sizes, len(self.keys), *self.keys, len(self.given), *decided, len(self.drawn), *self.drawn, len(self.guards), *guards])])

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
    for part in ("src", "clients", "ca28e"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", f"--ghc-flag={flag}", "Main.agda"], cwd=root / "ca28e", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return Program(root / "out" / "Main", root / "ca28e" / ".hpc")


# ---------------------------------------------------------------------------------------------------------------------

def cut(rows: list[str], start: int, sizes: tuple[int, ...]) -> str:
    at = accumulate(sizes, initial=start)
    return "".join(f"{shown(rows[k:k + n])}|" for k, n in zip(at, sizes))


def compared(program: Program) -> list[str]:
    asked: list[tuple[Query, int, tuple[int, ...]]] = []
    paged: list[str] = []
    behind: list[str] = []
    seen = Counter[str]()
    rng = random.Random(28)
    for q in small(random.Random(1037)):
        table_rows = table(q)
        rows = [r.bits() for r in table_rows if r.wins]
        whole = len(rows)
        seen["queries"] += 1
        seen["  without a winner"] += not rows
        seen["  with one winner"] += whole == 1
        seen["  with a repeated key, and winners"] += len(set(q.keys)) < len(q.keys) and bool(rows)
        # All winners one by one and one more, two pages that meet anywhere, and three requests at random
        middle = rng.randrange(whole + 1)
        for start, sizes in ((0, (1,) * (whole + 1)), (0, (middle, whole - middle + 1)), *((rng.randrange(whole + 3), tuple(rng.randrange(5) for _ in range(rng.randrange(1, 5)))) for _ in range(3))):
            asked.append((q, start, sizes))
            paged.append(cut(rows, start, sizes))
            after = start + sum(sizes)
            behind.append(rows[after] if after < whole else "none")
            seen["starts past the last row"] += start >= whole
            seen["pages that run over the end"] += any(k < whole < k + n for k, n in zip(accumulate(sizes, initial=start), sizes))
            seen["pages of length 0"] += 0 in sizes
    every = program.path.parent / "all.tix"

    def ask(engine: str) -> list[str]:
        return program.ask([q.text(engine, start, sizes) for q, start, sizes in asked], every)

    for engine, wanted in (("s", paged), ("f", paged), ("k", behind)):
        for (q, start, sizes), got, want in zip(asked, ask(engine), wanted, strict=True):
            if got != want:
                fail(f"{q.text(engine, start, sizes)}: the program prints {got}; expected {want}")
    stale, again = (sum(got != want for got, want in zip(ask(engine), paged, strict=True)) for engine in "xy")
    if refused := [line for line in program.ask(list(MALFORMED), every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    if not stale or not again or not all(seen.values()):
        fail("the cases are too weak")
    return [f"compared: {len(asked)} sequences of {sum(text.count('|') for text in paged)} pages with {sum(text.count(';') for text in paged)} rows: by the cursor and by number",
            f"compared: the row behind each sequence, or its absence, where the cursor passes the rows and makes none",
            *(f"{name}: {amount}" for name, amount in seen.items()),
            f"noticed: a copied key that keeps its bit, in {stale} sequences; the first row after the last, in {again}",
            f"refused: {len(MALFORMED)} malformed requests"]


# Of the first half of the requested keys each second one is the complement of the one before it. The block draws these keys
# backwards. The keys of the other half aren't in the block. So the last requested keys are free.
def pairs(width: int) -> Query:
    drawn = tuple(reversed(range(width // 2)))
    return Query(tuple(range(width)), (), drawn, tuple(Guard(True, i, i + 1) for i in range(0, width // 2, 2)))


def pairs_row(width: int, k: int) -> str:
    """Worked out for this one block"""
    half, free = width // 2, width - width // 4
    digits = f"{k:0{free}b}"
    return "".join(d + str(1 - int(d)) for d in digits[:half // 2]) + digits[half // 2:]


# Each key of the second half is the complement of one of the first half. So every step passes half of the request in copies.
def mirrored(width: int) -> Query:
    return Query(tuple(range(width)), (), tuple(range(width)), tuple(Guard(True, i, i + width // 2) for i in range(width // 2)))


def mirrored_row(width: int, k: int) -> str:
    digits = f"{k:0{width // 2}b}"
    return digits + "".join(str(1 - int(d)) for d in digits)


@dataclass(frozen=True)
class Load:
    name: str
    query: Query
    start: int
    sizes: tuple[int, ...]
    wants: Mapping[str, str]


ENGINES: Final = "sfko"


def loads() -> Iterator[Load]:
    kinds: tuple[tuple[str, Callable[[int], Query], Callable[[int, int], str], Callable[[int], int]], ...] = (
        ("free keys last", pairs, pairs_row, lambda width: width - width // 4), ("copies last", mirrored, mirrored_row, lambda width: width // 2))
    for width in (16, 64, 256):
        for name, query, row, free in kinds:
            for place, start, sizes in (("8 pages of 8 across the middle", 2 ** (free(width) - 1) - 32, (8,) * 8), ("1 page of 1", 0, (1,))):
                if len(sizes) == 1 and width != 256:
                    continue
                rows = [row(width, start + n) for n in range(sum(sizes) + 1)]
                want = "".join(f"{shown(rows[k:k + n])}|" for k, n in zip(accumulate(sizes, initial=0), sizes))
                yield Load(f"{width} keys, {name}, {place}", query(width), start, sizes, {**dict.fromkeys("sf", want), "k": rows[-1], "o": rows[0]})


def counted(program: Program) -> list[str]:
    lines = ["what one request does: equations told to the store (tell), digits of a number read (unrank), digits that the cursor turns (turn), copied",
             "keys that it passes (copy), copied bits that are worked out (val), and rows made (row, once for each and one more for each key)",
             "request | engine | tell | unrank | turn | copy | val | row"]
    for item in loads():
        for engine in ENGINES:
            answer, text = program.work(item.query.text(engine, item.start, item.sizes))
            if answer != item.wants[engine]:
                fail(f"{item.name}, {engine}: {answer}; expected {item.wants[engine]}")
            store, cursor = program.functions(text, "CA13H.Store"), program.functions(text, "CA28E.Cursor")
            cells = (store["tell"], program.functions(text, "CA26F.Digits")["unrank"], cursor["turn"], cursor["copy"], store["val"], program.functions(text, "CA15A.Translate")["row"])
            lines.append(" | ".join([item.name, engine, *map(str, cells)]))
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
        for engine in ENGINES:
            plan.append((item.name, engine, [item.query.text(engine, item.start, item.sizes)], [item.wants[engine]]))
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
