#!/usr/bin/env python3
"""Step CA26T: whole prefixes of a block skipped in selection, compiled. What is printed is compared with an account that
goes through every row and knows no store, and what the program does is counted and timed (doc/reports/REPORT-CA26T.md).
Run by hand; the study's check covers agda/clients/CA26T and agda/test/refused/CA26T only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26t/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26t/run.py record'    the same, but write agda/ca26t/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26t/run.py time'      write agda/ca26t/times.txt and raw.csv; needs an idle machine

The guards and the reader of GHC's counts are those of agda/ca23f/run.py. Needs `agda` of the study's pin on the PATH, and
works on a copy.
"""
import csv
import importlib.util
import itertools
import os
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections.abc import Iterator
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca26t"
ROUNDS: Final = 7
REPEATED: Final = 5

_spec = importlib.util.spec_from_file_location("ca23f_run", HERE / "ca23f" / "run.py")
assert _spec and _spec.loader
earlier = importlib.util.module_from_spec(_spec)
sys.modules["ca23f_run"] = earlier
_spec.loader.exec_module(earlier)
Guard = earlier.Guard


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26t: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. It tries every row of the block, in order, and sorts the rows that hold by the bits of the paid keys. It
# never uses that prefixes are alike.

@dataclass(frozen=True)
class Query:
    fuel: int
    weight: int
    place: int
    given: tuple[tuple[int, int], ...]
    keys: tuple[int, ...]
    guards: tuple[Guard, ...]

    def text(self, engine: str) -> str:
        return " ".join(map(str, [engine, self.fuel, self.weight, self.place, len(self.given), *(n for pair in self.given for n in pair), len(self.keys), *self.keys,
                                  len(self.guards), *(n for g in self.guards for n in (int(g.differ), g.left, g.right))]))

    def open(self) -> list[int]:
        return [k for k in dict.fromkeys(self.keys) if k not in dict(self.given)]

    def rows(self) -> list[str]:
        known, found = dict(self.given), []
        for row in itertools.product((0, 1), repeat=len(self.keys)):
            bits = dict(zip(self.keys, row))
            if all(bits[k] == b == known.get(k, b) for k, b in zip(self.keys, row)) and all(g.holds(row) for g in self.guards):
                found.append("".join(map(str, row)))
        return found


@dataclass(frozen=True)
class Answers:
    counts: str
    stopped: str
    every: str
    one: str
    row: str


def answers(q: Query) -> Answers:
    rows, first = q.rows(), q.open()[:q.fuel]
    at = [q.keys.index(k) for k in first]
    groups = [len(list(rows)) for _, rows in itertools.groupby(rows, lambda row: [row[x] for x in at])]
    if len(set(groups)) > 1 or groups and groups[0].bit_count() != 1:
        fail(f"the prefixes are not alike: {q}")
    all_of = [f"{row}:{j}" for row in rows for j in range(q.weight)]
    return Answers(f"{len(groups)} {groups[0].bit_length() - 1} {len(rows)}" if rows else "0 - 0", str(len(groups) if q.fuel < len(q.open()) else 0), " ".join([*all_of, "none"]),
                   all_of[q.place] if q.place < len(all_of) else "none", rows[q.place // q.weight] if q.place < len(all_of) else "none")


def small(rng: random.Random) -> Iterator[Query]:
    """Blocks of up to six positions over one to six keys, some of them decided; up to three guards"""
    for _ in range(3000):
        among = rng.randrange(1, 7)
        keys = tuple(rng.randrange(among) for _ in range(rng.randrange(7)))
        term = lambda: rng.randrange(2 + len(keys)) if rng.random() < .15 or not keys else 2 + rng.randrange(len(keys))
        guards = tuple(Guard(rng.random() < .4, term(), term()) for _ in range(rng.randrange(4)))
        given = tuple((k, rng.randrange(2)) for k in range(5) if rng.random() < .15)
        yield Query(rng.randrange(5), rng.randrange(1, 4), rng.randrange(20), given, keys, guards)


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca26t"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca26t", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca26t" / ".hpc")


def compared(program) -> list[str]:
    lines = answered(program, list(small(random.Random(26))))
    weightless = [replace(q, weight=0) for q in small(random.Random(27))][:500]
    if any(w.one != "none" for w in same(program, weightless)):
        fail("an assignment of weight zero")
    return [*lines, f"compared: {len(weightless)} requests of weight zero, where no engine has an assignment"]


def same(program, queries: list[Query]) -> list[Answers]:
    """The answers by the account, after every engine has given the same"""
    every = program.path.parent / "all.tix"
    want = [answers(q) for q in queries]
    for engine, expected in {"n": [w.counts for w in want], "c": [w.stopped for w in want], "a": [w.every for w in want], "q": [w.one for w in want], "l": [w.row for w in want], "d": [w.row for w in want]}.items():
        for q, w, got in zip(queries, expected, program.ask([q.text(engine) for q in queries], every), strict=True):
            if got != w:
                fail(f"{q.text(engine)}: the program prints {got!r}; expected {w!r}")
    return want


def answered(program, queries: list[Query]) -> list[str]:
    every = program.path.parent / "all.tix"
    want = same(program, queries)
    if refused := [line for line in program.ask(["a", "a 1", "a 0 1 0 0 1", "q 0 1 0 0 0", "z 0 1 0 0 0 0"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    wrong = sum(got != w.every for w, got in zip(want, program.ask([q.text("x") for q in queries], every)))
    impossible = lambda q, w: 0 < int(w.counts.split()[0]) < 2 ** min(q.fuel, len(q.open()))
    seen = {"no solution": sum(w.counts == "0 - 0" for w in want), "two possible prefixes or more, each with two solutions or more": sum(w.counts[0] not in "01" and w.counts.split()[1] != "0" for w in want),
            "possible and impossible prefixes": sum(map(impossible, queries, want)), "the block is stopped": sum(q.fuel < len(q.open()) for q in queries),
            "a repeated key": sum(len(set(q.keys)) < len(q.keys) for q in queries), "a drawn key decided before": sum(bool(set(q.keys) & dict(q.given).keys()) for q in queries),
            "more than one assignment for a solution": sum(q.weight > 1 and w.row != "none" for q, w in zip(queries, want))}
    if not (wrong and all(seen.values())):
        fail("the cases are too weak")
    return [f"compared: {len(queries)} requests: the three counts, CA25E's count, every assignment by skipping, and one by skipping, by the list and by CA26F's numbers",
            *(f"  {what}: {n}" for what, n in seen.items()), f"noticed: impossible prefixes skipped as if they had solutions, other answers at {wrong} requests", "refused: 5 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

def pairs(names: int, differ: bool, far: bool) -> tuple[Guard, ...]:
    """The first half against the second, or neighbours"""
    return tuple(Guard(differ, 2 + x, 2 + x + names // 2) if far else Guard(differ, 2 + 2 * x, 3 + 2 * x) for x in range(names // 2))


def block(names: int, guards: tuple[Guard, ...], fuel: int, place: int) -> Query:
    return Query(fuel, 1, place, (), tuple(range(names)), guards)


# With each case: the engines, the row and the counts, by hand
CASES: Final[dict[str, tuple[Query, str, str, str]]] = {
    "16 names, no guard, 8 paid, the last": (block(16, (), 8, 2 ** 16 - 1), "qld", "1" * 16, "256 8 65536"),
    "16 names, no guard, 8 paid, the first": (block(16, (), 8, 0), "qld", "0" * 16, "256 8 65536"),
    "16 names, no guard, 4 paid, the last": (block(16, (), 4, 2 ** 16 - 1), "q", "1" * 16, "16 12 65536"),
    "16 names, opposite neighbours, 8 paid, the last": (block(16, pairs(16, True, False), 8, 255), "qld", "10" * 8, "16 4 256"),
    "16 names, halves equal, 8 paid, the last": (block(16, pairs(16, False, True), 8, 255), "qld", "1" * 16, "256 0 256"),
    "40 names, no guard, 4 paid, the first of the last prefix": (block(40, (), 4, 15 * 2 ** 36), "nqd", "1111" + "0" * 36, f"16 36 {2 ** 40}")}


def cases() -> Iterator[tuple[str, str, str, str]]:
    for name, (q, engines, row, numbers) in CASES.items():
        for engine in engines:
            yield name, engine, q.text(engine), {"n": numbers, "q": row + ":0"}.get(engine, row)


COUNTED: Final = (("CA15A.Solve", "store"), ("CA13H.Store", "meet"), ("CA13H.Enumerate", "extend"), ("CA26T.Prefixes", "prefix'45'of"), ("CA26T.Prefixes", "hidden"))


def counted(program) -> list[str]:
    lines = ["what one request enters: the solver (CA15A.Solve.store), steps along its store (CA13H.Store.meet), rows of a part of the names made from a store (CA13H.Enumerate.extend),",
             "entries passed in selection (CA26T.Prefixes.prefix-of) and names asked for being hidden (its hidden). q: skipping. l: CA19B's list. d: CA26F's numbers. n: the three counts", "block, engine | store | meet | extend | prefix-of | hidden"]
    for name, engine, text, want in cases():
        answer, found = program.work(text)
        if answer.strip() != want:
            fail(f"{name}, {engine}: {answer}; expected {want}")
        lines.append(f"{name}, {engine} | " + " | ".join(str(program.functions(found, module)[f]) for module, f in COUNTED))
    return lines


def timed(program) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [*cases(), ("nothing", "-", "", "")]
    raw: list[tuple[str, str, int, float]] = []

    def once(text: str, want: str) -> float:
        requests = "\n".join([text] * REPEATED) if text else ""
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=requests, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if {line.strip() for line in done.stdout.split("\n")[:-1]} != ({want} if text else set()):
            fail(f"{text}: {done.stdout}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for name, engine, text, want in random.Random(number).sample(every, len(every)):
            taken = once(text, want)
            if number >= 0:
                raw.append((name, engine, number, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "names, engine | time | allocated | live"]
    for name, engine, text, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (name, engine)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([text] * REPEATED), capture_output=True, text=True, check=True)
        found = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{name}, {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {found['bytes allocated']} | {found['max_bytes_used']}")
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
                csv.writer(file).writerows([("names", "engine", "round", "milliseconds"), *raw])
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
