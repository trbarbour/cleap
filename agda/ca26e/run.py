#!/usr/bin/env python3
"""Step CA26E: one link for each later place of a key, compiled. What is printed is compared with an account that tries
every row and shares no code with the program, and what the program does is counted and timed (doc/reports/REPORT-CA26E.md).
Run by hand; the study's check covers agda/clients/CA26E and agda/test/refused/CA26E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26e/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26e/run.py record'    the same, but write agda/ca26e/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26e/run.py time'      write agda/ca26e/times.txt and raw.csv; needs an idle machine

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
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca26e"
ROUNDS: Final = 7
REPEATED: Final = 100

_spec = importlib.util.spec_from_file_location("ca23f_run", HERE / "ca23f" / "run.py")
assert _spec and _spec.loader
earlier = importlib.util.module_from_spec(_spec)
sys.modules["ca23f_run"] = earlier
_spec.loader.exec_module(earlier)
Guard = earlier.Guard


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26e: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. It tries every row of the block's positions, in order, and compares the positions of a key in pairs.

@dataclass(frozen=True)
class Query:
    given: tuple[tuple[int, int], ...]
    keys: tuple[int, ...]
    guards: tuple[Guard, ...]

    def text(self, engine: str) -> str:
        numbers = [len(self.given), *(n for pair in self.given for n in pair), len(self.keys), *self.keys, len(self.guards), *(n for g in self.guards for n in (int(g.differ), g.left, g.right))]
        return " ".join([engine, *map(str, numbers)])


def rows(q: Query, aliases: bool = True) -> str:
    known = dict(q.given)
    here = range(len(q.keys))
    good = (row for row in itertools.product((0, 1), repeat=len(q.keys))
            if all(row[x] == known.get(q.keys[x], row[x]) for x in here) and all(g.holds(row) for g in q.guards)
            and not (aliases and any(q.keys[x] == q.keys[y] and row[x] != row[y] for x, y in itertools.combinations(here, 2))))
    return "".join("".join(map(str, row)) + " " for row in good)


@dataclass(frozen=True)
class Numbers:
    before: int
    links: int
    compared: int
    price: int

    def line(self) -> str:
        return f"{self.before} {self.links} {self.compared} {self.price}"


def numbers(q: Query) -> Numbers:
    decided = {k for k, _ in q.given}
    places = [q.keys.count(k) for k in dict.fromkeys(q.keys)]
    preset = sum(k in decided for k in q.keys)
    compared = 0
    for x, k in enumerate(q.keys):
        if k not in decided:
            seen = [j for j in dict.fromkeys(q.keys[:x]) if j not in decided][::-1]
            compared += seen.index(k) + 1 if k in seen else len(seen)
    price = len(set(q.keys) - decided)
    return Numbers(preset + sum(p * (p - 1) // 2 for p in places), len(q.keys) - price, compared, price)


def small(rng: random.Random) -> Iterator[Query]:
    """Blocks of up to seven positions over one to five keys, some of them decided, once or twice"""
    for _ in range(5000):
        among = rng.randrange(1, 6)
        keys = tuple(rng.randrange(among) for _ in range(rng.randrange(8)))
        term = lambda: rng.randrange(2 + len(keys)) if rng.random() < .15 or not keys else 2 + rng.randrange(len(keys))
        guards = tuple(Guard(rng.random() < .4, term(), term()) for _ in range(rng.randrange(4)))
        given = tuple((k, rng.randrange(2)) for k in range(5) if rng.random() < .15)
        yield Query(given, keys, guards)


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca26e"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca26e", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca26e" / ".hpc")


def compared(program) -> list[str]:
    queries = list(small(random.Random(26)))
    every = program.path.parent / "all.tix"
    want_rows, want = [rows(q) for q in queries], [numbers(q) for q in queries]
    for engine, wants in {"r": want_rows, "o": want_rows, "x": [rows(q, False) for q in queries], "n": [w.line() for w in want],
                          "s": (found := ["possible" if r or not q.keys and all(g.holds(()) for g in q.guards) else "impossible" for q, r in zip(queries, want_rows)]), "t": found}.items():
        for q, w, got in zip(queries, wants, program.ask([q.text(engine) for q in queries], every), strict=True):
            if got != w:
                fail(f"{q.text(engine)}: the program prints {got}; expected {w}")
    if out := [q for q, w in zip(queries, want) if not (w.links <= w.before and w.links + w.price == len(q.keys) and w.compared <= len(q.keys) * (len(q.keys) - 1) // 2)]:
        fail(f"an order is broken: {out[0].text('n')}")
    wrong = sum(rows(q, False) != r for q, r in zip(queries, want_rows))
    if refused := [line for line in program.ask(["r", "r 0", "r 0 1 0 0 1", "q 0 0 0"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    seen = {"impossible": found.count("impossible"), "a key with three places or more": sum(max(map(q.keys.count, q.keys), default=0) > 2 for q in queries),
            "a drawn key decided before": sum(bool(set(q.keys) & dict(q.given).keys()) for q in queries), "fewer conditions than before": sum(w.links < w.before for w in want),
            "as many conditions": sum(w.links == w.before for w in want), "fewer comparisons than pairs": sum(w.compared < len(q.keys) * (len(q.keys) - 1) // 2 for q, w in zip(queries, want))}
    if not (wrong and all(seen.values())):
        fail("the cases are too weak")
    return [f"compared: {len(queries)} requests: the ordered rows by the links and by CA19B's conditions, whether any is left, both numbers of conditions, the comparisons and the price",
            *(f"  {what}: {n}" for what, n in seen.items()), f"noticed: no condition for repeated keys, other rows at {wrong} requests", "refused: 4 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

WIDTH: Final = 48
SHAPES: Final[dict[str, tuple[int, ...]]] = {"one key": (0,) * WIDTH, "all keys different": tuple(range(WIDTH)), "8 keys in turns": tuple(x % 8 for x in range(WIDTH)),
                                             "8 keys in groups": tuple(x // 6 for x in range(WIDTH)), "24 keys in turns": tuple(x % 24 for x in range(WIDTH))}
GIVEN: Final = {"open": (), "key 0 decided": ((0, 1),)}


def cases() -> Iterator[tuple[str, str, str, str, str]]:
    for shape, keys in SHAPES.items():
        for start, given in GIVEN.items():
            for engine in "st":
                yield shape, start, engine, Query(given, keys, ()).text(engine), "possible"


COUNTED: Final = (("CA26E.Linked", "representative"), ("CA26E.Pairs", "told'45'same"), ("CA14C.Program", "map"), ("CA13H.Store", "tell"), ("CA13H.Store", "meet"))


def counted(program) -> list[str]:
    lines = [f"for one block of {WIDTH} positions, no guard. The numbers by the program: conditions of CA19B, conditions here, keys compared here, price; CA19B compares {WIDTH * (WIDTH - 1) // 2} pairs of keys",
             *(f"  {shape}, {start}: {numbers(Query(given, keys, ())).line()}" for shape, keys in SHAPES.items() for start, given in GIVEN.items()),
             "what one request enters: the search for a representative (CA26E.Linked.representative), CA19B's comparison (CA26E.Pairs.told-same), renaming conditions (CA14C.Program.map),",
             "conditions told to the store (CA13H.Store.tell) and steps along it (CA13H.Store.meet). s: links. t: CA19B's conditions", "keys, decisions, engine | representative | told-same | map | tell | meet"]
    if [line.split(": ")[1] for line in lines[1:1 + 2 * len(SHAPES)]] != program.ask([Query(given, keys, ()).text("n") for keys in SHAPES.values() for given in GIVEN.values()], program.path.parent / "all.tix"):
        fail("the numbers of the large blocks differ")
    for shape, start, engine, text, want in cases():
        answer, counts = program.work(text)
        if answer != want:
            fail(f"{shape}, {start}, {engine}: {answer}; expected {want}")
        lines.append(f"{shape}, {start}, {engine} | " + " | ".join(str(program.functions(counts, module)[name]) for module, name in COUNTED))
    return lines


def timed(program) -> tuple[str, list[tuple[str, str, str, int, float]]]:
    every = [*cases(), ("nothing", "-", "-", "", "")]
    raw: list[tuple[str, str, str, int, float]] = []

    def once(text: str, want: str) -> float:
        requests = "\n".join([text] * REPEATED) if text else ""
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=requests, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if set(done.stdout.split("\n")[:-1]) != ({want} if text else set()):
            fail(f"{text}: {done.stdout}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for shape, start, engine, text, want in random.Random(number).sample(every, len(every)):
            taken = once(text, want)
            if number >= 0:
                raw.append((shape, start, engine, number, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "keys, decisions, engine | time | allocated | live"]
    for shape, start, engine, text, _ in every:
        times = [t for a, b, c, _, t in raw if (a, b, c) == (shape, start, engine)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([text] * REPEATED), capture_output=True, text=True, check=True)
        numbers = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{shape}, {start}, {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {numbers['bytes allocated']} | {numbers['max_bytes_used']}")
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
                csv.writer(file).writerows([("keys", "decisions", "engine", "round", "milliseconds"), *raw])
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
