#!/usr/bin/env python3
"""Step CA26D: the number of different tuples of one block, compiled. What is printed is compared with an account that tries
every row and shares no code with the program, and what the program does is counted and timed (doc/reports/REPORT-CA26D.md).
Run by hand; the study's check covers agda/clients/CA26D and agda/test/refused/CA26D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26d/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26d/run.py record'    the same, but write agda/ca26d/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26d/run.py time'      write agda/ca26d/times.txt and raw.csv; needs an idle machine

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
STUDY: Final = HERE / "ca26d"
ROUNDS: Final = 7
REPEATED: Final = 100

_spec = importlib.util.spec_from_file_location("ca23f_run", HERE / "ca23f" / "run.py")
assert _spec and _spec.loader
earlier = importlib.util.module_from_spec(_spec)
sys.modules["ca23f_run"] = earlier
_spec.loader.exec_module(earlier)
Guard = earlier.Guard


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26d: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. It makes every assignment to the open requested keys, and tries it.

@dataclass(frozen=True)
class Query:
    asked: tuple[int, ...]
    given: tuple[tuple[int, int], ...]
    keys: tuple[int, ...]
    guards: tuple[Guard, ...]
    chosen: tuple[int, ...]

    def text(self, engine: str) -> str:
        numbers = [len(self.asked), *self.asked, len(self.given), *(n for pair in self.given for n in pair), len(self.keys), *self.keys,
                   len(self.guards), *(n for g in self.guards for n in (int(g.differ), g.left, g.right)), len(self.chosen), *self.chosen]
        return " ".join([engine, *map(str, numbers)])


@dataclass(frozen=True)
class Told:
    tuples: int
    solutions: int
    assignments: int


def told(q: Query) -> Told:
    known = dict(q.given)
    free = sorted({*q.asked, *q.keys} - set(known))
    values = [{**known, **dict(zip(free, bits, strict=True))} for bits in itertools.product((0, 1), repeat=len(free))]
    rows = [row for v in values for row in [tuple(v[k] for k in q.keys)] if all(g.holds(row) for g in q.guards)]
    return Told(len({tuple(row[x] for x in q.chosen) for row in rows}), len(set(rows)), len(rows))


def small(rng: random.Random) -> Iterator[Query]:
    """Blocks of up to six positions over five keys. The caller asks for all five, one of them twice, and for a sixth."""
    for _ in range(6000):
        keys = tuple(rng.randrange(5) for _ in range(rng.randrange(7)))
        term = lambda: rng.randrange(2 + len(keys)) if rng.random() < .15 or not keys else 2 + rng.randrange(len(keys))
        guards = tuple(Guard(rng.random() < .4, term(), term()) for _ in range(rng.randrange(6)))
        given = tuple((k, rng.randrange(2)) for k in range(5) if rng.random() < .15)
        chosen = tuple(rng.randrange(len(keys)) for _ in range(rng.randrange(5))) if keys else ()
        yield Query((3, 0, 5, 1, 3, 2, 4), given, keys, guards, chosen)


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca26d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca26d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca26d" / ".hpc")


def compared(program) -> list[str]:
    queries = list(small(random.Random(26)))
    every = program.path.parent / "all.tix"
    wants = [told(q) for q in queries]
    lines = {"d": lambda t: f"{t.tuples} {t.solutions} {t.assignments}", "l": lambda t: f"{t.tuples} {t.solutions}", "p": lambda t: f"{t.tuples}"}
    for engine, line in lines.items():
        for q, want, got in zip(queries, wants, program.ask([q.text(engine) for q in queries], every), strict=True):
            if got != line(want):
                fail(f"{q.text(engine)}: the program prints {got}; expected {line(want)}")
    wrong = sum(int(n) != t.tuples for t, n in zip(wants, program.ask([q.text("x") for q in queries], every), strict=True))
    if refused := [line for line in program.ask(["d", "d 0", "d 0 0 1 0 0 1 1", "q 0 0 0 0 0"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    seen = {"contradictions": sum(t.tuples == 0 for t in wants), "  with no position chosen": sum(t.tuples == 0 and not q.chosen for q, t in zip(queries, wants)),
            "possible, with no position chosen": sum(t.tuples == 1 and not q.chosen for q, t in zip(queries, wants)),
            "a key repeated in the block": sum(len(set(q.keys)) < len(q.keys) for q in queries), "a drawn key decided before": sum(bool(set(q.keys) & dict(q.given).keys()) for q in queries),
            "fewer tuples than solutions": sum(0 < t.tuples < t.solutions for t in wants), "fewer solutions than assignments": sum(0 < t.solutions < t.assignments for t in wants)}
    if not (wrong and all(seen.values())):
        fail("the cases are too weak")
    return [f"compared: {len(queries)} requests: the tuples by the walk, by the list and by prefixes; the solutions; the assignments",
            *(f"  {what}: {n}" for what, n in seen.items()), f"noticed: one factor for each chosen position, wrong at {wrong} requests", "refused: 4 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

WIDTH: Final = 12
SHAPES: Final = ("no guard", "pairs equal", "all equal", "contradiction")
CHOSEN: Final = (0, 1, 4, 8)
ENGINES: Final = ("d", "p", "l")


def request(shape: str, chosen: int) -> Query:
    """The first positions are chosen."""
    chain = tuple(Guard(False, k + 2, k + 3) for k in range(WIDTH - 1))
    guards = {"no guard": (), "pairs equal": chain[::2], "all equal": chain, "contradiction": (*chain, Guard(True, 2, WIDTH + 1))}[shape]
    keys = tuple(range(WIDTH))
    return Query(keys, (), keys, guards, keys[:chosen])


WIDE: Final = 40


def cases() -> Iterator[tuple[str, int, str, str, str]]:
    for shape in SHAPES:
        for chosen in CHOSEN:
            q = request(shape, chosen)
            t = told(q)
            for engine, want in zip(ENGINES, (f"{t.tuples} {t.solutions} {t.assignments}", f"{t.tuples}", f"{t.tuples} {t.solutions}"), strict=True):
                yield shape, chosen, engine, q.text(engine), want
    # A block that can't be listed: positions 2x and 2x + 1 are equal, and the first ones are chosen.
    keys = tuple(range(WIDE))
    for chosen in (8, WIDE):
        q = Query(keys, (), keys, tuple(Guard(False, k + 2, k + 3) for k in range(0, WIDE, 2)), keys[:chosen])
        yield f"{WIDE} keys, pairs equal", chosen, "d", q.text("d"), f"{2 ** (chosen // 2)} {2 ** (WIDE // 2)} {2 ** (WIDE // 2)}"


COUNTED: Final = (("CA13H.Store", "solve"), ("CA13H.Store", "meet"), ("CA20E.Count", "completions"), ("CA13H.Enumerate", "extend"), ("CA24K.Classes", "mentions"), ("CA26D.Listed", "found"), ("CA26D.Count", "double'94'"))


def counted(program) -> list[str]:
    lines = [f"what one request enters, for one block of {WIDTH} keys: starts of the solver (CA13H.Store.solve), steps along the store (CA13H.Store.meet), questions of CA21J (CA20E.Count.completions),",
             "rows built, whole or in part (CA13H.Enumerate.extend), looks at a coordinate (CA24K.Classes.mentions), comparisons of tuples (CA26D.Listed.found) and doublings (CA26D.Count.double^).",
             "d: the walk. p: CA21J's prefixes. l: the list", "guards, chosen positions, engine | answer | starts | steps | questions | rows | looks | comparisons | doublings"]
    for shape, chosen, engine, text, want in cases():
        answer, counts = program.work(text)
        if answer != want:
            fail(f"{shape}, {chosen}, {engine}: {answer}; expected {want}")
        lines.append(f"{shape}, {chosen}, {engine} | {answer} | " + " | ".join(str(program.functions(counts, module)[name]) for module, name in COUNTED))
    return lines


def timed(program) -> tuple[str, list[tuple[str, int, str, int, float]]]:
    every = [*cases(), ("nothing", 0, "-", "", "")]
    raw: list[tuple[str, int, str, int, float]] = []

    def once(text: str, want: str) -> float:
        requests = "\n".join([text] * REPEATED) if text else ""
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=requests, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if set(done.stdout.split("\n")[:-1]) != ({want} if text else set()):
            fail(f"{text}: {done.stdout}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for shape, chosen, engine, text, want in random.Random(number).sample(every, len(every)):
            taken = once(text, want)
            if number >= 0:
                raw.append((shape, chosen, engine, number, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "guards, chosen positions, engine | time | allocated | live"]
    for shape, chosen, engine, text, _ in every:
        times = [t for a, b, c, _, t in raw if (a, b, c) == (shape, chosen, engine)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([text] * REPEATED), capture_output=True, text=True, check=True)
        numbers = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{shape}, {chosen}, {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {numbers['bytes allocated']} | {numbers['max_bytes_used']}")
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
                csv.writer(file).writerows([("guards", "chosen", "engine", "round", "milliseconds"), *raw])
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
