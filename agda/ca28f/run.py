#!/usr/bin/env python3
"""Step CA28F: units for looking into stopped splits, compiled. What is printed is compared with an account that tries every
row and shares no code with the program, and what the program does is counted and timed (doc/reports/REPORT-CA28F.md).
Run by hand; the study's check covers agda/clients/CA28F and agda/test/refused/CA28F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28f/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28f/run.py record'    the same, but write agda/ca28f/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28f/run.py time'      write agda/ca28f/times.txt and raw.csv; needs an idle machine

The requests, the plans and the reader of GHC's counts are those of agda/ca23f/run.py. Needs `agda` of the study's pin on the
PATH, and works on a copy.
"""
import csv
import importlib.util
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
from itertools import islice
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca28f"
ROUNDS: Final = 7
REPEATED: Final = 5

_spec = importlib.util.spec_from_file_location("ca23f_run", HERE / "ca23f" / "run.py")
assert _spec and _spec.loader
earlier = importlib.util.module_from_spec(_spec)
sys.modules["ca23f_run"] = earlier
_spec.loader.exec_module(earlier)
Block, Split, Query, Guard = earlier.Block, earlier.Split, earlier.Query, earlier.Guard


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28f: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. It makes every assignment to the open requested keys, and tries it.

@dataclass(frozen=True)
class Counted:
    winners: int
    paid: bool


@dataclass(frozen=True)
class Closed:
    known: dict[int, int]
    split: "earlier.Split"
    rows: int


Piece = Counted | Closed


def pieces(p, keys: tuple[int, ...], known: dict[int, int], fuel: int) -> list[Piece]:
    while isinstance(p, Split) and p.key in known:
        p = p.right if known[p.key] else p.left
    if isinstance(p, Block):
        return [Counted(sum(earlier.wins(p, value) for value in earlier.assignments(keys, known)), len(set(p.keys) - known.keys()) <= fuel)]
    if fuel == 0:
        return [Closed(known, p, sum(1 for _ in earlier.assignments(keys, known)))]
    return [piece for bit, side in enumerate((p.left, p.right)) for piece in pieces(side, keys, {**known, p.key: bit}, fuel - 1)]


@dataclass(frozen=True)
class Seen:
    pieces: list[Piece]
    unused: int
    cut: bool

    def bounds(self) -> tuple[int, int]:
        sure = sum(x.winners for x in self.pieces if isinstance(x, Counted))
        return sure, sure + sum(x.rows for x in self.pieces if isinstance(x, Closed))

    def line(self) -> str:
        blocks = sum(isinstance(x, Counted) for x in self.pieces)
        least, most = self.bounds()
        return f"{least} {most} {'cut' if self.cut else 'exhausted'} {blocks} {len(self.pieces) - blocks} {self.unused}"


def looked(q: Query, units: int, wide: bool) -> Seen:
    """One list after another is made, so each number of units is an account of its own."""
    now = pieces(q.plan, q.keys, dict(q.given), q.fuel)
    cut = any(isinstance(x, Closed) or not x.paid for x in now)
    while units and (places := [at for at, x in enumerate(now) if isinstance(x, Closed)]):
        at = max(places, key=lambda place: (now[place].rows, -place)) if wide else places[0]
        now[at:at + 1] = pieces(now[at].split, q.keys, now[at].known, 1)
        units -= 1
    return Seen(now, units, cut)


def without(q: Query) -> str:
    seen = looked(q, 0, False)
    return " ".join(seen.line().split()[:4])


def to_open(q: Query) -> int:
    count, now = 0, pieces(q.plan, q.keys, dict(q.given), 0)
    while now:
        if isinstance(x := now.pop(), Closed):
            count += 1
            now += pieces(x.split, q.keys, x.known, 1)
    return count


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca28f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca28f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca28f" / ".hpc")


def larger(rng: random.Random) -> Iterator[Query]:
    """Plans with up to five splits on a path, over six keys, that are all requested. Little fuel, so that splits are stopped"""
    def block():
        keys = tuple(rng.randrange(6) for _ in range(rng.randrange(3)))
        term = lambda: rng.randrange(2 + len(keys))
        return Block(keys, tuple(Guard(rng.random() < .4, term(), term()) for _ in range(rng.randrange(3))))

    def plan(depth: int):
        return block() if depth == 0 or rng.random() < .2 else Split(rng.randrange(6), plan(depth - 1), plan(depth - 1))

    for n in range(2000):
        yield Query(n % 3, (0, 1, 2, 3, 4, 5), tuple((k, rng.randrange(2)) for k in range(6) if rng.random() < .1), Split(rng.randrange(6), plan(4), plan(4)))


def asked(q: Query, engine: str, units: int) -> str:
    letter, numbers = q.text(engine).split(" ", 1)
    return f"{letter} {units} {numbers}"


def compared(program) -> list[str]:
    plans = [*islice(earlier.small(random.Random(28)), 0, None, 5), *larger(random.Random(28))]
    pairs = [(q, n % 7) for n, q in enumerate(plans)]
    every = program.path.parent / "all.tix"
    left, wide, before = [looked(q, k, False) for q, k in pairs], [looked(q, k, True) for q, k in pairs], [looked(q, 0, False) for q, _ in pairs]
    wants = {"o": [x.line() for x in left], "w": [x.line() for x in wide], "z": [without(q) for q, _ in pairs], "e": [str(to_open(q)) for q, _ in pairs],
             "x": [without(replace(q, fuel=q.fuel + k)) for q, k in pairs]}
    for engine, want in wants.items():
        for (q, k), w, got in zip(pairs, want, program.ask([asked(q, engine, k) for q, k in pairs], every), strict=True):
            if got != w:
                fail(f"{asked(q, engine, k)}: the program prints {got}; expected {w}")
    for (q, k), z, opens, *both in zip(pairs, before, wants["e"], left, wide, strict=True):
        for x in both:
            (a, b), (c, d) = z.bounds(), x.bounds()
            if not (a <= c <= earlier.final(q) <= d <= b and (k < int(opens) or c == d) and len(x.pieces) + x.unused == len(z.pieces) + k):
                fail(f"a bound is broken: {asked(q, 'o', k)}")
    if refused := [line for line in program.ask(["o", "o 0", "o 1 0", "w 0 0 1 5 0", "q 0 0 0 0 0 0 0"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    seen = {"with a closed split before": sum(any(isinstance(x, Closed) for x in z.pieces) for z in before), "narrower after the units": sum(z.bounds() != x.bounds() for z, x in zip(before, left)),
            "one number, and the search is cut": sum(x.cut and x.bounds()[0] == x.bounds()[1] != z.bounds()[1] for z, x in zip(before, left)), "a unit is left over": sum(x.unused > 0 for x in left),
            "a unit is used and the bounds stay": sum(z.bounds() == x.bounds() and x.unused < k for z, x, (_, k) in zip(before, left, pairs)),
            "leftmost first is narrower": sum(narrower(x, y) for x, y in zip(left, wide)), "widest first is narrower": sum(narrower(y, x) for x, y in zip(left, wide))}
    wrong = sum(x.line().split()[2] != f.split()[2] for x, f in zip(left, wants["x"]))
    if not (wrong and all(seen.values())):
        fail(f"the cases are too weak: {seen}")
    return [f"compared: {len(pairs)} requests with 0 to 6 units: both orders with bounds, status, counted blocks, closed splits and units left; CA25D without units; and the units that open everything",
            *(f"  {what}: {n}" for what, n in seen.items()), f"noticed: the units given to the search instead, another status at {wrong} requests", "refused: 5 malformed requests"]


def narrower(x: Seen, y: Seen) -> bool:
    (a, b), (c, d) = x.bounds(), y.bounds()
    return b - a < d - c


# ---------------------------------------------------------------------------------------------------------------------

def deep(depth: int) -> Query:
    """Each split has a block on its right, where the next key wins if it is 1. The left side goes on."""
    p = Block((), ())
    for key in reversed(range(depth)):
        p = Split(key, p, Block((key + 1,), (Guard(False, 2, 1),)))
    return Query(0, tuple(range(depth + 1)), (), p)


def full(depth: int) -> Query:
    """All 2^depth blocks are there. The one at the end wins if the last key is 1."""
    def side(key: int):
        return Block((depth,), (Guard(False, 2, 1),)) if key == depth else Split(key, side(key + 1), side(key + 1))
    return Query(0, tuple(range(depth + 1)), (), side(0))


def two_wide(width: int) -> Query:
    """Below the root two splits, and each row of `width` keys reaches one of them. A side wins if the split's bit is 1."""
    side = Split(1, Block((), (Guard(False, 0, 1),)), Block((), ()))
    return Query(0, tuple(range(width)), (), Split(0, side, side))


def contradictory(width: int) -> Query:
    keys = tuple(range(1, width + 1))
    cycle = (*(Guard(True, k + 2, k + 3) for k in range(width - 1)), Guard(True, width + 1, 2))
    return Query(0, tuple(range(width + 1)), (), Split(0, Block(keys, cycle), Block(keys, cycle)))


def cases() -> Iterator[tuple[str, str, int, str, str]]:
    two = 2 ** 14
    yield "two contradictory blocks of 13 keys", "o", 0, asked(contradictory(13), "o", 0), f"0 {two} cut 0 1 0"
    yield "two contradictory blocks of 13 keys", "o", 1, asked(contradictory(13), "o", 1), "0 0 cut 2 0 0"
    size = 64
    for units in (0, 8, 32, 64):
        # After k splits: half of the rows of each side that was counted, and the rest may win.
        sure, left = sum(2 ** (size - 1 - n) for n in range(units)), 2 ** (size + 1 - units)
        want = f"{sure} {sure + left} cut {units} 1 0" if units < size else f"{sure + 2} {sure + 2} cut {size + 1} 0 0"
        yield "a deep plan of 64 splits", "o", units, asked(deep(size), "o", units), want
        yield "a deep plan of 64 splits", "w", units, asked(deep(size), "w", units), want
    yield "a deep plan of 64 splits", "z", 64, asked(replace(deep(size), fuel=64), "z", 0), f"{2 ** 64 + 1} {2 ** 64 + 1} cut 65"
    half = 2 ** 63
    for units, want in ((1, f"0 {4 * half} cut 0 2 0"), (2, f"{half} {3 * half} cut 2 1 0"), (3, f"{2 * half} {2 * half} cut 4 0 0")):
        for engine in "ow":
            yield "two splits with 2^64 rows each", engine, units, asked(two_wide(65), engine, units), want
    for units in (0, 32, 255):
        for engine, wide in (("o", False), ("w", True)):
            yield "a full plan of 255 splits", engine, units, asked(full(8), engine, units), looked(full(8), units, wide).line()
    yield "a full plan of 255 splits", "z", 8, asked(replace(full(8), fuel=8), "z", 0), "256 256 cut 256"


COUNTED: Final = (("CA15A.Solve", "store"), ("CA28F.Inspect", "open'45'at"), ("CA28F.Inspect", "widths"), ("CA18D.Word", "need"), ("Kics.Runtime", "decided"))


def counted(program) -> list[str]:
    lines = ["what one request enters: starts of the solver (CA15A.Solve.store), steps to the split that is opened (CA28F.Inspect.open-at), steps over the pieces for their rows (its",
             "widths), numbers of rows (CA18D.Word.need) and questions for a decided key (Kics.Runtime.decided). o: leftmost first. w: widest first. z: CA25D with that much fuel",
             "plan, engine, units | answer | starts | open-at | widths | need | decided"]
    for shape, engine, units, text, want in cases():
        answer, counts = program.work(text)
        if answer != want:
            fail(f"{shape}, {engine} {units}: {answer}; expected {want}")
        numbers = [program.functions(counts, module)[name] for module, name in COUNTED]
        if numbers[0] != int(want.split()[3]):
            fail(f"{shape}, {engine} {units}: the solver is started {numbers[0]} times")
        lines.append(f"{shape}, {engine}, {units} | {answer} | " + " | ".join(map(str, numbers)))
    return lines


def timed(program) -> tuple[str, list[tuple[str, str, int, int, float]]]:
    every = [*cases(), ("nothing", "-", 0, "", "")]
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
        for shape, engine, width, text, want in random.Random(number).sample(every, len(every)):
            taken = once(text, want)
            if number >= 0:
                raw.append((shape, engine, width, number, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "plan, engine, units | time | allocated | live"]
    for shape, engine, width, text, _ in every:
        times = [t for a, b, c, _, t in raw if (a, b, c) == (shape, engine, width)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([text] * REPEATED), capture_output=True, text=True, check=True)
        numbers = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{shape}, {engine}, {width} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {numbers['bytes allocated']} | {numbers['max_bytes_used']}")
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
                csv.writer(file).writerows([("plan", "engine", "units", "round", "milliseconds"), *raw])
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
