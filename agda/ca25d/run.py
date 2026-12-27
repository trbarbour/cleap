#!/usr/bin/env python3
"""Step CA25D: the winners of a stopped block, counted from the solver's store, compiled. What is printed is compared with an
account that tries every row and shares no code with the program, and what the program does is counted and timed
(doc/reports/REPORT-CA25D.md). Run by hand; the study's check covers agda/clients/CA25D and agda/test/refused/CA25D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca25d/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25d/run.py record'    the same, but write agda/ca25d/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25d/run.py time'      write agda/ca25d/times.txt and raw.csv; needs an idle machine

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
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca25d"
ROUNDS: Final = 7
REPEATED: Final = 5

_spec = importlib.util.spec_from_file_location("ca23f_run", HERE / "ca23f" / "run.py")
assert _spec and _spec.loader
earlier = importlib.util.module_from_spec(_spec)
sys.modules["ca23f_run"] = earlier
_spec.loader.exec_module(earlier)
Block, Split, Query, Guard = earlier.Block, earlier.Split, earlier.Query, earlier.Guard


def fail(message: str) -> NoReturn:
    sys.exit(f"ca25d: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. It makes every assignment to the open requested keys, and tries it.

@dataclass(frozen=True)
class Told:
    least: int
    most: int
    cut: bool
    starts: int

    def line(self) -> str:
        return f"{self.least} {self.most} {'cut' if self.cut else 'exhausted'} {self.starts}"


def told(p, keys: tuple[int, ...], known: dict[int, int], fuel: int) -> Told:
    match p:
        case Split():
            if p.key in known:
                return told(p.right if known[p.key] else p.left, keys, known, fuel)
            if fuel == 0:
                return Told(0, sum(1 for _ in earlier.assignments(keys, known)), True, 0)
            a, b = (told(side, keys, {**known, p.key: bit}, fuel - 1) for bit, side in enumerate((p.left, p.right)))
            return Told(a.least + b.least, a.most + b.most, a.cut or b.cut, a.starts + b.starts)
        case _:
            winners = sum(earlier.wins(p, value) for value in earlier.assignments(keys, known))
            return Told(winners, winners, len({k for k in p.keys if k not in known}) > fuel, 1)


def blocks(rng: random.Random) -> Iterator[Query]:
    """Single blocks with many repeated keys and longer lists of guards; all six keys are requested, twice in part"""
    for _ in range(1500):
        keys = tuple(rng.randrange(6) for _ in range(rng.randrange(9)))
        term = lambda: rng.randrange(2 + len(keys)) if rng.random() < .1 or not keys else 2 + rng.randrange(len(keys))
        guards = tuple(Guard(rng.random() < .5, term(), term()) for _ in range(rng.randrange(8)))
        given = tuple((k, rng.randrange(2)) for k in range(6) if rng.random() < .15)
        yield Query(rng.randrange(4), (3, 0, 5, 1, 3, 2, 4, 0), given, Block(keys, guards))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca25d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca25d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca25d" / ".hpc")


def compared(program) -> list[str]:
    rng = random.Random(25)
    plans, single = list(earlier.small(rng)), list(blocks(rng))
    queries = plans + single
    every = program.path.parent / "all.tix"
    wants = [told(q.plan, q.keys, dict(q.given), q.fuel) for q in queries]
    olds = [earlier.told(q.plan, q.keys, dict(q.given), q.fuel) for q in queries]
    for q, want, got in zip(queries, wants, program.ask([q.text("d") for q in queries], every), strict=True):
        if got != want.line():
            fail(f"{q.text('d')}: the program prints {got}; expected {want.line()}")
    for q, want, got in zip(queries, olds, program.ask([q.text("l") for q in queries], every), strict=True):
        if got != f"{want.least} {want.most}":
            fail(f"{q.text('l')}: the program prints {got}; expected {want.least} {want.most}")
    if out := [q for q, w, o in zip(queries, wants, olds, strict=True) if not (o.least <= w.least <= earlier.final(q) <= w.most <= o.most and w.cut == o.cut)]:
        fail(f"an order is broken: {out[0].text('d')}")
    wrong = sum(int(n) != w.least for n, w in zip(program.ask([q.text("x") for q in single], every), wants[len(plans):], strict=True))
    if refused := [line for line in program.ask(["d", "d 0", "l 0 1 5 0", "q 0 0 0 0 0 0"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    stopped = [(w, o) for w, o in zip(wants, olds, strict=True) if w.cut]
    seen = {"stopped by fuel": len(stopped), "  one number by the store": sum(w.least == w.most for w, _ in stopped), "  one number by CA23F": sum(o.least == o.most for _, o in stopped),
            "  the store's interval is the narrower one": sum((w.least, w.most) != (o.least, o.most) for w, o in stopped)}
    if not (wrong and all(seen.values())):
        fail("the cases are too weak")
    return [f"compared: {len(queries)} requests, {len(single)} of them single blocks: both intervals, the status and the starts", *(f"  {what}: {n}" for what, n in seen.items()),
            f"noticed: one solution for a contradiction, wrong at {wrong} blocks", "refused: 4 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

def chain(width: int, closed: bool) -> tuple:
    """Each bit differs from the next one. Closed, an odd number of them contradicts itself."""
    return (*(Guard(True, k + 2, k + 3) for k in range(width - 1)), *([Guard(True, width + 1, 2)] if closed else []))


SHAPES: Final = ("no guard", "a chain", "an odd cycle")
LISTED: Final = (5, 9, 13)
DIRECT: Final = (5, 9, 13, 33, 65)


def request(shape: str, width: int, fuel: int):
    guards = {"no guard": (), "a chain": chain(width, False), "an odd cycle": chain(width, True)}[shape]
    return Query(fuel, tuple(range(width)), (), Block(tuple(range(width)), guards))


def winners(shape: str, width: int) -> int:
    return {"no guard": 2 ** width, "a chain": 2, "an odd cycle": 0}[shape]


def cases() -> Iterator[tuple[str, str, int, str, str]]:
    for shape in SHAPES:
        for width in DIRECT:
            n = winners(shape, width)
            yield shape, "d", width, request(shape, width, 0).text("d"), f"{n} {n} cut 1"
            if width in LISTED:
                yield shape, "l", width, request(shape, width, width).text("l"), f"{n} {n}"


COUNTED: Final = (("CA15A.Solve", "store"), ("CA19B.Told", "solved"), ("CA13H.Enumerate", "extend"), ("CA13H.Store", "meet"))


def counted(program) -> list[str]:
    lines = ["what one request enters, for one block: starts of the solver (CA15A.Solve.store), lists of solutions asked for (CA19B.Told.solved), rows built, whole or",
             "in part (CA13H.Enumerate.extend), and steps along the store (CA13H.Store.meet). d: from the store, nothing paid. l: CA23F with all draws paid",
             "guards, engine, keys | answer | starts | lists | rows | steps"]
    for shape, engine, width, text, want in cases():
        answer, counts = program.work(text)
        if answer != want:
            fail(f"{shape}, {engine} {width}: {answer}; expected {want}")
        numbers = [program.functions(counts, module)[name] for module, name in COUNTED]
        if engine == "d" and numbers[:3] != [1, 0, 0]:
            fail(f"{shape}, {width}: the store is started {numbers[0]} times, with {numbers[1]} lists and {numbers[2]} rows")
        lines.append(f"{shape}, {engine}, {width} | {answer} | " + " | ".join(map(str, numbers)))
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
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "guards, engine, keys | time | allocated | live"]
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
                csv.writer(file).writerows([("guards", "engine", "keys", "round", "milliseconds"), *raw])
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
