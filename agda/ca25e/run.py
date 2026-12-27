#!/usr/bin/env python3
"""Step CA25E: the feasible paid prefixes of a stopped search as a lower number, compiled. What is printed is compared with an
account that tries every row and shares no code with the program, and what the program does is counted and timed
(doc/reports/REPORT-CA25E.md). Run by hand; the study's check covers agda/clients/CA25E and agda/test/refused/CA25E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca25e/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25e/run.py record'    the same, but write agda/ca25e/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25e/run.py time'      write agda/ca25e/times.txt and raw.csv; needs an idle machine

The requests, the plans and the reader of GHC's counts are those of agda/ca23f/run.py. Needs `agda` of the study's pin on the
PATH, and works on a copy.
"""
import csv
import dataclasses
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
STUDY: Final = HERE / "ca25e"
ROUNDS: Final = 7
REPEATED: Final = 5

_spec = importlib.util.spec_from_file_location("ca23f_run", HERE / "ca23f" / "run.py")
assert _spec and _spec.loader
earlier = importlib.util.module_from_spec(_spec)
sys.modules["ca23f_run"] = earlier
_spec.loader.exec_module(earlier)
Block, Split, Query, Guard = earlier.Block, earlier.Split, earlier.Query, earlier.Guard


def fail(message: str) -> NoReturn:
    sys.exit(f"ca25e: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. It makes every start of a block that the fuel pays for, and tries every way to go on.

@dataclass(frozen=True)
class Told:
    least: int
    most: int
    cut: bool
    prefixes: int
    paid: int  # CA22I's lower number

    def line(self) -> str:
        return f"{self.least} {self.most} {'cut' if self.cut else 'exhausted'} {self.prefixes}"


def told(p, keys: tuple[int, ...], known: dict[int, int], fuel: int) -> Told:
    match p:
        case Split():
            if p.key in known:
                return told(p.right if known[p.key] else p.left, keys, known, fuel)
            if fuel == 0:
                return Told(0, 2 ** len(set(keys) - set(known)), True, 0, 0)
            a, b = (told(side, keys, {**known, p.key: bit}, fuel - 1) for bit, side in enumerate((p.left, p.right)))
            return Told(a.least + b.least, a.most + b.most, a.cut or b.cut, a.prefixes + b.prefixes, a.paid + b.paid)
        case _:
            drawn = [k for k in dict.fromkeys(p.keys) if k not in known]
            start, rest = drawn[:fuel], drawn[fuel:]
            can = sum(any(earlier.wins(p, {**known, **dict(zip(drawn, (*bits, *more)))}) for more in itertools.product((0, 1), repeat=len(rest)))
                      for bits in itertools.product((0, 1), repeat=len(start)))
            weight = 2 ** len(set(keys) - set(known) - set(drawn))
            rows = 2 ** len(set(keys) - set(known) - set(start))
            return Told(can * weight, can * rows, bool(rest), can if rest else 0, 0 if rest else can * weight)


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
    for part in ("src", "clients", "ca25e"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca25e", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca25e" / ".hpc")


def compared(program) -> list[str]:
    rng = random.Random(26)
    plans, single = list(earlier.small(rng)), list(blocks(rng))
    queries = plans + single
    every = program.path.parent / "all.tix"
    wants = [told(q.plan, q.keys, dict(q.given), q.fuel) for q in queries]
    asks = [earlier.told(q.plan, q.keys, dict(q.given), q.fuel) for q in queries]
    for q, want, got in zip(queries, wants, program.ask([q.text("e") for q in queries], every), strict=True):
        if got != want.line():
            fail(f"{q.text('e')}: the program prints {got}; expected {want.line()}")
    for q, want, got in zip(queries, wants, program.ask([q.text("o") for q in queries], every), strict=True):
        if got != f"{want.paid} {want.most}":
            fail(f"{q.text('o')}: the program prints {got}; expected {want.paid} {want.most}")
    if out := [q for q, w, a in zip(queries, wants, asks, strict=True) if not (max(a.least, w.paid) <= w.least <= earlier.final(q) <= w.most <= a.most and w.cut == a.cut)]:
        fail(f"an order is broken: {out[0].text('e')}")
    more = [dataclasses.replace(q, fuel=q.fuel + 1) for q in queries]
    later = [told(q.plan, q.keys, dict(q.given), q.fuel) for q in more]
    if out := [q for q, w, l in zip(queries, wants, later, strict=True) if not (w.least <= l.least and l.most <= w.most)]:
        fail(f"one unit more gives a wider interval: {out[0].text('e')}")
    wrong = sum(int(n) > earlier.final(q) for q, n in zip(queries, program.ask([q.text("x") for q in queries], every), strict=True))
    if refused := [line for line in program.ask(["e", "e 0", "o 0 1 5 0", "q 0 0 0 0 0 0"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    stopped = [(w, a) for w, a in zip(wants, asks, strict=True) if w.cut]
    seen = {"stopped by fuel": len(stopped), "  lower number above CA22I's": sum(w.least > w.paid for w, _ in stopped), "  lower number above CA23F's": sum(w.least > a.least for w, a in stopped),
            "  upper number below CA23F's": sum(w.most < a.most for w, a in stopped), "  one number already": sum(w.least == w.most for w, _ in stopped)}
    if not (wrong and all(seen.values())):
        fail("the cases are too weak")
    return [f"compared: {len(queries)} requests, {len(single)} of them single blocks: the interval, the status, the prefixes and CA22I's interval; with one unit more, never wider",
            *(f"  {what}: {n}" for what, n in seen.items()), f"noticed: every stopped prefix counted, above the final number at {wrong} requests", "refused: 4 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

SHAPES: Final = ("no guard", "all equal", "first ones true")
WIDTH: Final = 12
FUELS: Final = (0, 4, 8, 11, 12)


def request(shape: str, fuel: int):
    guards = {"no guard": (), "all equal": tuple(Guard(False, k + 2, k + 3) for k in range(WIDTH - 1)), "first ones true": tuple(Guard(False, k + 2, 1) for k in range(4))}[shape]
    return Query(fuel, tuple(range(WIDTH)), (), Block(tuple(range(WIDTH)), guards))


def cases() -> Iterator[tuple[str, str, int, str, str]]:
    for shape in SHAPES:
        for fuel in FUELS:
            q = request(shape, fuel)
            want = told(q.plan, q.keys, {}, fuel)
            yield shape, "e", fuel, q.text("e"), want.line()
            yield shape, "o", fuel, q.text("o"), f"{want.paid} {want.most}"


COUNTED: Final = (("CA15A.Solve", "store"), ("CA19B.Told", "solved"), ("CA13H.Enumerate", "extend"), ("CA13H.Store", "meet"))


def counted(program) -> list[str]:
    lines = [f"what one request enters, for one block of {WIDTH} keys: starts of the solver (CA15A.Solve.store), questions to it (CA19B.Told.solved), rows built, whole or in part",
             "(CA13H.Enumerate.extend), and steps along the store (CA13H.Store.meet). e: both numbers and the prefixes. o: CA22I's two numbers",
             "guards, engine, fuel | answer | starts | questions | rows | steps"]
    last: list[int] = []
    for shape, engine, fuel, text, want in cases():
        answer, counts = program.work(text)
        if answer != want:
            fail(f"{shape}, {engine} {fuel}: {answer}; expected {want}")
        numbers = [program.functions(counts, module)[name] for module, name in COUNTED]
        if engine == "o" and numbers != last:
            fail(f"{shape}, {fuel}: the solver works {numbers} for CA22I and {last} here")
        last = numbers
        lines.append(f"{shape}, {engine}, {fuel} | {answer} | " + " | ".join(map(str, numbers)))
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
        for shape, engine, fuel, text, want in random.Random(number).sample(every, len(every)):
            taken = once(text, want)
            if number >= 0:
                raw.append((shape, engine, fuel, number, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "guards, engine, fuel | time | allocated | live"]
    for shape, engine, fuel, text, _ in every:
        times = [t for a, b, c, _, t in raw if (a, b, c) == (shape, engine, fuel)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([text] * REPEATED), capture_output=True, text=True, check=True)
        numbers = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{shape}, {engine}, {fuel} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {numbers['bytes allocated']} | {numbers['max_bytes_used']}")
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
                csv.writer(file).writerows([("guards", "engine", "fuel", "round", "milliseconds"), *raw])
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
