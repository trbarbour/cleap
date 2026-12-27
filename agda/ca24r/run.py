#!/usr/bin/env python3
"""Step CA24R: CA23F's bounds (one question per stopped block) and CA22I's (one per paid prefix), compiled side by side. Both are
compared with an account that tries every row and shares no code with the programs, and what each does is counted and timed
(doc/reports/REPORT-CA24R.md). Run by hand; the study's check covers agda/clients/CA24R and agda/test/refused/CA24R only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca24r/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24r/run.py record'    the same, but write agda/ca24r/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24r/run.py time'      write agda/ca24r/times.txt and raw.csv; needs an idle machine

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
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca24r"
ROUNDS: Final = 7
REPEATED: Final = 5

_spec = importlib.util.spec_from_file_location("ca23f_run", HERE / "ca23f" / "run.py")
assert _spec and _spec.loader
earlier = importlib.util.module_from_spec(_spec)
sys.modules["ca23f_run"] = earlier
_spec.loader.exec_module(earlier)
Block, Split, Query, Guard = earlier.Block, earlier.Split, earlier.Query, earlier.Guard


def fail(message: str) -> NoReturn:
    sys.exit(f"ca24r: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. It makes every assignment below each paid prefix, and tries it.

@dataclass(frozen=True)
class Told:
    least: int
    most: int
    starts: int
    rows: int

    def __add__(self, other: "Told") -> "Told":
        return Told(self.least + other.least, self.most + other.most, self.starts + other.starts, self.rows + other.rows)


def by_prefix(p, keys: tuple[int, ...], known: dict[int, int], fuel: int) -> Told:
    match p:
        case Split():
            if p.key in known:
                return by_prefix(p.right if known[p.key] else p.left, keys, known, fuel)
            if fuel == 0:
                return Told(0, sum(1 for _ in earlier.assignments(keys, known)), 0, 0)
            return by_prefix(p.left, keys, {**known, p.key: 0}, fuel - 1) + by_prefix(p.right, keys, {**known, p.key: 1}, fuel - 1)
        case _:
            unpaid = list(dict.fromkeys(k for k in p.keys if k not in known))
            if not unpaid:
                rows = list(earlier.assignments(keys, known))
                return Told(len(rows), len(rows), 0, 0) if earlier.wins(p, known) else Told(0, 0, 0, 0)
            if fuel == 0:
                rows = list(earlier.assignments(keys, known))
                return Told(0, len(rows), 1, 1) if any(earlier.wins(p, value) for value in rows) else Told(0, 0, 1, 0)
            return by_prefix(p, keys, {**known, unpaid[0]: 0}, fuel - 1) + by_prefix(p, keys, {**known, unpaid[0]: 1}, fuel - 1)


def by_block(q) -> Told:
    told = earlier.told(q.plan, q.keys, dict(q.given), q.fuel)
    return Told(told.least, told.most, told.questions, feasible_blocks(q.plan, q.keys, dict(q.given), q.fuel))


def feasible_blocks(p, keys: tuple[int, ...], known: dict[int, int], fuel: int) -> int:
    match p:
        case Split():
            if p.key in known:
                return feasible_blocks(p.right if known[p.key] else p.left, keys, known, fuel)
            return 0 if fuel == 0 else feasible_blocks(p.left, keys, {**known, p.key: 0}, fuel - 1) + feasible_blocks(p.right, keys, {**known, p.key: 1}, fuel - 1)
        case _:
            stopped = len({k for k in p.keys if k not in known}) > fuel
            return int(stopped and any(earlier.wins(p, value) for value in earlier.assignments(keys, known)))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca24r"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca24r", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca24r" / ".hpc")


def compared(program) -> list[str]:
    queries = list(earlier.small(random.Random(24)))
    every = program.path.parent / "all.tix"
    blocks = [by_block(q) for q in queries]
    prefixes = [by_prefix(q.plan, q.keys, dict(q.given), q.fuel) for q in queries]
    finals = [earlier.final(q) for q in queries]
    wanted = {"b": [f"{b.least} {b.most}" for b in blocks], "e": [f"{e.least} {e.most}" for e in prefixes],
              "t": [f"{b.least} {e.most}" for b, e in zip(blocks, prefixes, strict=True)],
              "w": [f"{b.starts} {b.rows} {e.starts} {e.rows}" for b, e in zip(blocks, prefixes, strict=True)]}
    for engine, wants in wanted.items():
        for q, want, got in zip(queries, wants, program.ask([q.text(engine) for q in queries], every), strict=True):
            if got != want:
                fail(f"{q.text(engine)}: the program prints {got}; expected {want}")
    seen = {"equal": 0, "CA23F's inside CA22I's": 0, "CA22I's inside CA23F's": 0, "neither": 0}
    for q, b, e, n in zip(queries, blocks, prefixes, finals, strict=True):
        if not (b.least <= n <= e.most and e.least <= b.least and e.most <= b.most and b.starts <= e.starts and b.rows <= e.rows):
            fail(f"an order is broken: {q.text('t')}")
        inside, outside = e.least <= b.least and b.most <= e.most, b.least <= e.least and e.most <= b.most
        seen["equal" if inside and outside else "CA23F's inside CA22I's" if inside else "CA22I's inside CA23F's" if outside else "neither"] += 1
    if seen["CA22I's inside CA23F's"] or not seen["neither"]:
        fail(f"unexpected: {seen}")
    if refused := [line for line in program.ask(["b", "b 0", "e 0 1 5 0", "q 0 0 0 0 0 0"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    return [f"compared: {len(queries)} requests, both intervals, the two better ends, and starts and rows by the account of Both",
            *(f"  {what}: {n}" for what, n in seen.items()), "refused: 4 malformed requests"]


WIDTH: Final = earlier.WIDTH

BLOCKS: Final = {
    **{name: block for name, (block, _) in earlier.BLOCKS.items()},
    "the first six are true": Block(tuple(range(WIDTH)), tuple(Guard(False, k + 2, 1) for k in range(6)))}
UNITS: Final = (0, 3, 6, 9, 11)


def query(block, fuel: int):
    return Query(fuel, tuple(range(WIDTH)), (), block)


def expected(engine: str, q) -> str:
    b, e = by_block(q), by_prefix(q.plan, q.keys, dict(q.given), q.fuel)
    return {"b": f"{b.least} {b.most}", "e": f"{e.least} {e.most}", "t": f"{b.least} {e.most}"}[engine]


def counted(program) -> list[str]:
    lines = [f"what one request enters, for a block of {WIDTH} keys: calls of the solver (CA19B.Told.solved), rows it builds, whole or in part",
             "(CA13H.Enumerate.extend), and draws of the runtime's search (CA20C.Ends.endsC)", "block, engine, fuel | answer | solver | rows | draws"]
    for name, block in BLOCKS.items():
        for fuel in UNITS:
            q = query(block, fuel)
            for engine in "bet":
                answer, text = program.work(q.text(engine))
                if answer != expected(engine, q):
                    fail(f"{name}, {engine} {fuel}: {answer}; expected {expected(engine, q)}")
                numbers = [program.functions(text, "CA19B.Told")["solved"], program.functions(text, "CA13H.Enumerate")["extend"], program.functions(text, "CA20C.Ends")["endsC"]]
                if engine != "t":
                    starts = (by_block(q) if engine == "b" else by_prefix(q.plan, q.keys, {}, fuel)).starts
                    if numbers[0] != starts:
                        fail(f"{name}, {engine} {fuel}: {numbers[0]} starts; the account says {starts}")
                lines.append(f"{name}, {engine}, {fuel} | {answer} | " + " | ".join(map(str, numbers)))
    return lines


def timed(program) -> tuple[str, list[tuple[str, str, int, int, float]]]:
    cases = [(name, engine, fuel, query(block, fuel).text(engine), expected(engine, query(block, fuel))) for name, block in BLOCKS.items() for fuel in UNITS for engine in "bet"]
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
        for name, engine, fuel, text, want in random.Random(number).sample(cases, len(cases)):
            taken = once(text, want)
            if number >= 0:
                raw.append((name, engine, fuel, number, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated", "block, engine, fuel | time | allocated"]
    for name, engine, fuel, text, _ in cases:
        times = [t for a, b, c, _, t in raw if (a, b, c) == (name, engine, fuel)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([text] * REPEATED), capture_output=True, text=True, check=True)
        numbers = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{name}, {engine}, {fuel} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {numbers['bytes allocated']}")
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
