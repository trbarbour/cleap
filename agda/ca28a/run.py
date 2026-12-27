#!/usr/bin/env python3
"""Step CA28A: CA19A's conditions for keys behind CA19B, compiled, for the ordered reader of a plan. The program is built
twice: as it is, and on a copy where the reader has the conditions that CA19B had before. Both are compared with an account
that goes through every row and knows no store, and are counted and timed side by side (doc/reports/REPORT-CA28A.md).
Run by hand; the study's check covers agda/clients/CA28A and agda/test/refused/CA28A only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28a/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28a/run.py record'    the same, but write agda/ca28a/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28a/run.py time'      write agda/ca28a/times.txt and raw.csv; needs an idle machine

The plans and the reader of GHC's counts are those of agda/ca23f/run.py. Needs `agda` of the study's pin on the PATH, and
works on copies.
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
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca28a"
ROUNDS: Final = 7
REPEATED: Final = 20

_spec = importlib.util.spec_from_file_location("ca23f_run", HERE / "ca23f" / "run.py")
assert _spec and _spec.loader
earlier = importlib.util.module_from_spec(_spec)
sys.modules["ca23f_run"] = earlier
_spec.loader.exec_module(earlier)
Guard, Block, Split = earlier.Guard, earlier.Block, earlier.Split


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28a: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. A block is reached by the bits of its route. It is paid if the fuel covers the open keys of route and block.

@dataclass(frozen=True)
class Query:
    most: int
    fuel: int
    given: tuple[tuple[int, int], ...]
    plan: "earlier.Plan"

    def text(self, engine: str) -> str:
        return " ".join(map(str, [engine, self.most, self.fuel, len(self.given), *(n for pair in self.given for n in pair), *earlier.written(self.plan)]))


@dataclass(frozen=True)
class Reached:
    route: str
    known: dict[int, int] | None                     # None: the route is against an earlier decision
    paid: int                                        # open keys on the route
    block: "earlier.Block"

    def price(self) -> int:
        return self.paid + len(set(self.block.keys) - self.known.keys())

    def rows(self) -> Iterator[str]:
        for row in itertools.product((0, 1), repeat=len(self.block.keys)):
            bits = {**dict(zip(self.block.keys, row)), **self.known}
            if all(bits[k] == b for k, b in zip(self.block.keys, row)) and all(g.holds(row) for g in self.block.guards):
                yield f"{self.route}:{''.join(map(str, row))}"


def reached(plan, route: str, known: dict[int, int] | None, paid: int) -> Iterator[Reached]:
    if isinstance(plan, Block):
        yield Reached(route, known, paid, plan)
        return
    for bit, side in enumerate((plan.left, plan.right)):
        if known is None or plan.key in known:
            yield from reached(side, route + str(bit), known if known is not None and known[plan.key] == bit else None, paid)
        else:
            yield from reached(side, route + str(bit), {**known, plan.key: bit}, paid + 1)


@dataclass(frozen=True)
class Answers:
    rows: str
    status: str
    prices: str
    before: str
    now: str


def answers(q: Query) -> Answers:
    every = list(reached(q.plan, "", dict(reversed(q.given)), 0))
    found = [row for r in every if r.known is not None and r.price() <= q.fuel for row in r.rows()]

    def conditions(r: Reached) -> tuple[str, str]:
        if r.known is None:
            return "-", "-"
        places = [r.block.keys.count(k) for k in set(r.block.keys)]
        return str(sum(k in r.known for k in r.block.keys) + sum(p * (p - 1) // 2 for p in places)), str(len(r.block.keys) - len(set(r.block.keys) - r.known.keys()))
    numbers = [conditions(r) for r in every]
    return Answers(" ".join(found[:q.most]), "cut" if any(r.known is not None and r.price() > q.fuel for r in every) else "exhausted",
                   " ".join("-" if r.known is None else str(r.price()) for r in every), " ".join(b for b, _ in numbers), " ".join(n for _, n in numbers))


def small(rng: random.Random) -> Iterator[Query]:
    """Plans with up to three splits on a path, over four keys, and blocks of up to five positions"""
    def block() -> "earlier.Block":
        keys = tuple(rng.randrange(4) for _ in range(rng.randrange(6)))
        term = lambda: rng.randrange(2 + len(keys)) if rng.random() < .15 or not keys else 2 + rng.randrange(len(keys))
        return Block(keys, tuple(Guard(rng.random() < .4, term(), term()) for _ in range(rng.choice((0, 0, 1, 1, 2)))))

    def plan(depth: int):
        return block() if depth == 0 or rng.random() < .3 else Split(rng.randrange(4), plan(depth - 1), plan(depth - 1))

    for n in range(3000):
        yield Query(rng.choice((1, 2, 5, 1000)), rng.randrange(6), tuple((rng.randrange(4), rng.randrange(2)) for _ in range(rng.choice((0, 0, 1, 2)))), plan(n % 4))


# ---------------------------------------------------------------------------------------------------------------------

LINE: Final = "open import CA19B.Told using (told)"
BEFORE: Final = "open import CA26E.Pairs using (told)"


def build(root: Path, counting: bool, before: bool):
    """`before`: the reader and the counts of conditions, with the conditions that CA19B had before"""
    for part in ("src", "clients", "ca28a"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    for name in ("CA23G/Reader", "CA28A/Program") if before else ():
        path = root / "clients" / f"{name}.agda"
        if (text := path.read_text()).count(LINE) != 1:
            fail(f"{name} doesn't import the conditions as expected")
        path.write_text(text.replace(LINE, BEFORE))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca28a", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca28a" / ".hpc")


def compared(programs) -> list[str]:
    queries = list(small(random.Random(28)))
    want = [answers(q) for q in queries]
    for name, program in programs.items():
        every = program.path.parent / "all.tix"
        for engine, expected in {"r": [w.rows for w in want], "e": [w.status for w in want], "p": [w.prices for w in want], "n": [getattr(w, name) for w in want]}.items():
            for q, w, got in zip(queries, expected, program.ask([q.text(engine) for q in queries], every), strict=True):
                if got.strip() != w:
                    fail(f"{name}, {q.text(engine)}: the program prints {got!r}; expected {w!r}")
        if refused := [line for line in program.ask(["r", "r 1", "r 1 1 0", "r 1 1 0 0 0 0 0", "z 1 1 0 0 0 0"], every) if line != "not a request"]:
            fail(f"a malformed request is answered: {refused}")
    blocks = [(w.before.split(), w.now.split()) for w in want]
    seen = {"with an earlier decision": sum(bool(q.given) for q in queries), "with a block that no longer can be reached": sum("-" in w.prices for w in want), "with a split": sum(isinstance(q.plan, Split) for q in queries),
            "cut": sum(w.status == "cut" for w in want), "answers and cut": sum(w.status == "cut" and w.rows != "" for w in want), "no answer": sum(w.rows == "" for w in want),
            "fewer conditions in some block": sum(any(b != n for b, n in zip(*pair)) for pair in blocks)}
    if not all(seen.values()) or any(b != "-" and int(b) < int(n) for pair in blocks for b, n in zip(*pair)):
        fail("the cases are too weak, or there are more conditions than before")
    return [f"compared: {len(queries)} requests, now and with the conditions before: the first answers with route and row, the status, the price of each block and its conditions",
            *(f"  {what}: {n}" for what, n in seen.items()), "refused: 5 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

WIDTH: Final = 48
ONE, ALL_DIFFERENT, TURNS = (0,) * WIDTH, tuple(range(WIDTH)), tuple(x % 8 for x in range(WIDTH))
ENDS_DIFFER: Final = (Guard(True, 2, 1 + WIDTH),)
ZEROS: Final = "0" * WIDTH
# With each case: the request, the answers and the status by hand
CASES: Final[dict[str, tuple[Query, str, str]]] = {
    "one key": (Query(2, WIDTH, (), Block(ONE, ())), f":{ZEROS} :{'1' * WIDTH}", "exhausted"),
    "one key, decided before": (Query(2, WIDTH, ((0, 1),), Block(ONE, ())), ":" + "1" * WIDTH, "exhausted"),
    "one key, first and last place differ": (Query(2, WIDTH, (), Block(ONE, ENDS_DIFFER)), "", "exhausted"),
    "8 keys in turns": (Query(2, WIDTH, (), Block(TURNS, ())), f":{ZEROS} :{'00000001' * 6}", "exhausted"),
    "all keys different": (Query(2, WIDTH, (), Block(ALL_DIFFERENT, ())), f":{ZEROS} :{ZEROS[1:]}1", "exhausted"),
    "one key too expensive, then one key": (Query(2, 1, (), Split(0, Block(ALL_DIFFERENT, ()), Block(ONE, ()))), "1:" + "1" * WIDTH, "cut")}


def cases() -> Iterator[tuple[str, str, str, str]]:
    for name, (q, rows, status) in CASES.items():
        yield from ((name, "r", q.text("r"), rows), (name, "e", q.text("e"), status))


COUNTED: Final = (("CA15A.Solve", "store"), ("CA13H.Store", "tell"), ("CA13H.Store", "meet"), ("CA14C.Program", "map"), ("Kics.Runtime", "sameID"))


def counted(programs) -> list[str]:
    lines = ["what one request enters: the solver (CA15A.Solve.store), conditions told to the store (CA13H.Store.tell), steps along it (its meet), renaming (CA14C.Program.map) and comparing names",
             "(Kics.Runtime.sameID). r: at most two answers. e: the status", "keys, request, conditions | store | tell | meet | map | sameID"]
    for name, engine, text, want in cases():
        for when, program in programs.items():
            answer, found = program.work(text)
            if answer.strip() != want:
                fail(f"{name}, {engine}, {when}: {answer}; expected {want}")
            lines.append(f"{name}, {engine}, {when} | " + " | ".join(str(program.functions(found, module)[f]) for module, f in COUNTED))
    return lines


def timed(programs) -> tuple[str, list[tuple[str, str, int, float]]]:
    every = [(name, f"{engine}, {when}", text, want, program) for name, engine, text, want in [*cases(), ("nothing", "-", "", "")] for when, program in programs.items()]
    raw: list[tuple[str, str, int, float]] = []

    def once(text: str, want: str, program) -> float:
        requests = "\n".join([text] * REPEATED) if text else ""
        begin = time.perf_counter()
        done = subprocess.run([str(program.path)], input=requests, capture_output=True, text=True, check=True, timeout=600)
        taken = time.perf_counter() - begin
        if {line.strip() for line in done.stdout.split("\n")[:-1]} != ({want} if text else set()):
            fail(f"{text}: {done.stdout}")
        return 1000 * taken

    for number in range(-1, ROUNDS):
        for name, engine, text, want, program in random.Random(number).sample(every, len(every)):
            taken = once(text, want, program)
            if number >= 0:
                raw.append((name, engine, number, taken))
    lines = [f"milliseconds for {REPEATED} equal requests in one new process, starting and stopping included: median (least to most) of {ROUNDS} rounds after a warm-up,",
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "keys, request, conditions | time | allocated | live"]
    for name, engine, text, _, program in every:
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
        with ThreadPoolExecutor(2) as pool:
            built = {when: pool.submit(build, Path(name) / when, command != "time", when == "before") for when in ("before", "now")}
        programs = {when: job.result() for when, job in built.items()}
        if command == "time":
            load = os.getloadavg()[0]
            text, raw = timed(programs)
            text = f"processors {os.cpu_count()}, load before {load:.2f}\n{text}"
            (STUDY / "times.txt").write_text(text)
            with (STUDY / "raw.csv").open("w", newline="") as file:
                csv.writer(file).writerows([("keys", "request, conditions", "round", "milliseconds"), *raw])
            print(text, end="")
            return
        report = "\n".join([*compared(programs), *counted(programs)]) + "\n"
    print(report, end="")
    recorded = STUDY / "recorded.txt"
    if command == "record":
        recorded.write_text(report)
    elif report != recorded.read_text():
        fail(f"this isn't what {recorded.name} says")


if __name__ == "__main__":
    main()
