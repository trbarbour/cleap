#!/usr/bin/env python3
"""Step CA27E: a tuple of selected bits extended to full rows, compiled. What is printed is compared with an account that
goes through every row and knows no store, and what the program does is counted and timed (doc/reports/REPORT-CA27E.md). Run by hand; the study's check covers agda/clients/CA27E and agda/test/refused/CA27E only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27e/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27e/run.py record'    the same, but write agda/ca27e/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27e/run.py time'      write agda/ca27e/times.txt and raw.csv; needs an idle machine

The reader of GHC's counts is that of agda/ca23f/run.py. Needs `agda` of the study's pin on the PATH, and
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
STUDY: Final = HERE / "ca27e"
ROUNDS: Final = 7
REPEATED: Final = 5

_spec = importlib.util.spec_from_file_location("ca23f_run", HERE / "ca23f" / "run.py")
assert _spec and _spec.loader
earlier = importlib.util.module_from_spec(_spec)
sys.modules["ca23f_run"] = earlier
_spec.loader.exec_module(earlier)


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27e: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. Names are numbered from the newest, which is 0. It goes through every row, and finds the names that hang
# together by looking for conditions between them. It knows no store and no form.

@dataclass(frozen=True)
class Query:
    names: int
    holds: tuple[tuple[int, int, int], ...]          # (0, name, bit), (1, name, name) equal, (2, name, name) different
    shows: tuple[tuple[int, int], ...]               # name and the tuple's bit

    def text(self, engine: str) -> str:
        return " ".join(map(str, [engine, self.names, len(self.holds), *(n for c in self.holds for n in c), len(self.shows), *(n for s in self.shows for n in s)]))

    def rows(self) -> list[tuple[int, ...]]:
        """From the oldest name to the newest, so that the newest changes first. row[-1 - x] is the bit of the name x."""
        good = lambda row: all(row[-1 - x] == (y if kind == 0 else row[-1 - y] ^ (kind - 1)) for kind, x, y in self.holds)
        return [row for row in itertools.product((0, 1), repeat=self.names) if good(row)]

    def groups(self) -> list[set[int]]:
        """Names that conditions bind to each other"""
        found: list[set[int]] = []
        for x in range(self.names):
            linked = [g for g in found if any(kind and {a, b} & g and x in (a, b) for kind, a, b in self.holds)]
            found = [g for g in found if g not in linked] + [{x}.union(*linked)]
        return found

    def preset(self, group: set[int]) -> bool:
        return any(kind == 0 and x in group for kind, x, _ in self.holds)


def shown(rows: list[tuple[int, ...]]) -> str:
    return "".join("".join(map(str, reversed(row))) + " " for row in rows)


@dataclass(frozen=True)
class Answers:
    exponents: str
    extensions: str
    yes: str
    matching: str
    trips: str


def answers(q: Query) -> Answers:
    rows = q.rows()
    if not rows:
        return Answers("none none", "no row", "no row", "no row", "no row")
    selected = {x for x, _ in q.shows}
    free = [g for g in q.groups() if not q.preset(g)]
    seen = [g for g in free if g & selected]
    has = lambda row, shows: all(row[-1 - x] == b for x, b in shows)
    # If no row shows the tuple, the extension takes the bit of the last coordinate in each group.
    last = [next((x, b) for x, b in reversed(q.shows) if x in g) for g in seen]
    exact = [row for row in rows if has(row, q.shows)]
    taken = [row for row in rows if has(row, last)]
    if len({tuple(row[-1 - x] for x, _ in q.shows) for row in rows}) != 2 ** len(seen) or exact and exact != taken:
        fail(f"the account contradicts itself: {q}")
    return Answers(f"{len(seen)} {len(free) - len(seen)}", shown(taken), "yes" if exact else "no", str(len(exact)), f"{len(rows)} 0")


def small(rng: random.Random) -> Iterator[Query]:
    """Up to seven names, up to five conditions, up to four coordinates. Half of the tuples are those of a row."""
    for _ in range(5000):
        w = rng.randrange(8)
        kinds = lambda: (0, rng.randrange(w), rng.randrange(2)) if rng.random() < .25 else (rng.randrange(1, 3), rng.randrange(w), rng.randrange(w))
        q = Query(w, tuple(kinds() for _ in range(rng.randrange(6) if w else 0)), tuple((rng.randrange(w), rng.randrange(2)) for _ in range(rng.randrange(5) if w else 0)))
        if rng.random() < .5 and (rows := q.rows()):
            row = rng.choice(rows)
            q = Query(w, q.holds, tuple((x, row[-1 - x]) for x, _ in q.shows))
        yield q


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca27e"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca27e", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca27e" / ".hpc")


def compared(program) -> list[str]:
    queries = list(small(random.Random(27)))
    every = program.path.parent / "all.tix"
    want = [answers(q) for q in queries]
    for engine, expected in {"n": [w.exponents for w in want], "l": [w.extensions for w in want], "t": [w.yes for w in want], "b": [w.matching for w in want], "i": [w.trips for w in want],
                             "k": ["no row" if w.yes == "no row" else str(len(w.extensions.split())) if q.names else "1" for q, w in zip(queries, want)]}.items():
        for q, w, got in zip(queries, expected, program.ask([q.text(engine) for q in queries], every), strict=True):
            if got != w:
                fail(f"{q.text(engine)}: the program prints {got!r}; expected {w!r}")
    # The rows of the tuple are its extensions, as many as the second exponent says, or none.
    for q, w in zip(queries, want):
        if w.yes != "no row" and int(w.matching) != (2 ** int(w.exponents.split()[1]) if w.yes == "yes" else 0):
            fail(f"the number of rows is wrong: {q.text('l')}")
    if refused := [line for line in program.ask(["l", "l 1", "l 1 0 1 1 0", "l 1 1 3 0 0 0", "q 0 0 0"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    wrong = sum(got != w.extensions for w, got in zip(want, program.ask([q.text("x") for q in queries], every)))
    repeated = lambda q: len({x for x, _ in q.shows}) < len(q.shows)
    seen = {"the conditions contradict each other": sum(w.yes == "no row" for w in want), "a row shows the tuple": sum(w.yes == "yes" for w in want), "none does": sum(w.yes == "no" for w in want),
            "a name selected twice": sum(map(repeated, queries)), "nothing selected": sum(not q.shows for q in queries), "with a condition that two names differ": sum(any(k == 2 for k, _, _ in q.holds) for q in queries),
            "hidden names, and a row shows the tuple": sum(w.yes == "yes" and w.exponents.split()[1] != "0" for w in want)}
    if not (wrong and all(seen.values())):
        fail("the cases are too weak")
    return [f"compared: {len(queries)} requests: both exponents, the extensions of the tuple in their order, whether a row shows it, how many do, and that every satisfying row comes back",
            *(f"  {what}: {n}" for what, n in seen.items()), f"noticed: signs forgotten, other extensions at {wrong} requests", "refused: 5 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

def free(names: int, selected: int) -> Query:
    """No condition. The selected names are spread evenly."""
    return Query(names, (), tuple((names * x // selected, x % 2) for x in range(selected)))


CASES: Final[dict[str, tuple[Query, str]]] = {
    "16 free names, 8 selected": (free(16, 8), "kb"), "16 free names, all selected": (free(16, 16), "kb"), "16 free names, none selected": (free(16, 0), "kb"),
    "16 names, opposite in pairs, 4 selected": (Query(16, tuple((2, 2 * x, 2 * x + 1) for x in range(8)), tuple((4 * x, x % 2) for x in range(4))), "kb"),
    "64 free names, 32 selected": (free(64, 32), "ne"), "128 free names, 64 selected": (free(128, 64), "ne"), "256 free names, 128 selected": (free(256, 128), "ne")}


def cases() -> Iterator[tuple[str, str, str, str]]:
    for name, (q, engines) in CASES.items():
        loose = [g for g in q.groups() if not q.preset(g)]
        hidden = [min(g) for g in loose if not any(x in g for x, _ in q.shows)]
        for engine in engines:
            match engine:
                case "k" | "b":
                    want = str(2 ** len(hidden))
                case "n":
                    want = f"{len(loose) - len(hidden)} {len(hidden)}"
                case _:
                    bits = dict(q.shows) | {x: n % 2 for n, x in enumerate(sorted(hidden))}
                    want = "".join(str(bits[x]) for x in range(q.names))
            yield name, engine, q.text(engine), want


COUNTED: Final = (("CA27E.Extend", "extension"), ("CA24K.Classes", "older"), ("CA24K.Classes", "mentions"), ("CA24K.Image", "turned"), ("CA13H.Enumerate", "extend"), ("CA21J.Tuples", "picked"))


def counted(program) -> list[str]:
    lines = ["what one request enters: names of an extension (CA27E.Extend.extension), coordinates rewritten (CA24K.Classes.older), asked about the newest name (its mentions) and turned",
             "(CA24K.Image.turned); rows of a part of the names made from the store (CA13H.Enumerate.extend), and coordinates of rows read (CA21J.Tuples.picked).",
             "k: all extensions of the tuple. b: all rows of the store, compared with the tuple. n: the two exponents. e: one extension", "names, engine | extension | older | mentions | turned | extend | picked"]
    for name, engine, text, want in cases():
        answer, counts = program.work(text)
        if answer.strip() != want:
            fail(f"{name}, {engine}: {answer}; expected {want}")
        lines.append(f"{name}, {engine} | " + " | ".join(str(program.functions(counts, module)[f]) for module, f in COUNTED))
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
