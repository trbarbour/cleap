#!/usr/bin/env python3
"""Step CA29F: the weight of a tuple of selected bits as one product, compiled. What is printed is compared with an account
that adds up the weights of the rows and knows no store, and what the program does is counted and timed (doc/reports/REPORT-CA29F.md). Run by hand; the study's check covers agda/clients/CA29F and agda/test/refused/CA29F only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29f/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29f/run.py record'    the same, but write agda/ca29f/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29f/run.py time'      write agda/ca29f/times.txt and raw.csv; needs an idle machine

The conditions, the rows and the groups of names are those of agda/ca27e/run.py, and the reader of GHC's counts is that of
agda/ca23f/run.py. Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import math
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
STUDY: Final = HERE / "ca29f"
ROUNDS: Final = 7
REPEATED: Final = 5

_spec = importlib.util.spec_from_file_location("ca27e_run", HERE / "ca27e" / "run.py")
assert _spec and _spec.loader
rows_of = importlib.util.module_from_spec(_spec)
sys.modules["ca27e_run"] = rows_of
_spec.loader.exec_module(rows_of)
earlier = rows_of.earlier


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29f: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. Names are numbered from the newest, which is 0. Names that conditions bind to each other form a group. A group
# with no preset name has the two weights of its oldest name, by that name's bit. The account adds up the rows, one by one.

@dataclass(frozen=True)
class Weighted:
    query: rows_of.Query
    table: tuple[tuple[int, int], ...]               # for each name: its weight for false, and for true

    def __post_init__(self) -> None:
        assert len(self.table) == self.query.names

    def text(self, engine: str) -> str:
        return " ".join(map(str, [engine, self.query.names, *(n for pair in self.table for n in pair)])) + self.query.text("")

    def free(self) -> list[set[int]]:
        return [g for g in self.query.groups() if not self.query.preset(g)]


@dataclass(frozen=True)
class Answers:
    weight: str
    parts: str
    shown: str
    everything: str


NONE: Final = Answers("no row", "no row", "no row", "no row")


def answers(q: Weighted) -> Answers:
    rows = q.query.rows()
    if not rows:
        return NONE
    free = q.free()
    weight = lambda row: math.prod(q.table[max(g)][row[-1 - max(g)]] for g in free)
    has = lambda row, shows: all(row[-1 - x] == b for x, b in shows)
    selected = {x for x, _ in q.query.shows}
    # If no row shows the tuple, the program takes the bit of the last coordinate in each group.
    last = [next((x, b) for x, b in reversed(q.query.shows) if x in g) for g in free if g & selected]
    taken = [row for row in rows if has(row, last)]
    # The factors: the seen groups are the same in all these rows.
    seen = math.prod(q.table[max(g)][taken[0][-1 - max(g)]] for g in free if g & selected)
    hidden = math.prod(sum(q.table[max(g)]) for g in free if not g & selected)
    if sum(map(weight, taken)) != seen * hidden:
        fail(f"the account contradicts itself: {q}")
    return Answers(str(sum(map(weight, taken))), f"{seen} {hidden}", str(sum(weight(row) for row in rows if has(row, q.query.shows))), str(sum(map(weight, rows))))


def small(rng: random.Random) -> Iterator[Weighted]:
    """CA27E's requests, up to seven names, and weights up to 9. One weight in six is zero."""
    for query in rows_of.small(rng):
        yield Weighted(query, tuple((rng.choice((0, 1, 2, 3, 5, 9)), rng.choice((0, 1, 2, 3, 5, 9))) for _ in range(query.names)))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca29f"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca29f", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca29f" / ".hpc")


def compared(program) -> list[str]:
    queries = list(small(random.Random(29)))
    every = program.path.parent / "all.tix"
    want = [answers(q) for q in queries]
    for engine, expected in {"w": [w.weight for w in want], "l": [w.weight for w in want], "s": [w.parts for w in want], "b": [w.shown for w in want], "a": [w.everything for w in want]}.items():
        for q, w, got in zip(queries, expected, program.ask([q.text(engine) for q in queries], every), strict=True):
            if got != w:
                fail(f"{q.text(engine)}: the program prints {got!r}; expected {w!r}")
    good = "1 3 4 1 0 1 0 1"
    if program.ask([f"w {good}"], every) != ["4"]:
        fail("the well-formed neighbour of the malformed requests is refused")
    if refused := [line for line in program.ask(["w", "w 1 3", "w 1 3 4 2 0 0", "w 2 3 4 3 4 1 0 0", f"w {good} 1", f"q {good}"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    wrong = sum(got != w.weight for w, got in zip(want, program.ask([q.text("x") for q in queries], every)))
    there = [any(all(row[-1 - x] == b for x, b in q.query.shows) for row in q.query.rows()) for q in queries]
    selected = lambda q: {x for x, _ in q.query.shows}
    seen = {"the conditions contradict each other": want.count(NONE), "a row shows the tuple": sum(there), "none does": len(want) - want.count(NONE) - sum(there),
            "a row shows the tuple, and the tuple weighs 0": sum(t and w.weight == "0" for t, w in zip(there, want)),
            "a row shows the tuple, a class is hidden, and the tuple weighs more than 0": sum(t and w.weight != "0" and any(not g & selected(q) for g in q.free()) for t, w, q in zip(there, want, queries)),
            "a name selected twice": sum(len(selected(q)) < len(q.query.shows) for q in queries), "with a condition that two names differ": sum(any(k == 2 for k, _, _ in q.query.holds) for q in queries)}
    if not (wrong and all(seen.values())):
        fail("the cases are too weak")
    return [f"compared: {len(queries)} requests: the weight of the tuple by the product and by its extensions, the two factors, the sum over the rows that show it, and the weight of all rows",
            *(f"  {what}: {n}" for what, n in seen.items()), f"noticed: signs forgotten, another weight at {wrong} requests", "refused: 6 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

def weighted(query) -> Weighted:
    return Weighted(query, tuple((1 + x % 3, 2 + x % 5) for x in range(query.names)))


CASES: Final[dict[str, tuple[Weighted, str]]] = {
    "16 free names, 8 selected": (weighted(rows_of.free(16, 8)), "wlb"), "16 free names, all selected": (weighted(rows_of.free(16, 16)), "wlb"), "16 free names, none selected": (weighted(rows_of.free(16, 0)), "wlb"),
    "16 names, opposite in pairs, 4 selected": (weighted(rows_of.CASES["16 names, opposite in pairs, 4 selected"][0]), "wlb"),
    "64 free names, 32 selected": (weighted(rows_of.free(64, 32)), "w"), "128 free names, 64 selected": (weighted(rows_of.free(128, 64)), "w"), "256 free names, 128 selected": (weighted(rows_of.free(256, 128)), "w")}


def expected(q: Weighted) -> str:
    """By groups, because the large cases have too many rows. No tuple here gives a group two bits."""
    bits = dict(q.query.shows)
    differ = lambda x, g: any(kind == 2 and {a, b} == {x, max(g)} for kind, a, b in q.query.holds)
    weight = lambda g, x: q.table[max(g)][bits[x] ^ differ(x, g)]
    return str(math.prod(weight(g, next(x for x in g if x in bits)) if g & bits.keys() else sum(q.table[max(g)]) for g in q.free()))


def cases() -> Iterator[tuple[str, str, str, str]]:
    for name, (q, engines) in CASES.items():
        for engine in engines:
            yield name, engine, q.text(engine), expected(q)


COUNTED: Final = (("CA29F.Weights", "fibre"), ("CA29F.Weights", "row'45'weight"), ("CA27E.Extend", "extension"), ("CA24K.Classes", "older"), ("CA24K.Classes", "mentions"), ("CA13H.Enumerate", "extend"), ("CA21J.Tuples", "picked"))


def counted(program) -> list[str]:
    lines = ["what one request enters: names of the product (CA29F.Weights.fibre), names of a row weighed (its row-weight), names of an extension (CA27E.Extend.extension), coordinates rewritten",
             "(CA24K.Classes.older) and asked about the newest name (its mentions), rows of a part of the names made from the store (CA13H.Enumerate.extend), and coordinates of rows read (CA21J.Tuples.picked).",
             "w: the product. l: the sum over the tuple's extensions. b: the sum over all rows of the store, compared with the tuple", "names, engine | fibre | row-weight | extension | older | mentions | extend | picked"]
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
        if done.stdout.split("\n")[:-1] != ([want] * REPEATED if text else []):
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
