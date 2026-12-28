#!/usr/bin/env python3
"""Step CA30G: the weight of a tuple by any signed names of its classes, compiled. What is printed is compared with an account
that adds up the weights of the rows and knows no store, and what the program does is counted and timed (doc/reports/REPORT-CA30G.md).
Run by hand; the study's check covers agda/clients/CA30G and agda/test/refused/CA30G only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca30g/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30g/run.py record'    the same, but write agda/ca30g/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca30g/run.py time'      write agda/ca30g/times.txt and raw.csv; needs an idle machine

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
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
STUDY: Final = HERE / "ca30g"
ROUNDS: Final = 7
REPEATED: Final = 5

_spec = importlib.util.spec_from_file_location("ca27e_run", HERE / "ca27e" / "run.py")
assert _spec and _spec.loader
rows_of = importlib.util.module_from_spec(_spec)
sys.modules["ca27e_run"] = rows_of
_spec.loader.exec_module(rows_of)
earlier = rows_of.earlier


def fail(message: str) -> NoReturn:
    sys.exit(f"ca30g: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. Names are numbered from the newest, which is 0. Names that conditions bind to each other form a group. For each
# group without a preset name the request has one of its names, perhaps negated, and the weights of that signed name's bit.

Signed = tuple[int, int]                             # 1 for negated, and the name
Pair = tuple[int, int]                               # the weight for false, and for true


def value(row: tuple[int, ...], signed: Signed) -> int:
    return row[-1 - signed[1]] ^ signed[0]


@dataclass(frozen=True)
class Weighted:
    query: rows_of.Query
    names: tuple[Signed, ...]                        # one for each free group, the group with the newest oldest name first
    pairs: tuple[Pair, ...]
    others: tuple[Signed, ...]                       # a second choice

    def __post_init__(self) -> None:
        assert len(self.names) == len(self.pairs) == len(self.others)

    def text(self, engine: str) -> str:
        first = (n for signed, pair in zip(self.names, self.pairs) for n in (*signed, *pair))
        return " ".join(map(str, [engine, len(self.names), *first, *(n for signed in self.others for n in signed)])) + self.query.text("")


def free(query) -> list[set[int]]:
    return sorted((g for g in query.groups() if not query.preset(g)), key=max)


@dataclass(frozen=True)
class Answers:
    weight: str
    everything: str
    is_there: bool


def answers(q: Weighted) -> Answers:
    rows = q.query.rows()
    if not rows:
        return Answers("no row", "no row", False)
    weight = lambda row: math.prod(pair[value(row, signed)] for signed, pair in zip(q.names, q.pairs))
    has = lambda row, shows: all(row[-1 - x] == b for x, b in shows)
    # If no row shows the tuple, the program takes the bit of the last coordinate in each group.
    last = [next((x, b) for x, b in reversed(q.query.shows) if x in g) for g in free(q.query) if g & {x for x, _ in q.query.shows}]
    taken = [row for row in rows if has(row, last)]
    return Answers(str(sum(map(weight, taken))), str(sum(map(weight, rows))), any(has(row, q.query.shows) for row in rows))


def small(rng: random.Random) -> Iterator[Weighted]:
    """CA27E's requests, up to seven names, and weights up to 9. One weight in six is zero."""
    for query in rows_of.small(rng):
        groups = free(query)
        chosen = lambda: tuple((rng.randrange(2), rng.choice(sorted(g))) for g in groups)
        yield Weighted(query, chosen(), tuple((rng.choice((0, 1, 2, 3, 5, 9)), rng.choice((0, 1, 2, 3, 5, 9))) for _ in groups), chosen())


def misplaced(queries: list[Weighted], rng: random.Random) -> Iterator[Weighted]:
    """One name is of another group, or of one with a preset name."""
    for q in queries:
        if q.names and q.query.rows():
            at = rng.randrange(len(q.names))
            if outside := sorted(set(range(q.query.names)) - free(q.query)[at]):
                yield replace(q, names=(*q.names[:at], (rng.randrange(2), rng.choice(outside)), *q.names[at + 1:]))


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca30g"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca30g", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca30g" / ".hpc")


def opposite(q: Weighted, at: int) -> bool:
    """Is the chosen signed name the opposite of its group's oldest name? By the first row, since it is so in all."""
    row, group = q.query.rows()[0], free(q.query)[at]
    return value(row, q.names[at]) != row[-1 - max(group)]


def compared(program) -> list[str]:
    queries = list(small(random.Random(30)))
    every = program.path.parent / "all.tix"
    want = [answers(q) for q in queries]
    for engine, expected in {"w": [w.weight for w in want], "c": [w.weight for w in want], "l": [w.weight for w in want], "a": [w.everything for w in want]}.items():
        for q, w, got in zip(queries, expected, program.ask([q.text(engine) for q in queries], every), strict=True):
            if got != w:
                fail(f"{q.text(engine)}: the program prints {got!r}; expected {w!r}")
    outside = list(misplaced(queries, random.Random(31)))
    if served := [(q, got) for engine in "wc" for q, got in zip(outside, program.ask([q.text(engine) for q in outside], every), strict=True) if got != "another class"]:
        fail(f"a name of another class is taken: {served[0]}")
    good = "1 0 0 3 4 0 0 1 0 1 0 1"
    if program.ask([f"w {good}"], every) != ["4"]:
        fail("the well-formed neighbour of the malformed requests is refused")
    if refused := [line for line in program.ask(["w", "w 1 0 0 3", "w 0 1 0 1 0 1", "w 1 0 1 3 4 0 0 1 0 1 0 1", f"w {good} 1", f"q {good}"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    unturned = program.ask([q.text("x") for q in queries], every)
    selected = lambda q: {x for x, _ in q.query.shows}
    turned = lambda q, seen: any(opposite(q, at) and bool(g & selected(q)) == seen for at, g in enumerate(free(q.query)))
    there = [w.weight != "no row" for w in want]
    wrong = [got != w.weight for w, got in zip(want, unturned)]
    kinds = {"no class has an opposite name": lambda q: not turned(q, True) and not turned(q, False), "hidden classes only have one": lambda q: turned(q, False) and not turned(q, True), "a seen class has one": lambda q: turned(q, True)}
    counts = {what: (sum(t and kind(q) for t, q in zip(there, queries)), sum(t and w and kind(q) for t, w, q in zip(there, wrong, queries))) for what, kind in kinds.items()}
    seen = {"the conditions contradict each other": there.count(False), "a row shows the tuple": sum(w.is_there for w in want), "a row shows the tuple, and the tuple weighs 0": sum(w.is_there and w.weight == "0" for w in want),
            "a name selected twice": sum(len(selected(q)) < len(q.query.shows) for q in queries), "a class that is seen at two coordinates or more": sum(any(sum(x in g for x, _ in q.query.shows) > 1 for g in free(q.query)) for q in queries),
            "a weight of 0 that goes to the other tuple without the turn": sum(t and w.weight == "0" != got for t, w, got in zip(there, want, unturned))}
    if not all(seen.values()) or [bool(w) for _, w in counts.values()] != [False, False, True] or not all(n for n, _ in counts.values()):
        fail(f"the cases are too weak: {seen} {counts}")
    return [f"compared: {len(queries)} requests: the weight of the tuple by one choice of signed names, by another with the pairs turned along, by the rows of its extensions, and the weight of all rows",
            *(f"  {what}: {n}" for what, n in seen.items()), "without any turn: what is named | requests | another weight", *(f"  {what} | {n} | {w}" for what, (n, w) in counts.items()),
            f"refused: a name of another class or a decided one, at {len(outside)} requests; 6 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

def opposites(names: int, selected: int):
    """Names in opposite pairs. The newer name of each selected pair is a coordinate."""
    return rows_of.Query(names, tuple((2, 2 * x, 2 * x + 1) for x in range(names // 2)), tuple((names // 2 // selected * 2 * x, x % 2) for x in range(selected)))


QUERIES: Final = {"16 free names, 8 selected": (rows_of.free(16, 8), "xwcl"), "16 names, opposite in pairs, 4 selected": (opposites(16, 4), "xwcl"),
                  "64 free names, 32 selected": (rows_of.free(64, 32), "xwc"), "256 free names, 128 selected": (rows_of.free(256, 128), "xwc"),
                  "256 names, opposite in pairs, 64 selected": (opposites(256, 64), "xwc")}


def cases() -> Iterator[tuple[str, str, str, str]]:
    """The first choice is the newest name of each class, negated in turns, and the second one the oldest. For the engine x the names
    are the free ones and the pairs are turned here, so that it is CA29F's product with the right answer."""
    for what, (query, engines) in QUERIES.items():
        groups, bits = free(query), dict(query.shows)
        names, pairs = tuple((at % 2, min(g)) for at, g in enumerate(groups)), tuple((1 + at % 3, 2 + at % 5) for at, _ in enumerate(groups))
        oldest = tuple((0, max(g)) for g in groups)
        q = Weighted(query, names, pairs, oldest)
        right = math.prod(pair[bits[x] ^ t] if x in bits else sum(pair) for (t, x), pair in zip(names, pairs))
        turned = tuple(pair[::-1] if t ^ (len(g) == 2) else pair for (t, _), pair, g in zip(names, pairs, groups))
        for engine in engines:
            yield what, engine, (Weighted(query, oldest, turned, oldest) if engine == "x" else q).text(engine), str(right)


COUNTED: Final = (("CA30G.Represent", "class'45'of"), ("CA30G.Represent", "same'45'class"), ("CA30G.Represent", "turn"), ("CA30G.Represent", "by'45'names"), ("CA29F.Weights", "fibre"), ("CA24K.Classes", "older"), ("CA24K.Classes", "mentions"))


def counted(program) -> list[str]:
    lines = ["what one request enters: names passed on the way to a name's class (CA30G.Represent.class-of), classes compared (its same-class), pairs turned or kept (its turn), classes of a row weighed by the caller's",
             "names (its by-names), names of the product (CA29F.Weights.fibre), coordinates rewritten (CA24K.Classes.older) and asked about the newest name (its mentions).",
             "x: CA29F's product with pairs about the free names. w: any signed names. c: the same, and then a second choice. l: the sum over the tuple's extensions",
             "names; engine | class-of | same-class | turn | by-names | fibre | older | mentions"]
    for name, engine, text, want in cases():
        answer, counts = program.work(text)
        if answer.strip() != want:
            fail(f"{name}, {engine}: {answer}; expected {want}")
        lines.append(f"{name}; {engine} | " + " | ".join(str(program.functions(counts, module)[f]) for module, f in COUNTED))
    return lines


HEADER: Final = ("names", "engine", "round", "milliseconds")


def saved(path: Path, raw: list[tuple[str, str, int, float]]) -> None:
    """Write the samples and read them again. The names of the cases have commas, so the reader must see the quotes."""
    rows = [HEADER, *raw]
    with path.open("w", newline="") as file:
        csv.writer(file).writerows(rows)
    with path.open(newline="") as file:
        again = list(csv.reader(file))
    if again != [[str(field) for field in row] for row in rows] or any(len(row) != len(HEADER) for row in again):
        fail(f"{path.name} has other samples or fields than were written")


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
             "the order mixed in each round; bytes allocated, and the most live data that a collection saw", "names; engine | time | allocated | live"]
    for name, engine, text, _ in every:
        times = [t for a, b, _, t in raw if (a, b) == (name, engine)]
        done = subprocess.run([str(program.path), "+RTS", "-t", "--machine-readable", "-RTS"], input="\n".join([text] * REPEATED), capture_output=True, text=True, check=True)
        found = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{name}; {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {found['bytes allocated']} | {found['max_bytes_used']}")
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
            saved(STUDY / "raw.csv", raw)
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
