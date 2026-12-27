#!/usr/bin/env python3
"""Step CA27D: one index for the places of a key, compiled. What is printed is compared with an account that tries every
row and describes the index by the set of its names, and what the program does is counted and timed
(doc/reports/REPORT-CA27D.md). Run by hand; the study's check covers agda/clients/CA27D and agda/test/refused/CA27D only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27d/run.py check'     compare and count, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27d/run.py record'    the same, but write agda/ca27d/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27d/run.py time'      write agda/ca27d/times.txt and raw.csv; needs an idle machine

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
STUDY: Final = HERE / "ca27d"
ROUNDS: Final = 7
REPEATED: Final = 20

_spec = importlib.util.spec_from_file_location("ca23f_run", HERE / "ca23f" / "run.py")
assert _spec and _spec.loader
earlier = importlib.util.module_from_spec(_spec)
sys.modules["ca23f_run"] = earlier
_spec.loader.exec_module(earlier)
Guard = earlier.Guard


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27d: {message}")


# ---------------------------------------------------------------------------------------------------------------------
# The account. Names are numbers. It tries every row of the block's positions and compares the positions of a key in pairs.

@dataclass(frozen=True)
class Query:
    given: tuple[tuple[int, int], ...]              # the newest first
    keys: tuple[int, ...]
    guards: tuple[Guard, ...]

    def text(self, engine: str) -> str:
        numbers = [len(self.given), *(n for pair in self.given for n in pair), len(self.keys), *self.keys, len(self.guards), *(n for g in self.guards for n in (int(g.differ), g.left, g.right))]
        return " ".join([engine, *map(str, numbers)])

    def known(self) -> dict[int, int]:
        return dict(reversed(self.given))


def rows(q: Query, presets: bool = True) -> str:
    known = q.known() if presets else {}
    here = range(len(q.keys))
    good = (row for row in itertools.product((0, 1), repeat=len(q.keys))
            if all(row[x] == known.get(q.keys[x], row[x]) for x in here) and all(g.holds(row) for g in q.guards)
            and not any(q.keys[x] == q.keys[y] and row[x] != row[y] for x, y in itertools.combinations(here, 2)))
    return "".join("".join(map(str, row)) + " " for row in good)


def answers(q: Query) -> str:
    """What the index says of each name of the block, after each prefix"""
    known = {k: str(bool(b)).lower() for k, b in q.known().items()}
    lines = []
    for k in range(len(q.keys) + 1):
        said = [known[i] if i in known else str(q.keys.index(i)) if i in q.keys[:k] else "-" for i in q.keys]
        lines.append("".join(f" {s}" for s in said) + " |")
    return "".join(lines)


def bits_of(name: int) -> str:
    return bin(name)[:1:-1] if name else ""         # the lowest first, and nothing for 0


def shared(a: str, b: str) -> str:
    return os.path.commonprefix([a, b])


class Names:
    """A trie with compressed paths, as the set of the words at its nodes: the names, and where two of them part"""

    def __init__(self) -> None:
        self.names: set[str] = set()

    def words(self) -> set[str]:
        return self.names | {shared(a, b) for a, b in itertools.combinations(self.names, 2)}

    def way(self, name: str) -> tuple[int, int, int]:
        """The bits compared on the way to a name, one more for each label; the steps in which a write copies the bits before the point
        where a label and the name part; and the nodes that the write makes"""
        words, begin, steps, passed = self.words(), "", 0, 0
        while True:
            below = [w for w in words if w.startswith(begin)]
            if not below:
                return steps, 0, passed + 1
            word = min(below, key=len)              # the node that all of these are below
            here = len(shared(word, name)) - len(begin) + 1
            steps += here
            if word == name:
                return steps, 0, passed + 1
            if not name.startswith(word):
                return (steps, 0, passed + 2) if word.startswith(name) else (steps, here, passed + 3)
            begin, passed = name[:len(word) + 1], passed + 1

    def kept(self) -> tuple[int, int]:
        words = self.words()
        above = lambda w: max((len(v) + 1 for v in words if v != w and w.startswith(v)), default=0)
        return len(words), sum(len(w) - above(w) for w in words)


def numbers(q: Query) -> tuple[int, ...]:
    known, index = q.known(), Names()
    index.names = {bits_of(k) for k in known}
    asking = writing = making = writes = 0
    for k in q.keys:
        name = bits_of(k)
        steps, again, nodes = index.way(name)
        asking += steps
        if name not in index.names:
            writing, making, writes = writing + steps + again, making + nodes, writes + 1
            index.names.add(name)
    places = [q.keys.count(k) for k in dict.fromkeys(q.keys)]
    return (sum(k in known for k in q.keys) + sum(p * (p - 1) // 2 for p in places), len(q.keys) - writes, writes, asking, writing, making, *index.kept())


def small(rng: random.Random) -> Iterator[Query]:
    """Blocks of up to seven positions. The names are small ones, or far apart, or begin one another."""
    pools = [range(5), [0, 1, 2 ** 40, 2 ** 40 + 1, 3 * 2 ** 40], [1, 3, 7, 15, 31], [2 ** 20, 2 ** 21, 2 ** 30, 5 * 2 ** 20, 0]]
    for _ in range(5000):
        pool = list(rng.choice(pools))[:rng.randrange(1, 6)]
        keys = tuple(rng.choice(pool) for _ in range(rng.randrange(8)))
        term = lambda: rng.randrange(2 + len(keys)) if rng.random() < .15 or not keys else 2 + rng.randrange(len(keys))
        guards = tuple(Guard(rng.random() < .4, term(), term()) for _ in range(rng.randrange(4)))
        given = tuple((rng.choice(pool), rng.randrange(2)) for _ in range(rng.choice((0, 0, 1, 2, 3))))
        yield Query(given, keys, guards)


# ---------------------------------------------------------------------------------------------------------------------

def build(root: Path, counting: bool):
    for part in ("src", "clients", "ca27d"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(["--ghc-flag=-fhpc"] if counting else ["--ghc-flag=-rtsopts"]), "Main.agda"],
                          cwd=root / "ca27d", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout}{done.stderr}")
    return earlier.Program(root / "out" / "Main", root / "ca27d" / ".hpc")


def compared(program) -> list[str]:
    queries = list(small(random.Random(27)))
    every = program.path.parent / "all.tix"
    want_rows, want = [rows(q) for q in queries], [numbers(q) for q in queries]
    found = ["possible" if r or not q.keys and all(g.holds(()) for g in q.guards) else "impossible" for q, r in zip(queries, want_rows)]
    wants = {"r": want_rows, "o": want_rows, "x": [rows(q, False) for q in queries], "s": found, "t": found, "u": found, "i": [answers(q) for q in queries],
             "n": ["".join(f"{n} " for n in w) for w in want], "a": [str(w[1]) for w in want], "b": [str(w[0]) for w in want], "d": [str(w[1]) for w in want]}
    for engine, expected in wants.items():
        for q, w, got in zip(queries, expected, program.ask([q.text(engine) for q in queries], every), strict=True):
            if got != w:
                fail(f"{q.text(engine)}: the program prints {got!r}; expected {w!r}")
    for q, (_, conditions, writes, asking, writing, making, nodes, bits) in zip(queries, want):
        opened, decided = {bits_of(k) for k in q.keys} - {bits_of(k) for k, _ in q.given}, [bits_of(k) for k, _ in q.given]
        if not (conditions + writes == len(q.keys) and writes == len(opened) and asking <= sum(len(bits_of(k)) + 1 for k in q.keys) and writing <= sum(2 * len(w) + 1 for w in opened)
                and making <= sum(len(w) + 2 for w in opened) and nodes <= 2 * (len(opened) + len(decided)) and bits <= sum(map(len, [*opened, *decided]))):
            fail(f"a bound is broken: {q.text('n')}")
    if refused := [line for line in program.ask(["r", "r 0", "r 0 1 0 0 1", "q 0 0 0"], every) if line != "not a request"]:
        fail(f"a malformed request is answered: {refused}")
    wrong = sum(w != r for w, r in zip(wants["x"], want_rows))
    seen = {"no row is left": found.count("impossible"), "a key with three places or more": sum(max(map(q.keys.count, q.keys), default=0) > 2 for q in queries),
            "a drawn key decided before": sum(bool(set(q.keys) & q.known().keys()) for q in queries), "one key decided twice, each way": sum(len({k for k, _ in q.given}) < len(set(q.given)) for q in queries),
            "fewer conditions than with all pairs": sum(w[1] < w[0] for w in want), "a name above a million": sum(max(q.keys, default=0) > 10 ** 6 for q in queries)}
    if not (wrong and all(seen.values())):
        fail("the cases are too weak")
    return [f"compared: {len(queries)} requests: the index after each prefix, the ordered rows by the index and by CA19B's conditions, whether any is left, also with all pairs, and the eight numbers",
            *(f"  {what}: {n}" for what, n in seen.items()), f"noticed: an index without the decisions, other rows at {wrong} requests", "refused: 4 malformed requests"]


# ---------------------------------------------------------------------------------------------------------------------

WIDTH: Final = 128
SHAPES: Final[dict[str, tuple[int, ...]]] = {
    "one key": (1,) * WIDTH, "8 keys in turns": tuple(1 + x % 8 for x in range(WIDTH)), "all different: 1 to 128": tuple(range(1, WIDTH + 1)),
    "all different: multiples of 2^20": tuple(x << 20 for x in range(1, WIDTH + 1)), "all different: 2^0 to 2^127": tuple(1 << x for x in range(WIDTH))}


def blocks() -> Iterator[tuple[str, str, Query]]:
    for shape, keys in SHAPES.items():
        yield shape, "open", Query((), keys, ())
    for shape in ("one key", "all different: 1 to 128"):
        yield shape, "all decided", Query(tuple((k, 1) for k in dict.fromkeys(SHAPES[shape])), SHAPES[shape], ())


def cases() -> Iterator[tuple[str, str, str, str, str]]:
    for shape, start, q in blocks():
        told, conditions = numbers(q)[:2]
        for engine, want in {"a": str(conditions), "b": str(told), "d": str(conditions), "s": "possible", "t": "possible", "u": "possible"}.items():
            yield shape, start, engine, q.text(engine), want


COUNTED: Final = (("Kics.Runtime", "sameID"), ("CA11C.Compressed", "meet"), ("CA11C.Compressed", "common"), ("CA11C.Compressed", "put"), ("CA14C.Program", "map"), ("CA13H.Store", "tell"), ("CA13H.Store", "meet"))


def counted(program) -> list[str]:
    lines = [f"for one block of {WIDTH} positions, no guard. By the program: conditions of all pairs; here: conditions, writes, steps along names by the questions and by the writes, nodes made, nodes kept, bits kept"]
    for (shape, start, q), got in zip(blocks(), program.ask([q.text("n") for _, _, q in blocks()], program.path.parent / "all.tix"), strict=True):
        if got != "".join(f"{n} " for n in numbers(q)):
            fail(f"{shape}, {start}: {got}")
        lines.append(f"  {shape}, {start}: {got.rstrip()}")
    lines += ["what one request enters: steps that compare two names (Kics.Runtime.sameID), steps along a label (CA11C.Compressed.meet), steps that copy a part of one (its common), writes (its put),",
              "renaming conditions (CA14C.Program.map), conditions told to the store (CA13H.Store.tell), steps along it (its meet).",
              "a: the index's conditions alone. b: those of all pairs, as CA19B had them before CA28A. d: CA19B's. s, t, u: the same and the solver", "keys, decisions, engine | sameID | label | copy | put | map | tell | meet"]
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
        found = dict(re.findall(r'\("([^"]+)", "([^"]*)"\)', done.stderr))
        lines.append(f"{shape}, {start}, {engine} | {statistics.median(times):.2f} ({min(times):.2f} to {max(times):.2f}) | {found['bytes allocated']} | {found['max_bytes_used']}")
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
