#!/usr/bin/env python3
"""Step CA29T: the price of several draws after earlier decisions, compiled, compared, counted and measured (doc/reports/REPORT-CA29T.md). Run
by hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29t/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29t/run.py record'                the same, but write agda/ca29t/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29t/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, and the live memory
    python3 agda/ca29t/run.py table <raw.csv>                                            the summary, from the raw samples

The account here walks every path of the program, with the keys that are decided on it, and takes the most that one pays. The bill is the same
for each draw alone. So nothing is taken from the rule that the Agda modules prove. How often a function was entered is GHC's own count
(`-fhpc`). The times are of a build without it. Everything runs on a copy.
"""
import csv
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca29t" / "recorded.txt"
MALFORMED: Final = ("bad .0,1", "bad .0,1 1 2", "bad .2 0", "bbd . 0", "bax . 0", "xad . 0", "qad .,. 1", "qad .,.,. ", "ba", "bad", "bad.0 0")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29t: {message}")


def landed(step: str) -> ModuleType:
    spec = spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
wide: Final = landed("ca27o").wide                       # GHC's counters and the clock


# ---------------------------------------------------------------------------------------------------------------------
# Draws `upTo n` with a decision or none for each of their n places: "." open, "0" its value is selected, "1" the draw goes on

Key = tuple[int, int]
Guard = Callable[[tuple[int, ...]], bool]                # from the values so far, in their order
SHAPES: Final[dict[str, Callable[[int, int], Key]]] = {"d": lambda row, at: (row, at), "s": lambda row, at: (0, at), "o": lambda row, at: (0, row + at)}
GUARDS: Final[dict[str, str]] = {"a": "none", "z": "only 0 goes on", "n": "0 doesn't", "m": "the first draw must have its largest value"}


def guard(name: str, words: tuple[str, ...]) -> Guard:
    match name:
        case "a":
            return lambda values: True
        case "z":
            return lambda values: values[-1] == 0
        case "n":
            return lambda values: values[-1] != 0
        case "m":
            return lambda values: len(values) > 1 or values[0] == len(words[0])
    fail(f"no guard {name}")


def most(words: tuple[str, ...], shape: str, go: Guard) -> int:
    """The most that a path pays: one for each key that is neither decided nor met before on the path"""
    decided = {SHAPES[shape](row, at): bit == "1" for row, word in enumerate(words) for at, bit in enumerate(word) if bit != "."}

    def walk(row: int, at: int, values: tuple[int, ...], known: dict[Key, bool]) -> int:
        if row == len(words):
            return 0
        if at == len(words[row]):
            return ended(row, 0, values, known)
        key = SHAPES[shape](row, at)
        if key in known:
            return walk(row, at + 1, values, known) if known[key] else ended(row, len(words[row]) - at, values, known)
        return 1 + max(ended(row, len(words[row]) - at, values, known | {key: False}), walk(row, at + 1, values, known | {key: True}))

    def ended(row: int, value: int, values: tuple[int, ...], known: dict[Key, bool]) -> int:
        return walk(row + 1, 0, (*values, value), known) if go((*values, value)) else 0
    return walk(0, 0, (), decided)


@cache
def alone(word: str) -> int:
    return most((word,), "d", lambda values: True)


@cache
def hidden(word: str) -> int:
    """Open places that no path comes to. A path comes to a place if it can go on from all places before it."""
    return sum(bit == "." and "0" in word[:at] for at, bit in enumerate(word))


def as_written(words: tuple[str, ...], shape: str) -> tuple[str, ...]:
    """With common keys the newest decision for a key counts, and for all draws that have it."""
    decided = {SHAPES[shape](row, at): bit for row, word in enumerate(words) for at, bit in enumerate(word) if bit != "."}
    return tuple("".join(decided.get(SHAPES[shape](row, at), ".") for at in range(len(word))) for row, word in enumerate(words))


@dataclass(frozen=True)
class Case:
    words: tuple[str, ...]
    shape: str
    guard: str

    def text(self, demand: str) -> str:
        return f"{demand}{self.guard}{self.shape} {','.join(self.words)} 0"

    def account(self) -> dict[str, int]:
        written = as_written(self.words, self.shape)
        prices = {"b": sum(map(alone, written)), "c": sum(word.count(".") for word in written), "h": sum(map(hidden, written)), "l": most(self.words, self.shape, guard(self.guard, self.words))}
        if prices["l"] > prices["b"] or prices["c"] != prices["b"] + prices["h"] or self.shape == "d" and (prices["l"] == prices["b"]) != self.reaches():
            fail(f"{self}: {prices}")
        return prices

    def reaches(self) -> bool:
        """The premise of the theorem: values of paths that pay all of their draws, which the guard lets through while there is more to pay"""
        go, bills = guard(self.guard, self.words), [alone(word) for word in self.words]

        def full(word: str) -> set[int]:
            ends = {len(word) - at: word[:at + 1].count(".") for at, bit in enumerate(word) if bit != "1" and "0" not in word[:at]}
            if "0" not in word:
                ends[0] = word.count(".")
            return {value for value, paid in ends.items() if paid == alone(word)}

        def on(row: int, values: tuple[int, ...]) -> bool:
            return row == len(self.words) or any(sum(bills[row + 1:]) == 0 or go((*values, v)) and on(row + 1, (*values, v)) for v in full(self.words[row]))
        return on(0, ())


def rows(most_places: int, draws: int) -> list[tuple[str, ...]]:
    one = ["".join(word) for n in range(most_places + 1) for word in product(".01", repeat=n)]
    return list(product(one, repeat=draws))


def whole(words: tuple[str, ...]) -> str:
    """`wider` reads x, and then y. Whatever the target is, both are read to their end."""
    x, w, y = words
    return f"{alone(x) + alone(y)} {alone(x) + alone(w) + alone(y)} {most((x, y), 'd', lambda values: True)}"


def compared(program: wide.counting.Program) -> Iterator[str]:
    drawn = rows(3, 1) + rows(3, 2) + rows(2, 3)
    cases = [Case(words, shape, name) for words in drawn for shape in SHAPES for name in GUARDS]
    accounts = [case.account() for case in cases]
    pairs = [(case.text(demand), str(prices[demand])) for case, prices in zip(cases, accounts, strict=True) for demand in "bchl"]
    pairs += [(case.text("o"), "exhausted") for case in cases]
    queries = [(f"qad {','.join(words)} {t}", whole(words)) for words in rows(2, 3) for t in (0, 1, 3)]
    pairs += queries
    parts = [pairs[start::PARTS] for start in range(PARTS)]
    with ThreadPoolExecutor(4) as pool:
        printed = list(pool.map(lambda n: program.ask([request for request, _ in parts[n]], program.path.parent / f"grid-{n}.tix"), range(PARTS)))
    for part, lines in zip(parts, printed, strict=True):
        for (request, want), got in zip(part, lines, strict=True):
            if got != want:
                fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "malformed.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(drawn)} sequences of one to three draws, with three shapes of keys and four guards; {len(pairs) - len(queries)} requests, and {len(queries)} whole queries; {len(MALFORMED)} malformed requests refused"
    yield "keys | guard | sequences | the bill is higher than the least fuel | by at most | the count of open keys is higher | by at most"
    for shape, keys in (("d", "all different"), ("s", "those of the first draw"), ("o", "one place later")):
        for name, what in GUARDS.items():
            some = [prices for case, prices in zip(cases, accounts, strict=True) if (case.shape, case.guard) == (shape, name)]
            if shape == "d" and name == "a" and any(prices["b"] != prices["l"] for prices in some):
                fail("the prices don't add up")
            over = [[prices[which] - prices["l"] for prices in some] for which in "bc"]
            yield " | ".join((keys, what, str(len(some)), *(f"{sum(x > 0 for x in column)} | {max(column)}" for column in over)))
    unused = [tuple(map(int, want.split())) for _, want in queries]
    if any(a != least for a, _, least in unused):
        fail("the bill of x and y isn't the price of the query")
    yield f"in `wider`, the bill of x and y is the least fuel in all cases, and with the unused draw it is higher in {sum(b > least for _, b, least in unused)} of {len(unused)}"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

N: Final = 12
OPEN: Final = "." * N
CASES: Final = {"nothing decided": (OPEN, OPEN, OPEN), "first value of the first draw": ("0" + OPEN[1:], OPEN, OPEN), "values in the middle": (OPEN[:6] + "0" + OPEN[7:],) * 3,
                "each draw went on 6 times": ("1" * 6 + OPEN[6:],) * 3}
WAYS: Final = {"b": "the bill", "c": "every open key", "o": "one ordinary search", "l": "ordinary searches"}
COUNTED: Final = {"places": ("CA28C.Price", "remaining"), "keys": ("CA28C.Price", "charged"), "nodes": ("Kics.Runtime", "search")}
PARTS: Final = 16                                        # the requests, dealt out to this many runs of the program


def asked(case: str, way: str) -> str:
    return Case(CASES[case], "d", "a").text(way)


def expected(case: str, way: str) -> str:
    """With different keys and no guard, from each draw alone. `compared` checks this against all paths, for smaller draws."""
    return "exhausted" if way == "o" else str(sum(word.count(".") if way == "c" else alone(word) for word in CASES[case]))


def counted(program: wide.counting.Program) -> Iterator[str]:
    yield f"three draws with {N} places each: the reply / what is looked at: places, keys, nodes, nodes"
    yield "decisions | " + " | ".join(WAYS.values())
    for case in CASES:
        cells = []
        for way, column in zip(WAYS, ("places", "keys", "nodes", "nodes"), strict=True):
            file = program.path.parent / "one.tix"
            if (got := program.ask([asked(case, way)], file)) != [expected(case, way)]:
                fail(f"{case}, {way}: the program prints {got}")
            cells.append(f"{got[0]} / {wide.entered(program, file.read_text(), *COUNTED[column])}")
        yield " | ".join((case, *cells))


# ---------------------------------------------------------------------------------------------------------------------
# Times and memory

Place = tuple[str, str]
PLACES: Final[list[Place]] = [(case, way) for case in CASES for way in WAYS]


def sampled(program: Path, place: Place, options: tuple[str, ...] = ()) -> wide.timing.Sample:
    case, way = place
    sample = wide.timing.run(program, asked(case, way), options)
    if sample is None or sample.output != expected(case, way) + "\n":
        fail(f"{place}: {sample.output[:200] if sample else 'stopped by a limit'!r}")
    return sample


def measure(program: Path, samples: int, raw: Path) -> None:
    with raw.open("w", newline="") as file:
        table = csv.writer(file, lineterminator="\n")
        table.writerow(["round", "case", "way", "elapsed s", "cpu s", "allocated MB", "live MB"])
        for turn in range(samples + 1):                  # the first one is a warm-up
            for place in PLACES if turn % 2 else reversed(PLACES):
                sample = sampled(program, place)
                if turn:
                    table.writerow([turn, *place, f"{sample.elapsed:.4f}", f"{sample.cpu:.4f}", f"{sample.allocated:.3f}", ""])
        for place in PLACES:                             # memory is looked at after each 64 kB, so this isn't timed
            table.writerow(["live", *place, "", "", "", f"{sampled(program, place, ('-G1', '-A64k', '-F0.01')).live:.3f}"])
    model = next((line.split(":")[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "?")
    print(f"measured on {model}: {len(PLACES)} requests, one warm-up and {samples} rounds, every output compared, none stopped")
    table_of(raw)


def table_of(raw: Path) -> None:
    timed: dict[Place, list[dict[str, str]]] = {}
    held: dict[Place, float] = {}
    with raw.open() as file:
        for row in csv.DictReader(file):
            place = (row["case"], row["way"])
            if row["round"] == "live":
                held[place] = float(row["live MB"])
            else:
                timed.setdefault(place, []).append(row)

    def cell(place: Place) -> str:
        times = [1000 * float(row["elapsed s"]) for row in timed[place]]
        return f"{statistics.median(times):.1f} ({min(times):.1f} to {max(times):.1f}); {statistics.median(float(row['allocated MB']) for row in timed[place]):.1f}; {held[place]:.2f}"
    print("the start of the program is in each time\nms: median (range); allocated MB; largest live MB")
    print("decisions | " + " | ".join(WAYS.values()))
    for case in CASES:
        print(f"{case} | " + " | ".join(cell((case, way)) for way in WAYS))


def build(root: Path, *flags: str) -> Path:
    for part in ("src", "clients", "ca29t"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca29t", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / "out" / "Main"


def main() -> None:
    sys.setrecursionlimit(100_000)
    match sys.argv[1:]:
        case ["table", file]:
            table_of(Path(file))
        case ["measure", number, file] if number.isdigit() and int(number) >= 7:
            with tempfile.TemporaryDirectory() as name:
                measure(build(Path(name), "-rtsopts"), int(number), Path(file).resolve())
        case ["check" | "record" as command]:
            with tempfile.TemporaryDirectory() as name:
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca29t" / ".hpc")
                report = "\n".join([*counted(program), "", *compared(program)]) + "\n"
            print(report, end="")
            if command == "record":
                RECORDED.write_text(report)
            elif report != RECORDED.read_text():
                fail(f"this isn't what {RECORDED.name} says")
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
