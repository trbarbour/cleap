#!/usr/bin/env python3
"""Step CA28C: the price of a draw behind an earlier decision, compiled, compared, counted and measured (doc/reports/REPORT-CA28C.md). Run by
hand; the study's check covers the Agda modules and the refused files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28c/run.py check'                 replies and counts, against the recorded text
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28c/run.py record'                the same, but write agda/ca28c/recorded.txt
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28c/run.py measure 7 <raw.csv>'   a warm-up and 7 rounds, and the live memory
    python3 agda/ca28c/run.py table <raw.csv>                                            the summary, from the raw samples

The account here lists every continuation of the decisions, and the path that each one takes. A price is the most that a path asks for, and a
key is hidden if no path asks for it. So nothing is taken from the rule that the Agda modules prove. How often a function was entered is GHC's
own count (`-fhpc`). The times are of a build without it. Everything runs on a copy.
"""
import csv
import shutil
import statistics
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from dataclasses import dataclass
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
RECORDED: Final = HERE / "ca28c" / "recorded.txt"
MALFORMED: Final = ("rf.0.", "rf.0. 1 2", "rf.2. 1", "rg.0. 1", "zf.0. 1", "qf.0. 1", "of.0. ", "r", "rf")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28c: {message}")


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
# A draw `upTo n` with a decision or none for each of its n places: "." open, "0" its value is selected, "1" the draw goes on

@dataclass(frozen=True)
class Route:
    value: int
    places: tuple[int, ...]                              # where it came to a choice

    def asks(self, word: str) -> int:
        return sum(word[place] == "." for place in self.places)


@cache
def paths(word: str) -> tuple[Route, ...]:
    """The paths of all continuations, each once, with the values from n down to 0, which is the order of the search"""
    n, found = len(word), set()
    for bits in product(*("01" if c == "." else c for c in word)):
        end = next((place for place, bit in enumerate(bits) if bit == "0"), n)
        found.add(Route(n - end, tuple(range(min(end + 1, n)))))
    return tuple(sorted(found, key=lambda path: -path.value))


def account(word: str, demand: str, fuel: int = 0) -> str:
    ways, opened = paths(word), [place for place, c in enumerate(word) if c == "."]
    worst = max(way.asks(word) for way in ways)
    asked = {place for way in ways for place in way.places}
    reached = max(len(way.places) - (way.value > 0) for way in ways)     # places that some path goes on from
    match demand:
        case "r" | "l":
            return str(worst)
        case "s":
            return str(reached)
        case "k":
            return str(reached - sum(place < reached for place in opened))
        case "p":
            return str(len(opened))
        case "h":
            return str(sum(place not in asked for place in opened))
        case "c":
            return "".join("-" if c != "." else "a" if place in asked else "h" for place, c in enumerate(word))
        case "o":
            return " ".join(["cut" if worst > fuel else "exhausted", *(str(way.value) for way in ways if way.asks(word) <= fuel)])
    fail(f"no demand {demand}")


def query(word: str, c: int) -> str:
    """`change`: every path reads the first draw and then the whole second one, which has c keys of its own."""
    return f"{word.count('.') + c} {max(a.asks(word) + b.asks('.' * c) for a in paths(word) for b in paths('.' * c))}"


def words(most: int) -> list[str]:
    return ["".join(word) for n in range(most + 1) for word in product(".01", repeat=n)]


def compared(program: wide.counting.Program) -> Iterator[str]:
    small, first = words(6), words(3)
    draws = [(f"{demand}{order}{word} {0}", account(word, demand)) for word in small for order in "fb" for demand in "rskphcl"]
    searches = [(f"o{order}{word} {fuel}", account(word, "o", fuel)) for word in small for order in "fb" for fuel in range(len(word) + 2)]
    whole = [(f"q{order}{word} {t} {c}", query(word, c)) for word in first for order in "fb" for t in range(5) for c in range(3)]
    pairs = draws + searches + whole
    printed = program.ask([request for request, _ in pairs], program.path.parent / "grid.tix")
    for (request, want), got in zip(pairs, printed, strict=True):
        if got != want:
            fail(f"{request}: the program prints {got!r}; expected {want!r}")
    if answered := [line for line in program.ask(list(MALFORMED), program.path.parent / "malformed.tix") if line != "not a request"]:
        fail(f"a malformed request is answered: {answered}")
    yield f"compared: {len(small)} rows of decisions for up to 6 places, each in two orders; {len(draws)} requests about prices and keys, {len(searches)} ordinary searches, {len(whole)} whole queries; {len(MALFORMED)} malformed requests refused"
    yield "places | rows of decisions | the count of open keys is too high | by at most"
    for n in range(7):
        high = [int(account(word, "p")) - int(account(word, "r")) for word in small if len(word) == n]
        yield f"{n} | {len(high)} | {sum(h > 0 for h in high)} | {max(high)}"
    over = [tuple(map(int, query(word, c).split())) for word in first for c in range(3)]
    yield f"in `change`, CA20F's price is higher than the least fuel in {sum(a > b for a, b in over)} of {len(over)} cases"


# ---------------------------------------------------------------------------------------------------------------------
# What is computed

N: Final = 200
CASES: Final = {"nothing decided": "." * N, "first value selected": "0" + "." * (N - 1), "a value in the middle": "." * 100 + "0" + "." * 99, "went on 100 times, then a value": "1" * 100 + "." * 50 + "0" + "." * 49}
WAYS: Final = {"r": "what is left to pay", "p": "every open key", "l": "ordinary searches"}
COUNTED: Final = {"places": ("CA28C.Price", "remaining"), "keys": ("CA15E.Prune", "opens"), "nodes": ("Kics.Runtime", "search")}


def price(word: str, way: str) -> int:
    """For rows that are too long to list their continuations: a value at `end`, or none"""
    end = word.find("0")
    return word.count(".") if way == "p" or end < 0 else word[:end].count(".")


def asked(word: str, way: str) -> str:
    return f"{way}b{word} 0"


def counted(program: wide.counting.Program) -> Iterator[str]:
    yield f"a draw with {N} places: the price / what is looked at: places, keys, nodes"
    yield "decisions | " + " | ".join(WAYS.values())
    for case, word in CASES.items():
        cells = []
        for way, column in zip(WAYS, COUNTED, strict=True):
            file = program.path.parent / "one.tix"
            if (got := program.ask([asked(word, way)], file)) != [str(price(word, way))]:
                fail(f"{case}, {way}: the program prints {got}")
            work = {what: wide.entered(program, file.read_text(), *where) for what, where in COUNTED.items()}
            if any(work[what] for what in COUNTED if what != column):
                fail(f"{case}, {way}: {work}")
            cells.append(f"{got[0]} / {work[column]}")
        yield " | ".join((case, *cells))


# ---------------------------------------------------------------------------------------------------------------------
# Times and memory

Place = tuple[str, str]
PLACES: Final[list[Place]] = [(case, way) for case in CASES for way in WAYS]


def sampled(program: Path, place: Place, options: tuple[str, ...] = ()) -> wide.timing.Sample:
    case, way = place
    sample = wide.timing.run(program, asked(CASES[case], way), options)
    if sample is None or sample.output != f"{price(CASES[case], way)}\n":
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
    for part in ("src", "clients", "ca28c"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__", "main", ".hpc"))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"], cwd=root / "ca28c", capture_output=True, text=True)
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
                program = wide.counting.Program(build(Path(name), "-fhpc"), Path(name) / "ca28c" / ".hpc")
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
