#!/usr/bin/env python3
"""Step CA38J, compiled (doc/reports/REPORT-CA38J.md). Run by hand; CI checks the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38j/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38j/run.py measure DIRECTORY'   # part 5: raw.csv and times.txt

1. Transcripts of CA37T's program, in two layouts, cut after every character. The reader's account is compared with one written here with
   regular expressions, and the rows with an account of the search that knows only the bounds.
2. Page lines with one character changed, left out or added, in each place. Which are refused, and which are read as another page.
3. A repeated line, and whether its number tells.
4. The facts about strings that CA38J.Printed has as premises, for the compiled primitives.
5. Times for longer transcripts.
Needs `agda` of the study's pin on the PATH.
"""
import csv
import random
import re
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
SYMBOLS: Final = "0123456789."
Bundle = tuple[int, int, int]       # the bound of x, the target, the bound of z
Row = tuple[int, int]               # x + y, z
OLD: Final = 85
NEW: Final = 183
NAMES: Final = {OLD: "sum first", NEW: "z first"}
QUERIES: Final[tuple[Bundle, ...]] = ((1, 4, 1), (2, 5, 1), (3, 9, 2), (3, 10, 2), (0, 1, 0), (0, 0, 0), (4, 12, 3))


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38j: {message}")


def compiled(directory: Path) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={directory}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=HERE / "ca38j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"not compiled: {done.stdout[-3000:]}{done.stderr}")
    if any(path.stem in ("OwnerRight", "LinesRight", "Printed", "Stops") for path in directory.rglob("*.hs")):
        fail("proofs are compiled in")
    return directory / "Main"


def ran(binary: Path, way: str, *lines: str) -> list[str]:
    """One process, with all these lines."""
    done = subprocess.run([str(binary)], input="".join(f"{line}\n" for line in (way, *lines)), capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"{lines[0][:200]!r} failed: {done.stderr[-300:]}")
    return done.stdout.splitlines()


# The account --------------------------------------------------------------------------------------------------------------------

def read(text: str) -> Row:
    s, z = text.split(",")
    return int(s), int(z)


def in_order(query: Bundle, first: int) -> list[Row]:
    """The rows as a search by rounds finds them (REPORT-CA36J.md, section 4)."""
    b, t, c = query

    def choices(bound: int, value: int) -> int:
        return min(bound, bound - value + 1)
    found = [(max(0, choices(b, x) + choices(x, y) + choices(c, z) - first), (x + y, z))
             for x in range(b, -1, -1) for y in range(x, -1, -1) for z in range(c, -1, -1) if x + 2 * y + 1 + 3 * z == t]
    return [row for _, row in sorted(found, key=lambda pair: pair[0])]


def words(query: Bundle) -> str:
    return " ".join(map(str, query))


def number_in(line: str) -> int:
    return int(line.split("| ")[1].split()[0])


# The reader's account, written a second time ------------------------------------------------------------------------------------

NUMERAL: Final = "(?:0|[1-9][0-9]*)"
PAGE: Final = re.compile(f"((?:{NUMERAL},{NUMERAL} )*)\\| ({NUMERAL}) (cut|exhausted)")
MISSING: Final = re.compile(f"missing ({NUMERAL})")
REMARKS: Final = {"no text", "too long", "malformed", "other format", "damaged", "other counting", "other program", "other query", "other first limit",
                  "no layout is stored with this text", "other envelope", "unknown layout", "other layout: sum first", "other layout: z first",
                  "other layout: sum first, with names", "other layout: z first, with names", "not the latest text", "not a text of this search", "not a request"}


def account(line: str, layout: int) -> str | None:
    if page := PAGE.fullmatch(line):
        pairs = [read(row) for row in page[1].split()]
        rows = "".join(f" {a}+{c}" if layout == OLD else f" {c}+{a}" for a, c in pairs)
        return f"page {page[2]} {page[3]}{rows}"
    if short := MISSING.fullmatch(line):
        return f"short of {short[1]}"
    if re.fullmatch("[0-9.]*", line):
        return f"text {line}"
    return {"there": "reached", "no such number": "none"}.get(line) or (f"remark {line}" if line in REMARKS else None)


def account_of_all(characters: str, layout: int) -> list[str]:
    *lines, rest = characters.split("\n")
    told = list[str]()
    for line in lines:
        if (said := account(line, layout)) is None:
            return [*told, f"malformed [{line}]"]
        told.append(said)
    return [*told, f"unfinished [{rest}]"]


def reader(binary: Path, layout: int, characters: str) -> list[str]:
    done = subprocess.run([str(binary)], input=f"r {layout}\n{characters}", capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"the reader failed: {done.stderr[-300:]}")
    return done.stdout.splitlines()


# 1 ------------------------------------------------------------------------------------------------------------------------------

def transcript(binary: Path, query: Bundle, first: int, release: str) -> str:
    """A day with pages with rows and without, a command too early, one with a call too few, one that is refused, and the rest."""
    commands = [f"{release} l 90 - 1.1. p1,9", f"{release} l 90 - - p1,1000 p0,5", f"{release} l 90 1 - p1,1000", f"{'t' if release != '3' else 's'} l 90 - - p1,9",
                f"{release} l 90 - - p1,1000 p9,2 p99,1000000", f"{release} l 9 - - p1,9", "nonsense"]
    return "".join(f"{line}\n" for line in ran(binary, "o", f"{words(query)} {first}", *commands))


def every_cut(binary: Path, query: Bundle, first: int, release: str) -> Counter[str]:
    count, layout = Counter[str](), NEW if release == "3" else OLD
    shown = transcript(binary, query, first, release)
    for end in range(len(shown) + 1):
        got = reader(binary, layout, shown[:end])
        if got != account_of_all(shown[:end], layout) or not got[-1].startswith("unfinished"):
            fail(f"{query}, cut at {end}: {got}; the account has {account_of_all(shown[:end], layout)}")
        count["cuts"] += 1
        count["cuts that leave a part of a line"] += got[-1] != "unfinished []"
    rows = [(int(a), int(c)) for line in got if line.startswith("page") for a, c in [row.split("+") for row in line.split()[3:]]]
    if rows != in_order(query, first):
        fail(f"{query} from {first}: {rows}, and the account has {in_order(query, first)}")
    count["transcripts"] += 1
    count["lines"] += len(got) - 1
    return count


# 2 ------------------------------------------------------------------------------------------------------------------------------

ALPHABET: Final = "0123456789 ,.|:+=xyzcutexhausdA\t"
SAMPLES: Final = ("| 0 cut", "0,1 | 20 cut", "2,0 | 40 exhausted", "10,12 3,0 | 1205 cut", "there", "missing 30", "no such number")


def damaged(line: str) -> dict[str, set[str]]:
    return {"changed": {line[:i] + c + line[i + 1:] for i in range(len(line)) for c in ALPHABET} - {line},
            "left out": {line[:i] + line[i + 1:] for i in range(len(line))} - {line},
            "added": {line[:i] + c + line[i:] for i in range(len(line) + 1) for c in ALPHABET} - {line}}


def one_character(binary: Path) -> dict[str, Counter[str]]:
    counts = dict[str, Counter[str]]()
    for layout in (OLD, NEW):
        for line in SAMPLES:
            for how, lines in damaged(line).items():
                asked = sorted(lines)
                got = ran(binary, f"e {layout}", *asked)
                count = counts.setdefault(how, Counter[str]())
                for other, said in zip(asked, got, strict=True):
                    if said != (account(other, layout) or "malformed"):
                        fail(f"{other!r} is read as {said!r}")
                    count["refused" if said == "malformed" else "read as another line"] += 1
                    count["  of these with a digit changed, left out or added"] += said != "malformed" and re.sub("[0-9]+", "", other) == re.sub("[0-9]+", "", line)
    return counts


# 3 ------------------------------------------------------------------------------------------------------------------------------

def repeated(binary: Path) -> Counter[str]:
    """Each page line of each transcript, two times. Each page with rows needs at least a transition, so its number has to grow."""
    count = Counter[str]()
    for query in QUERIES:
        lines = transcript(binary, query, 0, "2").splitlines()
        for i, line in enumerate(lines):
            if "|" in line:
                got = reader(binary, OLD, "".join(f"{other}\n" for other in [*lines[:i + 1], line, *lines[i + 1:]]))
                if got[-1] != "unfinished []":
                    fail(f"{query}: {got}")
                before, told = 0, False
                for page in (said.split() for said in got if said.startswith("page")):
                    told |= len(page) > 3 and int(page[1]) <= before
                    before = int(page[1])
                with_rows = not line.startswith("|")
                if told != with_rows:
                    fail(f"{query}: {line} two times, and the numbers say {told}")
                count["repeated lines with rows: read, and the number didn't grow" if with_rows else "repeated lines without rows: read, and nothing tells"] += 1
    return count


# 4 ------------------------------------------------------------------------------------------------------------------------------

def check(binary: Path) -> None:
    with ThreadPoolExecutor(4) as pool:
        jobs = [(query, first, release) for query in QUERIES for first in (0, 3) for release in "123"]
        cuts = sum(pool.map(lambda job: every_cut(binary, *job), jobs), Counter[str]())
        ranges = [(0, 50000), (50000, 50000), (2**31 - 500, 1000), (2**63 - 500, 1000), (2**64 - 500, 1000), (10**40 - 500, 1000)]
        facts = list(pool.map(lambda r: ran(binary, f"s {r[0]} {r[1]}"), ranges))
    print("1. Transcripts, cut after every character. Each account is the same as the reader's")
    for what, n in cuts.items():
        print(f"  {what}: {n}")
    print("2. One character of a line. Each line is read or refused as in the account")
    for how, count in one_character(binary).items():
        print(f"  {how}: " + ", ".join(f"{what.strip()}: {n}" for what, n in count.items()))
    print("3. A page line two times")
    for what, n in repeated(binary).items():
        print(f"  {what}: {n}")
    if any(fact != ["all hold"] for fact in facts):
        fail(str(facts))
    print(f"4. The facts about strings hold for {sum(n for _, n in ranges)} numbers, up to 10^40")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(binary: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)

    def page(i: int) -> str:
        return f"{i % 50},{i % 7} {i % 31},{i % 5} | {20 * i + 20} cut\n"
    loads = {size: f"c {OLD}\n" + "".join(page(i) for i in range(size)) for size in (2000, 4000, 8000, 16000)}

    def run(size: int, *options: str) -> tuple[float, str]:
        begun = time.perf_counter()
        done = subprocess.run([str(binary), *options], input=loads[size], capture_output=True, text=True, timeout=600)
        spent = 1000 * (time.perf_counter() - begun)
        if done.returncode != 0 or done.stdout != f"{size}\n":
            fail(f"{size} lines: {done.stderr[-300:]}")
        return spent, done.stderr
    samples: dict[int, list[float]] = {size: [] for size in loads}
    with (target / "raw.csv").open("w", newline="") as file:
        raw = csv.writer(file, lineterminator="\n")
        raw.writerow(["lines", "round (0 is the warm-up)", "ms"])
        for round_ in range(ROUNDS + 1):
            for size in loads:
                spent, _ = run(size)
                raw.writerow([size, round_, f"{spent:.2f}"])
                if round_:
                    samples[size].append(spent)
    report = ["lines | characters | ms: median (range) | allocated MB | largest live MB"]
    for size, text in loads.items():
        _, usage = run(size, "+RTS", "-s", "-A64k", "-G1", "-F0.1", "-RTS")
        allocated = re.search(r"([0-9,]+) bytes allocated in the heap", usage)
        live = re.search(r"([0-9,]+) bytes maximum residency", usage)
        if allocated is None or live is None:
            fail(usage)
        mb = [int(found[1].replace(",", "")) / 1e6 for found in (allocated, live)]
        ms = samples[size]
        report.append(f"{size} | {len(text)} | {statistics.median(ms):.0f} ({min(ms):.0f}-{max(ms):.0f}) | {mb[0]:.1f} | {mb[1]:.2f}")
    begun = time.perf_counter()
    for _ in range(20):
        ran(binary, f"r {OLD}")
    report.append(f"\nStartup: {50 * (time.perf_counter() - begun):.1f} ms. Seven rounds after a warm-up, in turn; limit 600 s, none stopped. Live data: one more run with -A64k -G1 -F0.1")
    (target / "times.txt").write_text("\n".join(report) + "\n")


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as directory:
        binary = compiled(Path(directory))
        if sys.argv[1] == "measure":
            measure(binary, Path(sys.argv[2]))
        else:
            check(binary)


if __name__ == "__main__":
    main()
