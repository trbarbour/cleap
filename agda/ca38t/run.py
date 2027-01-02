#!/usr/bin/env python3
"""Step CA38T, compiled (doc/reports/REPORT-CA38T.md). Run by hand; CI checks the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38t/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38t/run.py measure DIRECTORY'   # part 5: raw.csv and times.txt

The transcript is a file to which each process adds its output. Before the next one starts, the characters after the last end of a line
are taken off. Only the query, the first limit and a code for the layout are given beside it. Nobody gives a number or a text.
1. One command, cut after every character, and the rest of the search from the transcript. The rows are compared with an account that knows
   only the bounds.
2. Searches with any number of stops, at random.
3. Wrong transcripts: one digit of a number changed, a line left out, a line two times. Which are refused, and what the others lead to.
4. True transcripts under another query, first limit or layout.
5. Times and allocation.
In parts 3 and 4 each verdict is compared with one written here with regular expressions. Needs `agda` of the study's pin on the PATH.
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
NOW: Final = {"1": OLD, "2": OLD, "3": NEW}      # the releases, and the layout of their new searches
QUERIES: Final[tuple[Bundle, ...]] = ((1, 4, 1), (2, 5, 1), (3, 9, 2), (3, 10, 2), (0, 1, 0), (0, 0, 0), (4, 12, 3))
END: Final = "p99,1000000"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38t: {message}")


def compiled(directory: Path) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={directory}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=HERE / "ca38t", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"not compiled: {done.stdout[-3000:]}{done.stderr}")
    proofs = {"Recorded", "Checked", "Growing", "Displayed", "OwnerRight", "Between", "Through", "LinesRight", "Printed", "Stops"}
    if found := proofs & {path.stem for path in directory.rglob("*.hs")}:
        fail(f"proofs are compiled in: {found}")
    return directory / "Main"


def output_of(binary: Path, *lines: str, then: str = "") -> str:
    """One process: these lines, and then these characters."""
    done = subprocess.run([str(binary)], input="".join(f"{line}\n" for line in lines) + then, capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"{lines} failed: {done.stderr[-300:]}")
    return done.stdout


# The account --------------------------------------------------------------------------------------------------------------------

def in_order(query: Bundle, first: int) -> list[Row]:
    """The rows as a search by rounds finds them (REPORT-CA36J.md, section 4)."""
    b, t, c = query

    def choices(bound: int, value: int) -> int:
        return min(bound, bound - value + 1)
    found = [(max(0, choices(b, x) + choices(x, y) + choices(c, z) - first), (x + y, z))
             for x in range(b, -1, -1) for y in range(x, -1, -1) for z in range(c, -1, -1) if x + 2 * y + 1 + 3 * z == t]
    return [row for _, row in sorted(found, key=lambda pair: pair[0])]


def text_of(print_: int, query: Bundle, first: int, number: int) -> str:
    def residue(text: str) -> int:
        value = 0
        for symbol in text:
            value = 11 * value + SYMBOLS.index(symbol)
        return value % 97
    body = "".join(f"{n}." for n in [1, 1, print_, *query, first, number])
    return body + next(f"{c}." for c in range(1000) if residue(f"{body}{c}.") == 1)


def words(query: Bundle) -> str:
    return " ".join(map(str, query))


NUMERAL: Final = "(?:0|[1-9][0-9]*)"
PAGE: Final = re.compile(f"((?:{NUMERAL},{NUMERAL} )*)\\| ({NUMERAL}) (?:cut|exhausted)")
OTHERS: Final = re.compile(f"there|missing {NUMERAL}|no such number|no text|not the latest text|not a request|too long|other layout: z first")
TEXT: Final = re.compile("[0-9.]*")


def verdict(transcript: str, print_: int, query: Bundle, first: int, layout: int) -> str:
    """What `n` has to say, for a layout that is given."""
    *lines, rest = transcript.split("\n")
    for line in lines:
        if not (PAGE.fullmatch(line) or OTHERS.fullmatch(line) or TEXT.fullmatch(line)):
            return f"no such line: {line}\n"
    number = 0
    for line in lines:
        if page := PAGE.fullmatch(line):
            if number + len(page[1].split()) > int(page[2]):
                return f"the number {page[2]} can't follow {number}\n"
            number = int(page[2])
        elif TEXT.fullmatch(line):
            inner = text_of(print_, query, first, number)
            if line != f"0.1.{layout}.{inner}" and not (layout == OLD and line == inner):
                return f"not the text of this search, layout and number {number}: {line}\n"
    return f"after {number}, without the last {len(rest)} characters\n"


def rows_in(transcript: str, layout: int) -> list[Row]:
    pairs = [tuple(map(int, row.split(","))) for line in transcript.split("\n")[:-1] if "|" in line for row in line.split("|")[0].split()]
    return [(a, c) if layout == OLD else (c, a) for a, c in pairs]


def print_of(binary: Path, query: Bundle) -> int:
    return int(output_of(binary, "l", f"n l {words(query)} 0").split("\n")[-2].split(".")[2])


def has_text(transcript: str) -> bool:
    return any(TEXT.fullmatch(line) for line in transcript.split("\n")[:-1])


def whole_lines(binary: Path, query: Bundle, first: int, code: int, transcript: str, expected: str) -> str:
    """The transcript without the characters that the program says aren't a line."""
    said = output_of(binary, f"n {words(query)} {first} {code}", then=transcript)
    if said != expected:
        fail(f"{query} from {first}, {transcript!r}: {said!r}, and the account has {expected!r}")
    extra = int(said.split()[-2])
    return transcript[:len(transcript) - extra]


# 1 ------------------------------------------------------------------------------------------------------------------------------

PLANS: Final = ("p1,1000 p0,5 p1,1000 p99,1000000", "p0,0 p9,10 p2,13 p0,1", "p9,1 p1,30 p1,30 p1,30")


def every_cut(binary: Path, query: Bundle, first: int, plan: str, release: str) -> Counter[str]:
    count, layout, print_, expected = Counter[str](), NOW[release], print_of(binary, query), in_order(query, first)
    for front in ("", f"{release} l 90 - - p1,17"):                      # with and without a command before it
        before = output_of(binary, "o", f"{words(query)} {first}", front) if front else ""
        command = f"{release} l 90 - - {plan}"
        output = output_of(binary, f"t {words(query)} {first} {layout}", command, then=before) if front else output_of(binary, "o", f"{words(query)} {first}", command)
        done = set[str]()
        for end in range(len(output) + 1):
            transcript = before + output[:end]
            code = 0 if has_text(transcript) and end % 2 else layout
            kept = whole_lines(binary, query, first, code, transcript, verdict(transcript, print_, query, first, layout))
            count["cuts"] += 1
            count["cuts inside a line"] += kept != transcript
            if kept not in done:                                          # what is kept is the same for all cuts in one line
                done.add(kept)
                other = "2" if release == "3" else "3"
                final = kept + output_of(binary, f"t {words(query)} {first} {code}", f"{release if not kept else other} l 90 - - {END}", then=kept)
                if rows_in(final, layout) != expected or "exhausted" not in final.split("\n")[-3]:
                    fail(f"{query} from {first}, {plan}, cut at {end}: {final}, and the account has {expected}")
                count["searches finished from a transcript"] += 1
                count["  with the layout from a text"] += code == 0
    return count


# 2 ------------------------------------------------------------------------------------------------------------------------------

def many_stops(binary: Path, seed: int) -> Counter[str]:
    rng, count = random.Random(seed), Counter[str]()
    query, first, release = rng.choice(QUERIES), rng.choice((0, 0, 3)), rng.choice("123")
    layout, print_, transcript = NOW[release], print_of(binary, query), ""
    while "exhausted" not in transcript:
        pages = " ".join(f"p{rng.choice((0, 1, 1, 2, 99))},{rng.choice((0, 7, 60, 1000))}" for _ in range(rng.randint(1, 5)))
        by = rng.choice("123") if transcript else release                 # release 1 refuses a text of the layout with z first
        command = f"{by} {rng.choice('lc')} {rng.choice((90, 90, 90, 9))} {rng.choice(('-', '-', '-', 3))} - {pages}"
        code = 0 if has_text(transcript) else layout
        output = output_of(binary, f"t {words(query)} {first} {code}", command, then=transcript) if transcript else output_of(binary, "o", f"{words(query)} {first}", command)
        cut = rng.randint(0, len(output)) if rng.random() < 0.7 else len(output)
        transcript += output[:cut]
        code = 0 if has_text(transcript) else layout
        transcript = whole_lines(binary, query, first, code, transcript, verdict(transcript, print_, query, first, layout))
        count["processes"] += 1
        count["outputs that were cut"] += cut < len(output)
        count["commands that gave no page"] += "|" not in output
    if rows_in(transcript, layout) != in_order(query, first):
        fail(f"seed {seed}: {transcript}, and the account has {in_order(query, first)}")
    count["searches"] += 1
    return count


# 3 ------------------------------------------------------------------------------------------------------------------------------

def search_lines(binary: Path, query: Bundle) -> tuple[str, str]:
    """A search up to its last but one row, with a page for each row: all pages in one command, and one command for each page."""
    pages = len(in_order(query, 0)) - 1
    return (output_of(binary, "o", f"{words(query)} 0", "2 l 90 - - " + " ".join(["p1,1000"] * pages)),
            output_of(binary, "o", f"{words(query)} 0", *(["2 l 90 - - p1,1000"] * pages)))


def wrongs(lines: list[str]) -> dict[str, list[tuple[int, list[str]]]]:
    """Each way to be wrong, with the index of the line."""
    digits = [(i, [*lines[:i], line[:j] + d + line[j + 1:], *lines[i + 1:]]) for i, line in enumerate(lines) if "|" in line
              for j in range(line.index("|") + 2, line.rindex(" ")) for d in "0123456789" if d != line[j]]
    return {"a digit of a number changed": digits,
            "a page left out": [(i, lines[:i] + lines[i + 1:]) for i, line in enumerate(lines) if "|" in line],
            "a page two times": [(i, [*lines[:i + 1], *lines[i:]]) for i, line in enumerate(lines) if "|" in line]}


def wrong_ones(binary: Path, query: Bundle) -> dict[str, Counter[str]]:
    counts, print_, expected = dict[str, Counter[str]](), print_of(binary, query), in_order(query, 0)
    for output in search_lines(binary, query):
        ended = output.split("\n")[:-1]
        for lines in (ended, ended[:-1]):                                  # with its last text, and stopped before it
            for how, ways in wrongs(lines).items():
                for i, changed in ways:
                    transcript = "".join(f"{line}\n" for line in changed)
                    said = output_of(binary, f"n {words(query)} 0 {OLD}", then=transcript)
                    if said != verdict(transcript, print_, query, 0, OLD):
                        fail(f"{transcript!r}: {said!r}, and the account has {verdict(transcript, print_, query, 0, OLD)!r}")
                    follows = next((line for line in lines[i + 1:] if "|" in line or TEXT.fullmatch(line)), "")
                    count = counts.setdefault(f"{how}, {'a text follows' if follows and TEXT.fullmatch(follows) else 'another page follows' if follows else 'nothing follows'}", Counter[str]())
                    if not said.startswith("after"):
                        count["refused"] += 1
                        continue
                    final = transcript + output_of(binary, f"t {words(query)} 0 {OLD}", f"2 l 90 - - {END}", then=transcript)
                    count["accepted, and the rows are right" if rows_in(final, OLD) == expected else "accepted, and the rows are wrong"] += 1
    return counts


# 4 ------------------------------------------------------------------------------------------------------------------------------

def other_searches(binary: Path) -> dict[str, Counter[str]]:
    counts = dict[str, Counter[str]]()
    for query in QUERIES:
        for release in "12":
            with_text = output_of(binary, "o", f"{words(query)} 0", f"{release} l 90 - - p1,1000")
            for kind, transcript in (("with a text", with_text), ("without a text", "".join(f"{line}\n" for line in with_text.split("\n")[:-2]))):
                asked = [("another query", other, 0, OLD) for other in QUERIES if other != query] + [("another first limit", query, 3, OLD), ("another layout", query, 0, NEW)]
                for what, other, first, layout in asked:
                    said = output_of(binary, f"n {words(other)} {first} {layout}", then=transcript)
                    if said != verdict(transcript, print_of(binary, other), other, first, layout):
                        fail(f"{transcript!r} for {other}: {said!r}")
                    counts.setdefault(f"{what}, {kind}", Counter[str]())["accepted" if said.startswith("after") else "refused"] += 1
    return counts


def check(binary: Path) -> None:
    with ThreadPoolExecutor(4) as pool:
        jobs = [(query, first, plan, release) for query in QUERIES for first in (0, 3) for plan in PLANS for release in "123"]
        cuts = sum(pool.map(lambda job: every_cut(binary, *job), jobs), Counter[str]())
        many = sum(pool.map(lambda seed: many_stops(binary, seed), range(400)), Counter[str]())
        wrong = list(pool.map(lambda query: wrong_ones(binary, query), ((1, 4, 1), (2, 5, 1), (3, 9, 2), (3, 10, 2), (4, 12, 3))))
    print("1. One command, cut after every character. Each search that goes on from the transcript ends with its rows, in order")
    for what, n in cuts.items():
        print(f"  {what}: {n}")
    print("2. Any number of stops. Each transcript has the rows of the search, in order")
    for what, n in many.items():
        print(f"  {what}: {n}")
    print("3. Wrong transcripts. Each verdict is as in the account")
    for how in dict.fromkeys(how for counts in wrong for how in counts):
        print(f"  {how}: " + ", ".join(f"{what} {n}" for what, n in sorted(sum((counts.get(how, Counter()) for counts in wrong), Counter[str]()).items())))
    print("4. True transcripts of one page, under another name. Each verdict is as in the account")
    for how, count in other_searches(binary).items():
        print(f"  {how}: " + ", ".join(f"{what} {n}" for what, n in sorted(count.items())))


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(binary: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query: Bundle = (20, 60, 20)
    print_ = print_of(binary, query)

    def page(i: int) -> str:
        return f"{i % 50},{i % 7} {i % 31},{i % 5} | {20 * i + 20} cut\n"

    def transcript(size: int, texts: int) -> str:
        """So many pages, with a text after each so many."""
        return "".join(page(i) + (f"0.1.{OLD}.{text_of(print_, query, 0, 20 * i + 20)}\n" if texts and i % texts == texts - 1 else "") for i in range(size))
    at = int(output_of(binary, "l", f"n l {words(query)} 0 p9999,9999999").split("| ")[1].split()[0]) // 2
    front = output_of(binary, "o", f"{words(query)} 0", f"2 l 90 - - p9999,{at}")
    here, there = f"{words(query)} 0", f"2 l 90 - - p9999,{at}"
    loads: dict[str, tuple[str, str]] = {f"check {size} pages, {'no text' if not texts else f'a text after each {texts}'}": (f"n {here} {OLD}\n" + transcript(size, texts), f"after {20 * size}, without the last 0 characters\n")
                                         for size in (2000, 4000, 8000) for texts in (0, 4)}
    half = output_of(binary, f"k {here} {OLD} {at}", there)
    loads["go on from half of a search, number given"] = (f"k {here} {OLD} {at}\n{there}\n", half)
    loads["go on from half of a search, from the transcript"] = (f"t {here} 0\n{there}\n{front}", half)

    def run(way: str, *options: str) -> tuple[float, str]:
        begun = time.perf_counter()
        done = subprocess.run([str(binary), *options], input=loads[way][0], capture_output=True, text=True, timeout=600)
        spent = 1000 * (time.perf_counter() - begun)
        if done.returncode != 0 or done.stdout != loads[way][1]:
            fail(f"{way}: {done.stdout[:300]} {done.stderr[-300:]}")
        return spent, done.stderr
    samples: dict[str, list[float]] = {way: [] for way in loads}
    with (target / "raw.csv").open("w", newline="") as file:
        raw = csv.writer(file, lineterminator="\n")
        raw.writerow(["way", "round (0 is the warm-up)", "ms"])
        for round_ in range(ROUNDS + 1):
            for way in [*loads][round_ % len(loads):] + [*loads][:round_ % len(loads)]:
                spent, _ = run(way)
                raw.writerow([way, round_, f"{spent:.2f}"])
                if round_:
                    samples[way].append(spent)
    report = ["way | characters | ms: median (range) | allocated MB | largest live MB"]
    for way, (text, _) in loads.items():
        _, usage = run(way, "+RTS", "-s", "-A64k", "-G1", "-F0.1", "-RTS")
        allocated = re.search(r"([0-9,]+) bytes allocated in the heap", usage)
        live = re.search(r"([0-9,]+) bytes maximum residency", usage)
        if allocated is None or live is None:
            fail(usage)
        mb = [int(found[1].replace(",", "")) / 1e6 for found in (allocated, live)]
        ms = samples[way]
        report.append(f"{way} | {len(text)} | {statistics.median(ms):.0f} ({min(ms):.0f}-{max(ms):.0f}) | {mb[0]:.1f} | {mb[1]:.2f}")
    begun = time.perf_counter()
    for _ in range(20):
        output_of(binary, f"n {here} {OLD}")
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
