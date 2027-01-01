#!/usr/bin/env python3
"""Step CA38I, compiled (doc/reports/REPORT-CA38I.md). Run by hand; CI checks the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca38i/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca38i/run.py measure DIRECTORY'   # part 4: raw.csv and times.txt

1. One command with several pages, and its output cut after every character. Lines that are complete are kept. The next process gets the
   last number on the screen, and one of four kinds of evidence of the layout. Then the screen has the rows, in order, of an account of the
   search that knows only the bounds.
2. Searches with any number of such stops, at random.
3. Wrong numbers: each number from 0 up is given in place of the one on the screen, and the part of a number that a cut line shows.
4. Times and allocation.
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
NOW: Final = {"1": OLD, "2": OLD, "3": NEW, "s": OLD, "t": NEW}      # the releases, and the layout of their new searches
QUERIES: Final[tuple[Bundle, ...]] = ((1, 4, 1), (2, 5, 1), (3, 9, 2), (3, 10, 2), (0, 1, 0), (0, 0, 0), (4, 12, 3))


def fail(message: str) -> NoReturn:
    sys.exit(f"ca38i: {message}")


def compiled(directory: Path) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={directory}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=HERE / "ca38i", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"not compiled: {done.stdout[-3000:]}{done.stderr}")
    if any(path.stem in ("OwnerRight", "Between", "Through", "Histories", "Stops") for path in directory.rglob("*.hs")):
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


def number_in(line: str) -> int:
    return int(line.split("| ")[1].split()[0])


def rows_in(lines: list[str]) -> list[str]:
    return [row for line in lines if "|" in line for row in line.split("|")[0].split()]


def print_of(binary: Path, query: Bundle) -> int:
    return int(ran(binary, "l", f"n l {words(query)} 0")[-1].split(".")[2])


# 1 ------------------------------------------------------------------------------------------------------------------------------

def in_layout(line: str, code: int) -> str:
    rows, bar, end = line.partition("| ")
    return "".join(f"{row if code == OLD else ','.join(reversed(row.split(',')))} " for row in rows.split()) + bar + end


def complete(output: str) -> list[str]:
    """The lines that ended. A last line without its end is left out."""
    return output.split("\n")[:-1]


def output_of(binary: Path, way: str, *lines: str) -> str:
    return "".join(f"{line}\n" for line in ran(binary, way, *lines))


def start_with(query: Bundle, first: int, layout: int, evidence: str | None, number: int) -> tuple[str, str]:
    """The first lines of a process that goes on."""
    return (f"k {words(query)} {first} {layout} {number}", "") if evidence is None else ("o", f"{words(query)} {first} {evidence} {number}")


def go_on(binary: Path, query: Bundle, first: int, layout: int, evidence: str | None, number: int, *commands: str) -> str:
    way, begin = start_with(query, first, layout, evidence, number)
    return output_of(binary, way, *([begin] if begin else []), *commands)


def screen_rows(screen: list[str], layout: int) -> list[Row]:
    rows = [read(row) for row in rows_in(screen)]
    return rows if layout == OLD else [(s, z) for z, s in rows]


def last_number(screen: list[str]) -> int:
    return ([0] + [number_in(line) for line in screen if "|" in line])[-1]


PLANS: Final = ("p1,1000 p0,5 p1,1000 p99,1000000", "p0,0 p9,10 p2,13 p0,1", "p9,1 p1,30 p1,30 p1,30")
END: Final = "p99,1000000"


def every_cut(binary: Path, query: Bundle, first: int, plan: str, release: str) -> Counter[str]:
    """A first page, and then a command with all pages of the plan, cut after each character."""
    count, layout, print_ = Counter[str](), NOW[release], print_of(binary, query)
    front = ran(binary, "o", f"{words(query)} {first}", f"{release} l 90 - - p1,17")
    before, text = front[:-1], front[-1]
    command = f"{release} l 90 - - {plan}"
    output = output_of(binary, "o", f"{words(query)} {first} {text} {last_number(before)}", command)
    count["commands"] += 1
    expected = in_order(query, first)
    endings: dict[int, bool] = {}
    for end in range(len(output) + 1):
        seen = complete(output[:end])
        count["cuts"] += 1
        count["cuts inside a line"] += end > 0 and output[end - 1] != "\n"
        if len(seen) not in endings:                          # what the user keeps is the same for all cuts in one line
            screen = before + seen
            number = last_number(screen)
            count["boundaries"] += 1
            count["boundaries after a page without rows"] += bool(seen) and seen[-1].startswith("|")
            count["boundaries before the first page of the command"] += not any("|" in line for line in seen)
            far = text_of(print_, query, first, number + 1000)
            kinds = {"the text before the command": text, "the text of 0": tagged(release, layout, text_of(print_, query, first, 0)),
                     "a text of a number that was never reached": tagged(release, layout, far), "no text, the layout": None}
            for evidence in kinds.values():
                rest = complete(go_on(binary, query, first, layout, evidence, number, f"{'2' if end % 2 else '3'} l 90 - - {END}"))
                final = screen + rest
                if screen_rows(final, layout) != expected or "exhausted" not in rest[-2]:
                    fail(f"{query} from {first}, {plan}, cut at {end}: {final}, and the account has {expected}")
                count["restarts"] += 1
            endings[len(seen)] = True
    return count


def tagged(release: str, layout: int, inner: str) -> str:
    return inner if release == "1" else f"0.1.{layout}.{inner}"


# 2 ------------------------------------------------------------------------------------------------------------------------------

def many_stops(binary: Path, seed: int) -> Counter[str]:
    rng, count = random.Random(seed), Counter[str]()
    query, first, release = rng.choice(QUERIES), rng.choice((0, 0, 3)), rng.choice("23")
    layout, print_ = NOW[release], print_of(binary, query)
    screen = list[str]()
    stops = 0
    while True:
        pages = [f"p{rng.choice((0, 1, 1, 2, 99))},{rng.choice((0, 7, 60, 1000))}" for _ in range(rng.randint(1, 5))]
        command = f"{rng.choice('23')} {rng.choice('lc')} 90 - - {' '.join(pages)}"
        number = last_number(screen)
        if stops == 0:
            output = output_of(binary, "o", f"{words(query)} {first}", command.replace(command[0], release, 1))
        else:
            evidence = rng.choice((None, tagged("2", layout, text_of(print_, query, first, rng.choice((0, number, number + 9))))))
            output = go_on(binary, query, first, layout, evidence, number, command)
        cut = rng.randint(0, len(output)) if stops < 12 else len(output)
        screen += complete(output[:cut])
        count["processes"] += 1
        count["outputs that were cut"] += cut < len(output)
        stops += 1
        if screen and any("exhausted" in line for line in screen):
            break
        if stops > 40:
            evidence = None
            screen += complete(go_on(binary, query, first, layout, evidence, last_number(screen), f"2 l 90 - - {END}"))
            break
    if screen_rows(screen, layout) != in_order(query, first):
        fail(f"seed {seed}: {screen}, and the account has {in_order(query, first)}")
    count["searches"] += 1
    return count


# 3 ------------------------------------------------------------------------------------------------------------------------------

def wrong_numbers(binary: Path, query: Bundle) -> Counter[str]:
    """Each boundary of a search with a row a page, and each number in place of the right one."""
    count = Counter[str]()
    print_, rows = print_of(binary, query), in_order(query, 0)
    lines = ran(binary, "o", f"{words(query)} 0", "1 l 90 - - " + " ".join(["p1,1000"] * (len(rows) + 1)))[:-1]
    places = [number_in(line) for line in lines]              # of each row, and then the end
    text = text_of(print_, query, 0, 0)
    for seen in range(1, len(lines)):
        for number in range(places[-1] + 3):
            got = ran(binary, "o", f"{words(query)} 0 {text} {number}", f"1 l 90 - - {END}")
            screen = screen_rows(lines[:seen] + got, OLD)
            after = [row for row, place in zip(rows, places) if place > number]       # the account's forecast
            if number <= places[-1] and screen != rows[:seen] + after:
                fail(f"{query}, {number} for {places[seen - 1]}: {screen}, and not {rows[:seen] + after}")
            if number == places[seen - 1]:
                count["the right number"] += 1
                if screen != rows:
                    fail(f"{query}: {screen}")
            elif number > places[-1]:
                count["after the end: no such number, and nothing is shown"] += 1
                if got[0] != "no such number" or screen != rows[:seen]:
                    fail(f"{query}, {number}: {got}")
            elif len(screen) > len(rows):
                count["too small: rows come twice, and nothing is noticed"] += 1
            elif len(screen) < len(rows):
                count["too large: rows are lost, and nothing is noticed"] += 1
            else:
                count["wrong, but no row between the two numbers: the same rows"] += 1
    return count


def cut_numbers(binary: Path, query: Bundle) -> Counter[str]:
    """The user takes the number of a last line that isn't complete, and keeps its rows."""
    count = Counter[str]()
    print_, rows = print_of(binary, query), in_order(query, 0)
    lines = ran(binary, "o", f"{words(query)} 0", "1 l 90 - - " + " ".join(["p1,1000"] * len(rows)))[:-1]
    for i, line in enumerate(lines):
        digits = str(number_in(line))
        for some in range(1, len(digits)):
            got = ran(binary, "o", f"{words(query)} 0 {text_of(print_, query, 0, 0)} {digits[:some]}", f"1 l 90 - - {END}")
            count["right" if screen_rows(lines[:i + 1] + got, OLD) == rows else "wrong"] += 1
    return count


def check(binary: Path) -> None:
    with ThreadPoolExecutor(4) as pool:
        jobs = [(query, first, plan, release) for query in QUERIES for first in (0, 3) for plan in PLANS for release in "123"]
        cuts = sum(pool.map(lambda job: every_cut(binary, *job), jobs), Counter[str]())
        many = sum(pool.map(lambda seed: many_stops(binary, seed), range(400)), Counter[str]())
        wrong = sum(pool.map(lambda query: wrong_numbers(binary, query), QUERIES[:4]), Counter[str]())
        part = sum(pool.map(lambda query: cut_numbers(binary, query), QUERIES[:4]), Counter[str]())
    for title, count in (("1. One command, cut after every character. Each restart ends with the rows of the search, in order", cuts),
                         ("2. Any number of stops. Each screen has the rows of the search, in order", many),
                         ("3. Another number than the one on the screen. Each reply is as forecast", wrong),
                         ("   The number of a cut line, without its last digits", part)):
        print(title)
        for what, n in count.items():
            print(f"  {what}: {n}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(binary: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query: Bundle = (20, 60, 20)
    line, _ = ran(binary, "l", f"n l {words(query)} 0 p9999,9999999")
    number, print_, stops = number_in(line), print_of(binary, query), 8
    part = -(-number // (stops + 1))
    places = [text_of(print_, query, 0, i * part) for i in range(stops + 1)]
    pages = [f"p9999,{part}"] * (stops + 1)
    Processes = list[tuple[str, list[str]]]
    loads: dict[str, Processes] = {
        "nine pages in one command": [("o", [f"{words(query)} 0", f"2 l 90 - - {' '.join(pages)}"])],
        "a page a process, each from the first text": [("o", [f"{words(query)} 0" + ("" if i == 0 else f" 0.1.{OLD}.{places[0]} {i * part}"), f"2 l 90 - - {pages[0]}"]) for i in range(stops + 1)],
        "a page a process, each from the layout": [("o", [f"{words(query)} 0", f"2 l 90 - - {pages[0]}"]) if i == 0 else (f"k {words(query)} 0 {OLD} {i * part}", [f"2 l 90 - - {pages[0]}"]) for i in range(stops + 1)]}
    for way, processes in loads.items():
        if rows_in([x for letter, lines in processes for x in ran(binary, letter, *lines)]) != rows_in([line]):
            fail(f"{way}: other rows")
    times: dict[str, list[float]] = {way: [] for way in loads}
    raw = list[tuple[str, int, str]]()
    for round_ in range(ROUNDS + 1):
        at = round_ % len(loads)
        for way in [*loads][at:] + [*loads][:at]:
            began = time.perf_counter()
            for letter, lines in loads[way]:
                ran(binary, letter, *lines)
            took = 1000 * (time.perf_counter() - began)
            raw.append((way, round_, f"{took:.2f}"))
            if round_:
                times[way].append(took)
    table = ["way | ms: median (range) | allocated MB | largest live MB in one process"]
    for way, processes in loads.items():
        live, allocated = 0, 0
        for letter, lines in processes:
            done = subprocess.run([str(binary), "+RTS", "-S", "-A64k", "-G1", "-F0.1", "-RTS"], input="\n".join([letter, *lines, ""]), capture_output=True, text=True, timeout=600)
            live = max([live, *(int(m) for m in re.findall(r"^\s*\d+\s+\d+\s+(\d+)\s+\d", done.stderr, re.M))])
            found = re.search(r"([\d,]+) bytes allocated", done.stderr)
            if done.returncode != 0 or found is None:
                fail("no count of the allocation")
            allocated += int(found[1].replace(",", ""))
        t = times[way]
        table.append(f"{way} | {statistics.median(t):.0f} ({min(t):.0f}-{max(t):.0f}) | {allocated / 1e6:.1f} | {live / 1e6:.2f}")
    table += ["", "Bounds 20 and 20, target 60, nine pages. Agda's own GHC flags and -rtsopts. Seven rounds after a warm-up, in turn; limit 600 s for a process, none stopped. Live data: the largest at a collection in one more run with -A64k -G1 -F0.1, so after every 64 kB up to the end"]
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("way", "round (0 is the warm-up)", "ms of all processes"))
        writer.writerows(raw)
    (target / "times.txt").write_text("\n".join(table) + "\n")
    print("\n".join(table))


# -------------------------------------------------------------------------------------------------------------------------------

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
