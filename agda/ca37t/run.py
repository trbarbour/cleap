#!/usr/bin/env python3
"""Step CA37T, compiled (doc/reports/REPORT-CA37T.md). Run by hand; CI checks the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37t/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37t/run.py measure DIRECTORY'   # part 4: raw.csv and times.txt

1. Searches over many processes. Each process performs a few commands, each in a release chosen at random. Then its output is cut at any
   line, as if the process or the connection had ended there. The next process begins with any text that this search ever had, and the last
   number that the user saw. Each reply is that of an account written here. At the end the screen has the rows, in order, of an account of
   the search that knows only the bounds.
2. The same cuts, with texts kept by hand: the landed client goes on from the last text that the user saw.
3. What a restart accepts.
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
    sys.exit(f"ca37t: {message}")


def compiled(directory: Path) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={directory}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=HERE / "ca37t", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"not compiled: {done.stdout[-3000:]}{done.stderr}")
    if any(path.stem in ("OwnerRight", "ByHand", "Histories", "Stops") for path in directory.rglob("*.hs")):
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


def tagged(release: str, layout: int, inner: str) -> str:
    return inner if release == "1" else f"0.1.{layout}.{inner}"


def refusal(release: str, layout: int, text: str) -> str | None:
    """Why this release doesn't go on with the text. None if it does."""
    if not text.startswith("0.1."):
        return "no layout is stored with this text" if release == "t" else None
    return f"other layout: {NAMES[layout]}" if release in "1st" and layout != NOW[release] else None


def journey(binary: Path, seed: int) -> Counter[str]:
    rng, count = random.Random(seed), Counter[str]()
    query, first = rng.choice(QUERIES), rng.choice((0, 0, 3))
    print_ = print_of(binary, query)
    pages = [f"p{rng.choice((0, 1, 1, 2))},{rng.choice((0, 7, 60, 1000))}" for _ in range(rng.randint(3, 10))] + ["p99,1000000"]
    *whole, _ = ran(binary, "l", f"n l {words(query)} {first} {' '.join(pages)}")
    if [read(row) for row in rows_in(whole)] != in_order(query, first):
        fail(f"{query} from {first}: {rows_in(whole)}, and the account has {in_order(query, first)}")

    def number_at(done: int) -> int:
        return number_in(whole[done - 1]) if done else 0
    screen, done, layout = list[str](), 0, OLD
    seen, ever = list[str](), list[str]()                       # the texts that the user saw, and all texts of this search
    while True:
        count["processes"] += 1
        begin, position, text = f"{words(query)} {first}", done, ""
        if ever:
            used = rng.choice(ever)
            begin += f" {used} {number_at(done)}"
            place = int(used.split(".")[-3])
            count["restarts from " + ("the text at that number" if place == number_at(done) else "an older text" if place < number_at(done) else "a newer text")] += 1
            text = tagged("2" if used.startswith("0.1.") else "1", layout, text_of(print_, query, first, number_at(done)))
        commands, expected = [begin], list[str]()
        for _ in range(rng.randint(1, 4)):
            release, store = rng.choice("123st"), rng.choice("lc")
            upto = min(len(pages), position + rng.choice((0, 1, 1, 2)))
            wanted, number, kind = pages[position:upto], number_at(position), rng.choice(("good", "good", "named", "stale", "few"))
            believed = text if kind == "named" and text else "-"
            stale = [old for old in ever if old != text]
            if kind == "stale" and text and stale:
                commands.append(" ".join([release, store, "90", "-", rng.choice(stale), *wanted]))
                expected.append("not the latest text")
                count["commands with another text of this search"] += 1
                continue
            few = kind == "few" and number > 0 and bool(text)
            commands.append(" ".join([release, store, "90", str(number - 1) if few else "-", believed, *wanted]))
            if text and (why := refusal(release, layout, text)):
                expected.append(why)
                count["commands that a release refused"] += 1
            elif few:
                expected += ["missing 1"] * (1 + len(wanted)) + ["no text"]
                count["commands with a call too few"] += 1
            else:
                layout = layout if text else NOW[release]
                expected += (["there"] if text else []) + [in_layout(line, layout) for line in whole[position:upto]]
                position = upto
                text = tagged(release, layout, text_of(print_, query, first, number_at(position)))
                expected.append(text)
                ever.append(text)
                count["commands that went on"] += 1
        got = ran(binary, "o", *commands)
        if got != expected:
            fail(f"seed {seed}: {commands}: {got}; expected {expected}")
        reached = rng.randint(0, len(got)) if rng.random() < 0.7 else len(got)
        count["outputs that were cut"] += reached < len(got)
        part = got[:reached]
        count["  with a page seen and its text lost"] += any("|" in line for line in part) and "|" in part[-1]
        screen += part
        done += sum("|" in line for line in part)
        seen += [line for line in part if re.fullmatch(r"[0-9.]+", line)]
        if not seen:                                            # no text was ever seen, so the search has to begin again
            count["begun again, since no text was seen"] += 1
            screen, done, ever = [], 0, []
        elif done == len(pages):
            break
    code = NEW if seen[0].startswith(f"0.1.{NEW}.") else OLD
    rows = [read(row) if code == OLD else (read(row)[1], read(row)[0]) for row in rows_in(screen)]
    if rows != in_order(query, first):
        fail(f"seed {seed}: {rows} on the screen, and the account has {in_order(query, first)}")
    count["searches"] += 1
    return count


# 2 ------------------------------------------------------------------------------------------------------------------------------

def by_hand(binary: Path, seed: int) -> tuple[bool, bool]:
    """One page is seen, and its text is lost. Whether the screen is wrong at the end, by hand and with a restart."""
    rng = random.Random(seed)
    query = rng.choice(QUERIES[:4])
    rows = in_order(query, 0)
    before = rng.randint(0, len(rows) - 1)
    *first, text = ran(binary, "l", f"n l {words(query)} 0" + " p1,1000" * before)
    number = number_in(first[-1]) if first else 0
    lost = ran(binary, "l", f"o l 90 - {words(query)} {text} a{number} p1,1000")[:-1]
    hand = ran(binary, "l", f"o l 90 - {words(query)} {text} a{number} p99,1000000")
    owner = ran(binary, "o", f"{words(query)} 0 {text} {number_in(lost[-1])}", "1 l 90 - - p99,1000000")
    return tuple([read(row) for row in rows_in(first + lost + rest)] != rows for rest in (hand, owner))  # type: ignore[return-value]


# 3 ------------------------------------------------------------------------------------------------------------------------------

def restarts(binary: Path) -> None:
    query: Bundle = (1, 4, 1)
    print_ = print_of(binary, query)
    at = {number: text_of(print_, query, 0, number) for number in (10, 20, 40)}
    cases = {
        "the text of 20, and 20": (at[20], 20), "an older text, and 20": (at[10], 20), "a newer text, and 20": (at[40], 20),
        "the text of another query, and 20": (text_of(print_, (1, 4, 2), 0, 20), 20), "a text with another first limit, and 20": (text_of(print_, query, 3, 20), 20),
        "a text with one wrong symbol, and 20": (at[20].replace(".20.", ".30."), 20),
        "the text of 20, and a wrong number, 10": (at[20], 10), "the text of 20, and a number after the end, 99": (at[20], 99),
        "the text of another search of this query, with z first, and 20": (f"0.1.{NEW}.{at[20]}", 20)}
    print("restart with 0,1 on the screen, sum first | reply to release 2 | rows on the screen")
    for what, (text, number) in cases.items():
        got = ran(binary, "o", f"{words(query)} 0 {text} {number}", "2 l 90 - - p9,1000")
        screen = ["0,1", *rows_in(got)]
        right = [read(row) for row in screen] == in_order(query, 0)
        print(" | ".join((what, "goes on" if got[0] == "there" else got[0], f"{' '.join(screen)}{'' if got[0] != 'there' else ', right' if right else ', wrong'}")))


def check(binary: Path) -> None:
    with ThreadPoolExecutor(4) as pool:
        count = sum(pool.map(lambda seed: journey(binary, seed), range(400)), Counter[str]())
        wrong = list(pool.map(lambda seed: by_hand(binary, seed), range(1000, 1100)))
    print(f"{count.pop('searches')} searches, each reply as in the account. At the end each screen has the rows of the search, in order")
    for what, n in count.items():
        print(f"  {what}: {n}")
    print(f"{len(wrong)} searches where a page was seen and its text was lost: {sum(h for h, _ in wrong)} screens are wrong if the user goes on from the last text, and {sum(o for _, o in wrong)} after a restart with the number on the screen")
    restarts(binary)


# 4 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(binary: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query: Bundle = (20, 60, 20)
    line, _ = ran(binary, "l", f"n l {words(query)} 0 p9999,9999999")
    number, print_, stops = number_in(line), print_of(binary, query), 8
    part = -(-number // (stops + 1))
    places = [text_of(print_, query, 0, i * part) for i in range(stops + 1)]
    Processes = list[tuple[str, list[str]]]
    loads: dict[str, Processes] = {
        "landed client by hand, nine processes": [("l", [f"n l {words(query)} 0 p9999,{part}" if i == 0 else f"o l 90 - {words(query)} {places[i]} a{i * part} p9999,{part}"]) for i in range(stops + 1)],
        "owner, releases 1, 2 and 3 in turn, one process": [("o", [f"{words(query)} 0", *[f"{'123'[i % 3]} l 90 - - p9999,{part}" for i in range(stops + 1)]])],
        "the same in nine processes, each with a restart": [("o", [f"{words(query)} 0" + ("" if i == 0 else f" {places[i]} {i * part}"), f"{'123'[i % 3]} l 90 - - p9999,{part}"]) for i in range(stops + 1)]}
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
