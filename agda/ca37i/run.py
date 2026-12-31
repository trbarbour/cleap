#!/usr/bin/env python3
"""Step CA37I, compiled (doc/reports/REPORT-CA37I.md). Run by hand; CI checks the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37i/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37i/run.py measure DIRECTORY'   # part 4: raw.csv and times.txt

1. Stored searches of an application whose release changes before each process, forward or back. A text goes back to release 1 only
   through the check. Each reply is that of an account written here. At the end a reader who knows the last text, the screen and the
   layout of release 1 gets the rows, in order, of an account of the search that knows only the bounds.
2. The same without the check. Who reads what is compared with the two conditions that CA37I.Mixing proves.
3. The table of what works with what, as the programs reply.
4. Times and allocation: release 1 alone, and releases that take turns.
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
OLD: Final = 85
NEW: Final = 183
Bundle = tuple[int, int, int]       # the bound of x, the target, the bound of z
Row = tuple[int, int]               # x + y, z
QUERIES: Final[tuple[Bundle, ...]] = ((1, 4, 1), (3, 9, 2), (3, 9, 2), (0, 1, 0), (0, 0, 0), (2, 14, 2), (4, 12, 3))
MIXED: Final[tuple[Bundle, ...]] = ((1, 4, 1), (2, 5, 1), (3, 9, 2), (3, 10, 2), (4, 9, 2))       # at least two rows each, some alike in both layouts
RELEASES: Final = {"1": "release 1", "2": "release 2", "3": "release 3", "s": "release 2, strict", "t": "release 3, strict"}
NOW: Final = {"1": OLD, "2": OLD, "3": NEW, "s": OLD, "t": NEW}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37i: {message}")


def compiled(directory: Path) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={directory}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=HERE / "ca37i", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"not compiled: {done.stdout[-3000:]}{done.stderr}")
    if any(path.stem in ("Releases", "Mixing", "Histories", "Stops") for path in directory.rglob("*.hs")):
        fail("proofs are compiled in")
    return directory / "Main"


def ran(binary: Path, release: str, line: str) -> list[str]:
    done = subprocess.run([str(binary)], input=f"{release}\n{line}\n", capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"{line[:200]!r} failed: {done.stderr[-300:]}")
    return done.stdout.splitlines()


# The account --------------------------------------------------------------------------------------------------------------------

def written(row: Row, code: int) -> str:
    s, z = row
    return {85: f"{s},{z}", 183: f"{z},{s}", 418: f"z={z},x+y={s}"}[code]


def read(text: str, code: int) -> Row:
    found = re.fullmatch({85: r"(?P<s>\d+),(?P<z>\d+)", 183: r"(?P<z>\d+),(?P<s>\d+)", 418: r"z=(?P<z>\d+),x\+y=(?P<s>\d+)"}[code], text)
    return (int(found["s"]), int(found["z"])) if found else fail(f"{text!r} isn't a row of layout {code}")


NAMES: Final = {85: "sum first", 183: "z first", 418: "z first, with names"}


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


def in_layout(line: str, code: int) -> str:
    rows, bar, end = line.partition("| ")
    return "".join(f"{written(read(row, 85), code)} " for row in rows.split()) + bar + end


def tag(text: str) -> int | None:
    return int(text.split(".")[2]) if text.startswith("0.1.") else None


def inside(text: str) -> str:
    return text.split(".", 3)[3] if tag(text) is not None else text


def expected(release: str, text: str) -> str | None:
    """Why this release gives no page for this text. None if it goes on."""
    layout = tag(text)
    if release == "1":
        return None if layout is None else "other format"
    if layout is None:
        return "no layout is stored with this text" if release == "t" else None
    return f"other layout: {NAMES[layout]}" if release in "st" and layout != NOW[release] else None


def plan(rng: random.Random, binary: Path) -> tuple[Bundle, list[str], list[str]]:
    query = rng.choice(QUERIES)
    pages = [f"p{rng.choice((0, 1, 1, 2))},{rng.choice((0, 60, 1000))}" for _ in range(rng.randint(2, 9))] + ["p99,1000000"]
    *whole, _ = ran(binary, "1", f"n l {words(query)} 0 {' '.join(pages)}")
    if not whole[-1].endswith("exhausted") or [read(row, OLD) for row in rows_in(whole)] != in_order(query, 0):
        fail(f"{query}: {rows_in(whole)}, and the account has {in_order(query, 0)}")
    return query, pages, whole


# 1 ------------------------------------------------------------------------------------------------------------------------------

def life(binary: Path, seed: int) -> Counter[str]:
    rng, count = random.Random(seed), Counter[str]()
    query, pages, whole = plan(rng, binary)
    print_ = int(ran(binary, "1", f"n l {words(query)} 0")[-1].split(".")[2])
    release = rng.choice("123st")
    kept = ran(binary, release, f"n {rng.choice('lc')} {words(query)} 0")
    text, layout, done, number, steps = kept.pop(), NOW[release], 0, 0, 1
    while done < len(pages):
        if inside(text) != text_of(print_, query, 0, number) or (tag(text) or OLD) != layout:
            fail(f"seed {seed}: the text {text}")
        before, release = release, rng.choice("123st")
        offered = text
        if release == "1" and rng.random() < 0.8:                          # the way back, with its check
            checked = ran(binary, "b", text)
            if checked != ([inside(text)] if layout == OLD else [f"other layout: {NAMES[layout]}"]):
                fail(f"seed {seed}: handed over {checked}")
            if layout != OLD:
                count["text held back from release 1"] += 1
                continue
            count["text handed over to release 1"] += tag(text) is not None
            offered = checked[0]
        upto = min(len(pages), done + rng.choice((0, 1, 1, 2)))
        short = number > 0 and rng.random() < 0.15
        got = ran(binary, release, " ".join([f"o {rng.choice('lc')} 90 - {words(query)} {offered} a{number - short}", *pages[done:upto]]))
        if why := expected(release, offered):
            if got != [why]:
                fail(f"seed {seed}: {release}: {got}; expected {why}")
            count[f"refused by {RELEASES[release]}: {why.split(':')[0]}"] += 1
            continue
        if short:
            if got != ["missing 1"] * (1 + upto - done) + ["no text"]:
                fail(f"seed {seed}: {got}")
            count["one call too few: no page and no text"] += 1
            continue
        text = got.pop()
        if got != ["there", *(in_layout(line, layout) for line in whole[done:upto])]:
            fail(f"seed {seed}: {release}: {got}")
        kept, done, steps = kept + got, upto, steps + 1
        number = number_in(whole[done - 1]) if done else 0
        count["went on"] += 1
        count["went on after a change of release"] += release != before
        count["went on in a release whose own layout is another one"] += NOW[release] != layout
    code = tag(text) or OLD                                               # the reader: the last text, the screen, and what release 1 writes
    if [read(row, code) for row in rows_in(kept)] != in_order(query, 0):
        fail(f"seed {seed}: {rows_in(kept)} in layout {code}")
    count["searches"] += 1
    count["most processes of one search"] = steps
    return count


# 2 ------------------------------------------------------------------------------------------------------------------------------

def stripped(binary: Path, seed: int) -> str:
    rng = random.Random(seed)
    query = rng.choice(MIXED)
    rows = in_order(query, 0)
    pages = ["p1,1000"] * (len(rows) + 1)
    whole = ran(binary, "1", f"n l {words(query)} 0 {' '.join(pages)}")[:-1]
    change = rng.randint(1, len(rows) - 1)
    *first, text = ran(binary, "3", f"n l {words(query)} 0 {' '.join(pages[:change])}")
    bare = ran(binary, "u", text)[0]
    *then, _ = ran(binary, "1", f"o l 90 - {words(query)} {bare} a{number_in(whole[change - 1])} {' '.join(pages[change:])}")
    if then != ["there", *whole[change:]]:
        fail(f"seed {seed}: release 1 noticed: {then}")
    screen = rows_in(first + then)
    were, new = rows[:len(rows_in(first))], rows[len(rows_in(first)):]
    reads_new, reads_old = [read(row, NEW) for row in screen] == rows, [read(row, OLD) for row in screen] == rows
    if (reads_new, reads_old) != (all(s == z for s, z in new), all(s == z for s, z in were)):
        fail(f"seed {seed}: {screen} for {rows}")
    if not were or not new:
        fail(f"seed {seed}: only one release wrote rows")
    return {(True, True): "both readers are", (True, False): "only the reader of release 3 is", (False, True): "only the reader of release 1 is",
            (False, False): "no reader is"}[reads_new, reads_old]


# 3 ------------------------------------------------------------------------------------------------------------------------------

def table(binary: Path) -> None:
    query: Bundle = (1, 4, 1)
    line, bare = ran(binary, "1", f"n l {words(query)} 0 p1,1000")
    number = number_in(line)
    kinds = {"no envelope": bare, "sum first": f"0.1.85.{bare}", "z first": f"0.1.183.{bare}", "unknown code": f"0.1.99.{bare}", "other version": f"0.2.85.{bare}"}
    rest = {"2,0 | 40 exhausted": "goes on, sum first", "0,2 | 40 exhausted": "goes on, z first"}
    print(" | ".join(("release", *kinds)))
    for release, name in RELEASES.items():
        cells = list[str]()
        for text in kinds.values():
            got = ran(binary, release, f"o l 90 - {words(query)} {text} a{number} p9,1000")
            cells.append(rest[got[1]] if got[0] == "there" else f"refused: {got[0]}")
        print(" | ".join((name, *cells)))
    print(" | ".join(("text for release 1, checked", *("given" if (given := ran(binary, "b", text)[0]) == bare else f"held: {given}" for text in kinds.values()))))
    print(" | ".join(("text for release 1, stripped", *("given" if ran(binary, "u", text)[0] == bare else "as it was" for text in kinds.values()))))


def check(binary: Path) -> None:
    with ThreadPoolExecutor(4) as pool:
        counts = list(pool.map(lambda seed: life(binary, seed), range(400)))
        controls = Counter(pool.map(lambda seed: stripped(binary, seed), range(1000, 1200)))
    most = max(c.pop("most processes of one search") for c in counts)
    count = sum(counts, Counter[str]())
    print(f"{count.pop('searches')} searches, up to {most} processes in one, without those that gave no page. The reader gets the rows, in order, of the account")
    for what, n in sorted(count.items()):
        print(f"  {what}: {n}")
    print(f"{sum(controls.values())} searches of release 3 whose text was stripped for release 1. Nothing was refused, and who reads the right rows is what CA37I.Mixing says")
    for what, n in sorted(controls.items()):
        print(f"  {what}: {n}")
    table(binary)


# 4 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(binary: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query: Bundle = (20, 60, 20)
    line, end = ran(binary, "1", f"n l {words(query)} 0 p9999,9999999")
    number, print_, stops = number_in(line), int(end.split(".")[2]), 8
    part = -(-number // (stops + 1))
    ways = {"release 1 only": "1" * 9, "releases 1, 2 and 3 in turn, with the check": "123" * 3}
    loads = dict[str, list[tuple[str, str]]]()
    for way, turns in ways.items():
        steps = [(turns[0], f"n l {words(query)} 0 p9999,{part}")]
        for i in range(1, stops + 1):
            bare = text_of(print_, query, 0, i * part)
            text = bare if turns[i - 1] == "1" else f"0.1.85.{bare}"
            if turns[i] == "1" and text != bare:
                steps.append(("b", text))
                text = bare
            steps.append((turns[i], f"o l 90 - {words(query)} {text} a{i * part} p9999,{part}"))
        loads[way] = steps
        if rows_in([x for release, request in steps for x in ran(binary, release, request)]) != rows_in([line]):
            fail(f"{way}: other rows")
    times: dict[str, list[float]] = {way: [] for way in ways}
    raw = list[tuple[str, int, str]]()
    for round_ in range(ROUNDS + 1):
        for way in [*ways][:: 1 if round_ % 2 else -1]:
            began = time.perf_counter()
            for release, request in loads[way]:
                ran(binary, release, request)
            took = 1000 * (time.perf_counter() - began)
            raw.append((way, round_, f"{took:.2f}"))
            if round_:
                times[way].append(took)
    lines = ["8 stops | processes | ms of all processes: median (range) | allocated MB, all | largest live MB in one"]
    for way, steps in loads.items():
        live, allocated = 0, 0
        for release, request in steps:
            done = subprocess.run([str(binary), "+RTS", "-S", "-A64k", "-G1", "-F0.1", "-RTS"], input=f"{release}\n{request}\n", capture_output=True, text=True, timeout=600)
            live = max([live, *(int(m) for m in re.findall(r"^\s*\d+\s+\d+\s+(\d+)\s+\d", done.stderr, re.M))])
            found = re.search(r"([\d,]+) bytes allocated", done.stderr)
            if done.returncode != 0 or found is None:
                fail("no count of the allocation")
            allocated += int(found[1].replace(",", ""))
        t = times[way]
        lines.append(f"{way} | {len(steps)} | {statistics.median(t):.0f} ({min(t):.0f}-{max(t):.0f}) | {allocated / 1e6:.1f} | {live / 1e6:.2f}")
    lines += ["", "Agda's own GHC flags and -rtsopts. Seven rounds after a warm-up, in turn; limit 600 s for a process, none stopped. Live data: the largest at a collection in one more run with -A64k -G1 -F0.1, so after every 64 kB up to the end"]
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("way", "round (0 is the warm-up)", "ms of all processes"))
        writer.writerows(raw)
    (target / "times.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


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
