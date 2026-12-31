#!/usr/bin/env python3
"""Step CA36T, compiled (doc/reports/REPORT-CA36T.md). Run by hand; CI checks the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36t/run.py check'               # parts 1 and 2
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36t/run.py measure DIRECTORY'   # part 3: raw.csv and times.txt

Five programs are compiled from changed copies of the sources, so a changed program is a program of its own and not a setting.
1. Searches with many stops. Each part goes to a process of a program chosen at random. Each reply is that of an account written
   here: a page in the layout of the text, or a refusal without a page. Then the text that the user still has goes to the original
   program or to another one. At the end a reader with the last text and the screen gets the rows, in order, of an account of the search.
   Some searches begin with the landed client and move to the envelope after any number of stops.
2. The same with landed clients, one of which was changed. Here nobody refuses, and it is counted how many screens are wrong.
3. Times and allocation, landed and with the envelope, for 0 and 8 stops.
Needs `agda` of the study's pin on the PATH, and works on copies.
"""
import csv
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
SYMBOLS: Final = "0123456789."
Bundle = tuple[int, int, int]       # the bound of x, the target, the bound of z
Row = tuple[int, int]               # x + y, z
QUERIES: Final[tuple[Bundle, ...]] = ((2, 7, 2), (1, 4, 1), (0, 1, 0), (0, 0, 0), (2, 14, 2), (4, 12, 3), (12, 25, 6))


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36t: {message}")


# The programs -------------------------------------------------------------------------------------------------------------------

STRICT: Final = "strict-policy = record { now = sum-first in-notation bare ; if-other = refuse-other"
SOURCE: Final = "clients/CA19F/Queries.agda"
PROGRAM: Final = "clients/CA36I/Program.agda"


@dataclass(frozen=True)
class Copy:
    what: str
    edit: tuple[str, str, str] | None      # a file, the old words and the new ones
    now: int                               # the layout in which it writes
    keeps: bool


COPIES: Final = {
    "original": Copy("the original program", None, 85, False),
    "swapped": Copy("fields swapped, refuses other layouts", (PROGRAM, STRICT, "strict-policy = record { now = z-first in-notation bare ; if-other = refuse-other"), 183, False),
    "keeping": Copy("names added and fields swapped, keeps the layout of a text", (PROGRAM, STRICT, "strict-policy = record { now = z-first in-notation named ; if-other = keep-theirs"), 418, True),
    "search": Copy("another search: y at most b", (SOURCE, "bundle b t c = bind x ⇐ upTo b inn (bind y ⇐ upTo x inn", "bundle b t c = bind x ⇐ upTo b inn (bind y ⇐ fresh (upTo b) inn"), 85, False),
    "landed": Copy("the landed client with its fields swapped", ("clients/CA35I/Program.agda", "parts = pair", "parts = λ { (n , m) → pair (m , n) }"), 0, False)}


def ran(binary: Path, variant: str, line: str) -> list[str]:
    done = subprocess.run([str(binary)], input=f"{variant}\n{line}\n", capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"{line[:200]!r} failed: {done.stderr[-300:]}")
    return done.stdout.splitlines()


def compiled(name: str, root: Path) -> Path:
    for part in ("src", "clients", "ca36t"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("__pycache__"))
    if (HERE / "_build").exists():
        shutil.copytree(HERE / "_build", root / "_build")
    shutil.copy(HERE / "cleap-agda.agda-lib", root)
    if edit := COPIES[name].edit:
        path = root / edit[0]
        if path.read_text().count(edit[1]) != 1:
            fail(f"{name}: {edit[0]} has changed, so this test has to change too")
        path.write_text(path.read_text().replace(edit[1], edit[2]))
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "ca36t", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"{name} isn't compiled: {done.stdout[-3000:]}{done.stderr}")
    if list((root / "out").rglob("CA36T/*.hs")) or list((root / "out").rglob("CA36J/*.hs")):
        fail("proofs are compiled in")
    return root / "out" / "Main"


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


# 1 and 2 -----------------------------------------------------------------------------------------------------------------------

def plan(rng: random.Random, original: Path) -> tuple[Bundle, int, list[str], list[str], str]:
    query, first = rng.choice(QUERIES), rng.choice((0, 3, 1000))
    pages = [f"p{rng.choice((0, 1, 2, 9))},{rng.choice((0, 7, 60, 1000))}" for _ in range(rng.randint(2, 20))] + ["p99,1000000"]
    *whole, end = ran(original, "l", f"n l {words(query)} {first} {' '.join(pages)}")
    if not whole[-1].endswith("exhausted") or [read(row, 85) for row in rows_in(whole)] != in_order(query, first):
        fail(f"{query} from {first}: {rows_in(whole)}, and the account has {in_order(query, first)}")
    return query, first, pages, whole, end


def history(binaries: dict[str, Path], seed: int) -> Counter[str]:
    rng, count = random.Random(seed), Counter[str]()
    original = binaries["original"]
    query, first, pages, whole, end = plan(rng, original)
    print_ = int(end.split(".")[2])
    before = rng.choice((0, 0, 1, 2, 5))                                 # parts of the landed client, before the envelope
    name = "landed client" if before else rng.choice(("original", "swapped", "keeping"))
    layout = 85 if before else COPIES[name].now
    done = rng.randint(0, 2)
    kept = ran(original if before else binaries[name], "l" if before else "e", f"n {rng.choice('lc')} {words(query)} {first} {' '.join(pages[:done])}".rstrip())
    text, writers, steps = kept.pop(), {name}, 1
    count["begun by the landed client" if before else f"begun: {name}"] += 1
    while done < len(pages):
        number = number_in(whole[done - 1]) if done else 0
        if text != ("" if before else f"0.1.{layout}.") + text_of(print_, query, first, number):
            fail(f"seed {seed}: the text {text}")
        upto = min(len(pages), done + rng.choice((0, 1, 1, 2, 4)))
        request = " ".join([f"o {rng.choice('lc')} 90 - {words(query)} {text} a{number}", *pages[done:upto]])
        if before > 1:
            before -= 1
            name, got, refusal = "landed client", ran(original, "l", request), None
        elif before:
            before = 0                                                    # the program that answers for old texts: 85
            name, got, refusal = "mover", ran(original, "t", request), None
            count["moved to the envelope"] += 1
        else:
            name = rng.choice(("original", "swapped", "keeping", "search"))
            refusal = f"other layout: {NAMES[layout]}" if name != "keeping" and COPIES[name].now != layout else "other program" if name == "search" else None
            got = ran(binaries[name], "e", request)
        if refusal:
            if got != [refusal]:
                fail(f"seed {seed}: {name}: {got}; expected {refusal}")
            count[f"refused by {name}: {refusal.split(':')[0]}"] += 1
            continue
        text = got.pop()
        if got != ["there", *(in_layout(line, layout) for line in whole[done:upto])]:
            fail(f"seed {seed}: {name}: {got}")
        kept, done, steps = kept + got, upto, steps + 1
        writers.add(name)
        count["went on"] += 1
        count["went on in a program with another layout"] += name in COPIES and COPIES[name].now != layout
    code = int(text.split(".")[2]) if text.startswith("0.1.") else 85     # the reader: the last text and the screen
    if [read(row, code) for row in rows_in(kept)] != in_order(query, first) or not kept[-1].endswith("exhausted"):
        fail(f"seed {seed}: {rows_in(kept)} in layout {code}")
    count["searches"] += 1
    count["searches written by several programs"] += len(writers) > 1
    count["most processes of one search"] = steps
    return count


def landed(binaries: dict[str, Path], seed: int) -> tuple[bool, bool]:
    """Whether a changed landed client wrote a row, and whether the screen is wrong for a reader of the first notation."""
    rng = random.Random(seed)
    query, first, pages, whole, _ = plan(rng, binaries["original"])
    kept, text, changed, differs = list[str](), ran(binaries["original"], "l", f"n l {words(query)} {first}")[-1], False, False
    for done, page in enumerate(pages):
        name = rng.choice(("original", "original", "landed"))
        _, line, text = ran(binaries[name], "l", f"o l 90 - {words(query)} {text} a{number_in(whole[done - 1]) if done else 0} {page}")
        kept.append(line)
        if name == "landed":
            changed |= bool(rows_in([line]))
            differs |= any(s != z for s, z in (read(row, 85) for row in rows_in([line])))
    if (wrong := rows_in(kept) != rows_in(whole)) != differs:
        fail(f"seed {seed}: {rows_in(kept)} isn't wrong exactly where a row with two different fields was swapped")
    return changed, wrong


def check(binaries: dict[str, Path]) -> None:
    with ThreadPoolExecutor(4) as pool:
        counts = list(pool.map(lambda seed: history(binaries, seed), range(300)))
        controls = list(pool.map(lambda seed: landed(binaries, seed), range(1000, 1100)))
    most = max(c.pop("most processes of one search") for c in counts)
    count = sum(counts, Counter[str]())
    print(f"{count.pop('searches')} searches, up to {most} processes in one, without those that refused. The reader of the last text gets the rows, in order, of the account")
    for what, n in sorted(count.items()):
        print(f"  {what}: {n}")
    print(f"landed clients, one of them changed: {len(controls)} searches, a changed client wrote rows in {sum(c for c, _ in controls)}, and {sum(w for _, w in controls)} screens are wrong. Nothing was refused")


# 3 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(binary: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query: Bundle = (20, 60, 20)
    line, end = ran(binary, "l", f"n l {words(query)} 0 p9999,9999999")
    number, print_ = number_in(line), int(end.split(".")[2])
    loads = dict[tuple[int, str], list[str]]()
    for stops in (0, 8):
        part = -(-number // (stops + 1))
        for way, front in (("l", ""), ("e", "0.1.85.")):
            loads[stops, way] = [f"n l {words(query)} 0 p9999,{part}", *(f"o l 90 - {words(query)} {front}{text_of(print_, query, 0, i * part)} a{i * part} p9999,{part}" for i in range(1, stops + 1))]
            if rows_in([x for request in loads[stops, way] for x in ran(binary, way, request)]) != rows_in([line]):
                fail(f"{stops} stops: other rows")
    names = {"l": "landed", "e": "envelope"}
    times: dict[tuple[int, str], list[float]] = {load: [] for load in loads}
    raw = list[tuple[int, str, int, str]]()
    for round_ in range(ROUNDS + 1):
        at = round_ % len(loads)
        for load in [*loads][at:] + [*loads][:at]:
            began = time.perf_counter()
            for request in loads[load]:
                ran(binary, load[1], request)
            took = 1000 * (time.perf_counter() - began)
            raw.append((load[0], names[load[1]], round_, f"{took:.2f}"))
            if round_:
                times[load].append(took)
    table = ["stops | way | ms of all processes: median (range) | allocated MB, all | largest live MB in one"]
    for (stops, way), requests in loads.items():
        live, allocated = 0, 0
        for request in requests:
            done = subprocess.run([str(binary), "+RTS", "-S", "-A64k", "-G1", "-F0.1", "-RTS"], input=f"{way}\n{request}\n", capture_output=True, text=True, timeout=600)
            live = max([live, *(int(m) for m in re.findall(r"^\s*\d+\s+\d+\s+(\d+)\s+\d", done.stderr, re.M))])
            found = re.search(r"([\d,]+) bytes allocated", done.stderr)
            if done.returncode != 0 or found is None:
                fail("no count of the allocation")
            allocated += int(found[1].replace(",", ""))
        t = times[stops, way]
        table.append(f"{stops} | {names[way]} | {statistics.median(t):.0f} ({min(t):.0f}-{max(t):.0f}) | {allocated / 1e6:.1f} | {live / 1e6:.2f}")
    table += ["", "Agda's own GHC flags and -rtsopts. Seven rounds after a warm-up, in turn; limit 600 s for a process, none stopped. Live data: the largest at a collection in one more run with -A64k -G1 -F0.1, so after every 64 kB up to the end"]
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("stops", "way", "round (0 is the warm-up)", "ms of all processes"))
        writer.writerows(raw)
    (target / "times.txt").write_text("\n".join(table) + "\n")
    print("\n".join(table))


# -------------------------------------------------------------------------------------------------------------------------------

def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as directory:
        if sys.argv[1] == "measure":
            measure(compiled("original", Path(directory) / "original"), Path(sys.argv[2]))
            return
        with ThreadPoolExecutor(3) as pool:
            binaries = dict(zip(COPIES, pool.map(lambda name: compiled(name, Path(directory) / name), COPIES), strict=True))
        for copy in COPIES.values():
            print(f"compiled: {copy.what}")
        check(binaries)


if __name__ == "__main__":
    main()
