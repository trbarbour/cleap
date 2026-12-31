#!/usr/bin/env python3
"""Step CA37J, compiled (doc/reports/REPORT-CA37J.md). Run by hand; CI checks the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca37j/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca37j/run.py measure DIRECTORY'   # part 4: raw.csv and times.txt

1. Owners that get commands at random, good ones and bad ones. Each reply is that of an account written here, and all rows in the output
   are the rows, in order, of an account of the search that knows only the bounds.
2. Each mistake that a user can make by hand, once with the landed client and once with the owner.
3. For each query, whether two texts with the same number stand after the same rows. This is tested, and not proved.
4. Times and allocation: the owner, texts by hand in one process and in one each, and a search that never stops.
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
QUERIES: Final[tuple[Bundle, ...]] = ((1, 4, 1), (2, 5, 1), (3, 9, 2), (3, 10, 2), (0, 1, 0), (0, 0, 0), (4, 12, 3))


def fail(message: str) -> NoReturn:
    sys.exit(f"ca37j: {message}")


def compiled(directory: Path) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={directory}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=HERE / "ca37j", capture_output=True, text=True)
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

def day(binary: Path, seed: int) -> tuple[Counter[str], dict[tuple[Bundle, int, int], list[str]]]:
    rng, count = random.Random(seed), Counter[str]()
    query, first = rng.choice(QUERIES), rng.choice((0, 0, 3))
    print_ = print_of(binary, query)
    pages = [f"p{rng.choice((0, 1, 1, 2))},{rng.choice((0, 7, 60, 1000))}" for _ in range(rng.randint(3, 12))] + ["p99,1000000"]
    *whole, _ = ran(binary, "l", f"n l {words(query)} {first} {' '.join(pages)}")
    if not whole[-1].endswith("exhausted") or [read(row) for row in rows_in(whole)] != in_order(query, first):
        fail(f"{query} from {first}: {rows_in(whole)}, and the account has {in_order(query, first)}")
    commands, expected, done, number, begun = [f"{words(query)} {first}"], list[str](), 0, 0, False
    texts = list[str]()
    stands = {(query, first, 0): list[str]()}
    while done < len(pages):
        upto = min(len(pages), done + rng.choice((0, 1, 1, 2)))
        kind = rng.choice(("good", "good", "named", "older", "few", "long", "foreign")) if begun else rng.choice(("good", "named"))
        store, wanted = rng.choice("lc"), pages[done:upto]
        latest = text_of(print_, query, first, number)
        older = [text for text in texts if text != latest]
        if not begun and kind == "named":
            commands.append(" ".join([f"{store} 90 - {latest}", *wanted]))
            expected.append("not the latest text")
            count["a text named before there is one"] += 1
            continue
        if kind == "few" and number > 0:
            commands.append(" ".join([f"{store} 90 {rng.randint(0, number - 1)} -", *wanted]))
            missing = number - int(commands[-1].split()[2])
            expected += [f"missing {missing}"] * (1 + len(wanted)) + ["no text"]
            count["too few calls"] += 1
            continue
        if kind == "long":
            commands.append(" ".join([f"{store} {len(latest) - 1} - -", *wanted]))
            expected.append("too long")
            count["a limit that the text doesn't fit"] += 1
            continue
        if kind == "older" and older or kind == "foreign":
            commands.append(" ".join([f"{store} 90 - {rng.choice(older) if kind == 'older' else text_of(print_, (9, 9, 9), first, number)}", *wanted]))
            expected.append("not the latest text")
            count["an older valid text" if kind == "older" else "a text of another query"] += 1
            continue
        commands.append(" ".join([f"{store} 90 - {latest if kind == 'named' else '-'}", *wanted]))
        expected += (["there"] if begun else []) + whole[done:upto]
        count["went on"] += 1
        count["  with no page"] += begun and not wanted
        before, number, done, begun = number, number_in(whole[upto - 1]) if upto else 0, upto, True
        count["  with pages and the same number again"] += bool(wanted) and before == number
        texts.append(text_of(print_, query, first, number))
        expected.append(texts[-1])
        stands[query, first, number] = rows_in(whole[:done])
    got = ran(binary, "o", *commands)
    if got != expected:
        at = next(i for i, (a, b) in enumerate(zip([*got, "?"], [*expected, "?"])) if a != b)
        fail(f"seed {seed}: {got[at:at + 3]}; expected {expected[at:at + 3]}")
    if [read(row) for row in rows_in(got)] != in_order(query, first):
        fail(f"seed {seed}: {rows_in(got)}")
    count["owners"] += 1
    return count, stands


# 2 ------------------------------------------------------------------------------------------------------------------------------

def mistakes(binary: Path) -> None:
    query: Bundle = (1, 4, 1)
    print_ = print_of(binary, query)
    t10, t20, t40 = (text_of(print_, query, 0, number) for number in (10, 20, 40))
    begin = [f"{words(query)} 0", "l 90 - - p9,10", "l 90 - - p1,1000"]                       # then the owner holds the text of 20, and 0,1 was shown
    opened = len(ran(binary, "o", *begin))
    cases = {
        "a repeated request, since the reply was lost": (t10, 10, "p1,1000", "0,1 0,1"),
        "an older valid text": (t10, 10, "p9,1000", "0,1 0,1 2,0"),
        "the text of a page that nobody saw": (t40, 40, "p9,1000", "0,1"),
        "a call too few": (t20, 19, "p9,1000", "0,1"),
        "the text of another query": (text_of(print_, (1, 4, 2), 0, 20), 20, "p9,1000", "0,1"),
        "one wrong symbol": (t20.replace(".20.", ".30."), 30, "p9,1000", "0,1"),
        "the latest text": (t20, 20, "p9,1000", "0,1 2,0")}
    print("mistake | landed client, texts by hand | screen | owner, if the text is named | owner, if no text is named")
    for what, (text, calls, page, screen) in cases.items():
        hand = ran(binary, "l", f"o l 90 - {words(query)} {text} a{calls} {page}")
        seen = " ".join(["0,1", *rows_in(hand)])
        if seen != screen:
            fail(f"{what}: {seen}")
        given = str(calls) if calls == 19 else "-"
        named, unnamed = (ran(binary, "o", *begin, f"l 90 {given} {belief} {page}")[opened:] for belief in (text, "-"))
        def told(lines: list[str]) -> str:
            return f"goes on: {' '.join(rows_in(lines)) or 'no rows'}" if lines[0] == "there" else lines[0]
        print(" | ".join((what, told(hand), seen, told(named), told(unnamed))))


def check(binary: Path) -> None:
    with ThreadPoolExecutor(4) as pool:
        days = list(pool.map(lambda seed: day(binary, seed), range(400)))
    count = sum((c for c, _ in days), Counter[str]())
    print(f"{count.pop('owners')} owners, each reply as in the account. All rows in the output are the rows of the search, in order")
    for what, n in count.items():
        print(f"  {what}: {n}")
    stands = dict[tuple[Bundle, int, int], list[str]]()
    for _, more in days:
        for place, rows in more.items():
            if stands.setdefault(place, rows) != rows:
                fail(f"{place}: {rows} and {stands[place]}")
    print(f"{sum(len(more) for _, more in days)} texts with {len(stands)} places: texts with one number stand after the same rows")
    mistakes(binary)


# 4 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(binary: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query: Bundle = (20, 60, 20)
    line, _ = ran(binary, "l", f"n l {words(query)} 0 p9999,9999999")
    number, print_, stops = number_in(line), print_of(binary, query), 8
    part = -(-number // (stops + 1))
    by_hand = [f"n l {words(query)} 0 p9999,{part}", *(f"o l 90 - {words(query)} {text_of(print_, query, 0, i * part)} a{i * part} p9999,{part}" for i in range(1, stops + 1))]
    Processes = list[tuple[str, list[str]]]
    loads: dict[str, Processes] = {
        "owner, one process": [("o", [f"{words(query)} 0", *[f"l 90 - - p9999,{part}"] * (stops + 1)])],
        "by hand, one process": [("l", by_hand)],
        "by hand, nine processes": [("l", [request]) for request in by_hand],
        "never stopped": [("l", [f"n l {words(query)} 0" + f" p9999,{part}" * (stops + 1)])]}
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
