#!/usr/bin/env python3
"""Step CA36J, compiled (doc/reports/REPORT-CA36J.md). Run by hand; CI checks the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca36j/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca36j/run.py measure DIRECTORY'   # part 4: raw.csv and times.txt

The program is CA35I's landed client.
1. Searches stopped many times, each part in a process of its own: with pages that a quota cuts, empty pages, no page, calls in
   parts, both stores. Between two parts there are processes that must fail: one call too few, a malformed text, another query.
   Lines, numbers and texts are those of a search that never stopped, and the texts are also written by an account in this file.
   Rows and their order are also compared with an account of the search by rounds, which knows only the bounds.
2. Stopped after every single transition.
3. A user who opens an older text gets rows twice. The premise excludes this, and here it is shown that it happens.
4. Times, allocation and live data for 0 to 32 stops in equal parts.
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
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
SYMBOLS: Final = "0123456789."
Bundle = tuple[int, int, int]       # the bound of x, the target, the bound of z


def fail(message: str) -> NoReturn:
    sys.exit(f"ca36j: {message}")


def ran(program: Path, line: str) -> list[str]:
    done = subprocess.run([str(program)], input=f"{line}\n", capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"{line[:200]!r} failed: {done.stderr[-300:]}")
    return done.stdout.splitlines()


# The account --------------------------------------------------------------------------------------------------------------------

def residue(text: str) -> int:
    value = 0
    for symbol in text:
        value = 11 * value + SYMBOLS.index(symbol)
    return value % 97


def text_of(print_: int, query: Bundle, first: int, number: int) -> str:
    body = "".join(f"{n}." for n in [1, 1, print_, *query, first, number])
    return body + next(f"{c}." for c in range(1000) if residue(f"{body}{c}.") == 1)


def in_order(query: Bundle, first: int) -> list[str]:
    """The rows as a search by rounds finds them. A draw up to n offers n, or else a draw up to n - 1, so v takes n - v + 1 choices, and
    0 takes n. The first round goes depth first through all paths with at most `first` choices, and each later one allows one more."""
    b, t, c = query

    def choices(bound: int, value: int) -> int:
        return min(bound, bound - value + 1)
    found = [(max(0, choices(b, x) + choices(x, y) + choices(c, z) - first), f"{x + y},{z}")
             for x in range(b, -1, -1) for y in range(x, -1, -1) for z in range(c, -1, -1) if x + 2 * y + 1 + 3 * z == t]
    return [row for _, row in sorted(found, key=lambda pair: pair[0])]


def words(query: Bundle) -> str:
    return " ".join(map(str, query))


def number_in(line: str) -> int:
    return int(line.split("| ")[1].split()[0])


def rows_in(lines: list[str]) -> list[str]:
    return [row for line in lines if "|" in line for row in line.split("|")[0].split()]


def countdown(calls: list[int], number: int) -> list[str]:
    out = []
    for call in calls:
        number = max(0, number - call)
        out.append(f"missing {number}" if number else "there")
    return out


# 1 ------------------------------------------------------------------------------------------------------------------------------

def history(program: Path, seed: int) -> Counter[str]:
    rng, count = random.Random(seed), Counter[str]()
    query: Bundle = rng.choice(((2, 7, 2), (1, 4, 1), (0, 1, 0), (0, 0, 0), (2, 14, 2), (4, 12, 3), (12, 25, 6)))
    first = rng.choice((0, 3, 1000))
    pages = [f"p{rng.choice((0, 1, 2, 9))},{rng.choice((0, 1, 7, 60, 1000))}" for _ in range(rng.randint(1, 30))] + ["p99,1000000"] * rng.choice((1, 2))
    *whole, end = ran(program, f"n l {words(query)} {first} {' '.join(pages)}")
    print_ = int(end.split(".")[2])
    if not whole[-1].endswith("exhausted") or rows_in(whole) != in_order(query, first):
        fail(f"{query} from {first}: {rows_in(whole)}, and the account has {in_order(query, first)}")
    done = rng.randint(0, 2)
    kept = ran(program, f"n {rng.choice('lc')} {words(query)} {first} {' '.join(pages[:done])}".rstrip())
    text = kept.pop()
    if kept != whole[:done]:
        fail(f"seed {seed}: the first process showed {kept}")
    while done < len(pages):
        number = number_in(whole[done - 1]) if done else 0
        if text != text_of(print_, query, first, number):
            fail(f"seed {seed}: the text {text}, and the account has {text_of(print_, query, first, number)}")
        opening = f"o {rng.choice('lc')} 90 -"
        for _ in range(rng.choice((0, 0, 1))):                      # processes that fail, with the same text
            match rng.choice(("short", "malformed", "query")):
                case "short" if number:
                    got, want = ran(program, f"{opening} {words(query)} {text} a{number - 1} {pages[done]}"), ["missing 1", "missing 1", "no text"]
                case "malformed":
                    got, want = ran(program, f"{opening} {words(query)} {rng.choice((text[:-1], '0' + text, text.replace('.', '..', 1)))} a{number} {pages[done]}"), ["malformed"]
                case _:
                    got, want = ran(program, f"{opening} {query[0] + 1} {query[1]} {query[2]} {text} a{number} {pages[done]}"), ["other query"]
            if got != want:
                fail(f"seed {seed}: {got}; expected {want}")
            count[f"failed: {want[0]}"] += 1
        upto = min(len(pages), done + rng.choice((0, 1, 1, 1, 2, 5)))
        calls = rng.choice(([number], [number // 2, number], [0, number // 3, number]))
        got = ran(program, " ".join([opening, words(query), text, *(f"a{call}" for call in calls), *pages[done:upto]]))
        text = got.pop()
        if got != countdown(calls, number) + whole[done:upto]:
            fail(f"seed {seed}: {got} after {number}")
        kept += got
        count["reopened"] += 1
        count["reopened without a page"] += upto == done
        count["reopened after a cut page without a row"] += bool(done and whole[done - 1].startswith("| ") and whole[done - 1].endswith("cut"))
        count["reopened with no new transition"] += upto > done and number_in(whole[upto - 1]) == number
        done = upto
    if [line for line in kept if "|" in line] != whole or text != end or rows_in(kept) != rows_in(whole):
        fail(f"seed {seed}: all lines together differ")
    count["searches"] += 1
    return count


def many(program: Path) -> None:
    with ThreadPoolExecutor(4) as pool:
        counts = list(pool.map(lambda seed: history(program, seed), range(200)))
    count = sum(counts, Counter[str]())
    print(f"{count.pop('searches')} searches in many processes: all lines, numbers and texts are those of the search that never stopped, and all rows, in order, those of the account")
    print(f"  most stops in one search: {max(c['reopened'] for c in counts)}")
    for what, n in sorted(count.items()):
        print(f"  {what}: {n}")


# 2 and 3 ------------------------------------------------------------------------------------------------------------------------

def each_transition(program: Path) -> None:
    for query in ((1, 4, 1), (2, 7, 2)):
        whole = ran(program, f"n l {words(query)} 0 p9,9999")
        text, kept, number, processes = ran(program, f"n l {words(query)} 0")[-1], list[str](), 0, 1
        while not kept or not kept[-1].endswith("exhausted"):
            _, line, text = ran(program, f"o l 90 - {words(query)} {text} a{number} p9,1")
            kept, number, processes = [*kept, line], number_in(line), processes + 1
        if rows_in(kept) != rows_in(whole) or text != whole[-1] or number != number_in(whole[0]):
            fail(f"{query} stopped after each transition: {rows_in(kept)}")
        print(f"stopped after each transition, {words(query)}: {processes} processes, {number} transitions, the rows and the last text of the search that never stopped")


def older_text(program: Path) -> None:
    _, text = ran(program, "n l 1 4 1 0 p9,10")
    _, second, _ = ran(program, f"o l 90 - 1 4 1 {text} a10 p1,99")
    _, third, _ = ran(program, f"o l 90 - 1 4 1 {text} a20 p9,99")
    if rows_in([second, third]) != ["0,1", "0,1", "2,0"]:
        fail(f"an older text: {second}, {third}")
    print("the first text opened twice: rows 0,1 and then 0,1 2,0. So 0,1 is there twice, and no process can notice it")


# 4 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query: Bundle = (20, 60, 20)
    line, end = ran(program, f"n l {words(query)} 0 p9999,9999999")
    number, print_ = number_in(line), int(end.split(".")[2])
    loads, transitions = dict[int, list[str]](), dict[int, int]()
    for stops in (0, 1, 2, 4, 8, 16, 32):
        part = -(-number // (stops + 1))
        places = [min(number, i * part) for i in range(stops + 1)]
        loads[stops] = [f"n l {words(query)} 0 p9999,{part}", *(f"o l 90 - {words(query)} {text_of(print_, query, 0, at)} a{at} p9999,{part}" for at in places[1:])]
        transitions[stops] = sum(min(number, at + part) for at in places)
        replies = [ran(program, request) for request in loads[stops]]
        if rows_in([x for reply in replies for x in reply]) != rows_in([line]) or number_in(replies[-1][-2]) != number:
            fail(f"{stops} stops: other rows")
    times: dict[int, list[float]] = {stops: [] for stops in loads}
    raw = list[tuple[int, int, str]]()
    for round_ in range(ROUNDS + 1):
        at = round_ % len(loads)
        for stops in [*loads][at:] + [*loads][:at]:
            began = time.perf_counter()
            for request in loads[stops]:
                ran(program, request)
            took = 1000 * (time.perf_counter() - began)
            raw.append((stops, round_, f"{took:.2f}"))
            if round_:
                times[stops].append(took)
    table = ["stops | transitions of all processes | ms of all processes: median (range) | allocated MB, all | largest live MB in one"]
    for stops, requests in loads.items():
        live, allocated = 0, 0
        for request in requests:
            done = subprocess.run([str(program), "+RTS", "-S", "-A64k", "-G1", "-F0.1", "-RTS"], input=f"{request}\n", capture_output=True, text=True, timeout=600)
            live = max([live, *(int(m) for m in re.findall(r"^\s*\d+\s+\d+\s+(\d+)\s+\d", done.stderr, re.M))])
            found = re.search(r"([\d,]+) bytes allocated", done.stderr)
            if done.returncode != 0 or found is None:
                fail("no count of the allocation")
            allocated += int(found[1].replace(",", ""))
        t = times[stops]
        table.append(f"{stops} | {transitions[stops]} | {statistics.median(t):.0f} ({min(t):.0f}-{max(t):.0f}) | {allocated / 1e6:.0f} | {live / 1e6:.2f}")
    table += ["", "Agda's own GHC flags and -rtsopts. Seven rounds after a warm-up, in turn; limit 600 s for a process, none stopped. Live data: the largest at a collection in one more run with -A64k -G1 -F0.1, so after every 64 kB up to the end"]
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("stops", "round (0 is the warm-up)", "ms of all processes"))
        writer.writerows(raw)
    (target / "times.txt").write_text("\n".join(table) + "\n")
    print("\n".join(table))


# -------------------------------------------------------------------------------------------------------------------------------

def compiled(root: Path) -> Path:
    for part in ("src", "clients", "ca36j"):
        shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("__pycache__"))
    if (HERE / "_build").exists():
        shutil.copytree(HERE / "_build", root / "_build")
    shutil.copy(HERE / "cleap-agda.agda-lib", root)
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "ca36j", capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the program isn't compiled: {done.stdout[-3000:]}{done.stderr}")
    if proofs := [path.name for path in (root / "out").rglob("*.hs") if "CA36J" in str(path) or path.stem in ("Whole", "RepliesRight", "OpeningRight", "HeaderRight")]:
        fail(f"proofs are compiled in: {proofs}")
    return root / "out" / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        program = compiled(Path(name) / "copy")
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        many(program)
        each_transition(program)
        older_text(program)


if __name__ == "__main__":
    main()
