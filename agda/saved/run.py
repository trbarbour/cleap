#!/usr/bin/env python3
"""Saved searches, compiled (doc/trace/SAVED.md). Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/saved/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/saved/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

1. A search is stopped after each of its pages, and its text goes to another process. What that shows is what the search that never
   stopped shows, on both stores and however the check is divided. The answers of all pages are those that arithmetic gives.
2. The text and the verdicts are those of a second implementation, written here: for texts damaged in every single way, for texts with
   other numbers and a right check number, and for limits on the length and on the first limit.
3. No proof is compiled into the client.
4. The print, taken by Agda on a copy with one change at a time: what changes a program or the numbers of its queries changes it, and
   what doesn't, doesn't.
5. The time to judge a text, beside the time to make its transitions again. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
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
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
SYMBOLS: Final = "0123456789."
Coins = tuple[int, int, int, int]        # 1 for `payment` or 2 for `redrawn`, the target, ones and twos at most


def fail(message: str) -> NoReturn:
    sys.exit(f"saved: {message}")


def ran(program: Path, lines: list[str], options: tuple[str, ...] = ()) -> str:
    done = subprocess.run([str(program), *(("+RTS", *options, "-RTS") if options else ())], input="".join(f"{line}\n" for line in lines), capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        fail(f"{lines[0][:200]!r} failed: {done.stderr[-300:]}")
    return done.stdout


# The second implementation -------------------------------------------------------------------------------------------------------

def residue(text: str) -> int:
    value = 0
    for symbol in text:
        value = 11 * value + SYMBOLS.index(symbol)
    return value % 97


@dataclass(frozen=True)
class Place:
    print_: int
    query: Coins
    first: int
    transitions: int
    format: int = 1
    counting: int = 1

    def text(self) -> str:
        body = "".join(f"{n}." for n in (self.format, self.counting, self.print_, *self.query, self.first, self.transitions))
        return body + next(f"{c}." for c in range(1000) if residue(f"{body}{c}.") == 1)


def judged(print_: int, query: Coins, limit: int, wanted: int | None, text: str) -> str:
    """What the caller of `query` should be told about the text."""
    if len(text) > limit:
        return "too long"
    if not re.fullmatch(r"((0|[1-9][0-9]*)\.)+", text):
        return "malformed"
    ns = [int(n) for n in text.split(".")[:-1]]
    if ns[0] != 1:
        return "other format"
    if len(ns) < 3:
        return "malformed"
    if residue(text) != 1:
        return "damaged"
    if ns[1] != 1:
        return "other counting"
    if ns[2] != print_:
        return "other program"
    if tuple(ns[3:7]) != query:
        return "other query"
    if len(ns) != 10 or text != Place(print_, query, ns[7], ns[8]).text():
        return "malformed"
    return f"admitted {ns[7]} {ns[8]}" if wanted in (None, ns[7]) else "other first limit"


# 1 ------------------------------------------------------------------------------------------------------------------------------

def words(query: Coins) -> str:
    return " ".join(map(str, query))


def solutions(query: Coins) -> list[str]:
    kind, t, b, c = query
    if kind == 1:
        return sorted(f"{x},{y}" for x in range(b + 1) for y in range(c + 1) if x + 2 * y == t)
    # The guard tests a draw of its own, so any count of ones is returned for each that fits.
    return sorted(f"{x},{y}" for x in range(b + 1) for z in range(b + 1) for y in range(c + 1) if z + 2 * y == t)


def pages(output: str) -> tuple[list[str], str]:
    *shown, text = output.splitlines()
    return shown, text


def print_of(program: Path) -> int:
    return int(ran(program, ["n l 1 0 0 0 0"]).split(".")[2])


def going_on(program: Path) -> None:
    print_, processes, places = print_of(program), 0, 0
    work: list[tuple[str, str]] = []
    for query in ((1, 5, 5, 3), (1, 0, 0, 0), (1, 4, 3, 2), (2, 3, 2, 2), (1, 9, 2, 2)):
        for first in (0, 3, 20):
            for page in ("p1,1000", "p2,7", "p9,1000000"):
                requests: list[str] = []
                while True:                                     # as many pages as there are
                    shown, text = pages(ran(program, [f"n l {words(query)} {first} {' '.join(requests)}".rstrip()]))
                    if shown and shown[-1].endswith("exhausted") or len(requests) > 60:
                        break
                    requests.append(page)
                made = [int(re.search(r"\| (\d+)", line)[1]) for line in shown]                         # type: ignore[index]
                answers = [a for line in shown for a in line.split("|")[0].split()]
                if shown[-1].endswith("exhausted") and sorted(answers) != solutions(query):
                    fail(f"{query} from {first}: {answers}, and arithmetic has {solutions(query)}")
                for at in {0, 1, len(shown) // 2, len(shown) - 1, len(shown)}:
                    number = made[at - 1] if at else 0
                    stopped = pages(ran(program, [f"n c {words(query)} {first} {' '.join(requests[:at])}".rstrip()]))[1]
                    if stopped != Place(print_, query, first, number).text():
                        fail(f"{query} from {first} after {at} pages: {stopped}")
                    places += 1
                    for store in "lc":
                        for calls in ([number], [number // 2, number], [number // 3, number // 3, number]):
                            left, told = number, []
                            for call in calls:
                                left = max(0, left - call)
                                told.append(f"missing {left}" if left else "there")
                            events = " ".join([*(f"a{call}" for call in calls), *requests[at:]])
                            want = "\n".join([*told, *shown[at:], text]) + "\n"
                            for wanted in ("-", str(first)):
                                work.append((f"o {store} 90 {wanted} {words(query)} {stopped} {events}", want))

    def compare(item: tuple[str, str]) -> None:
        if (got := ran(program, [item[0]])) != item[1]:
            fail(f"{item[0]}: prints {got!r}; expected {item[1]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    print(f"going on: {len(work)} processes went on from {places} places, and showed what the search that never stopped shows")
    # One past the end, and far past it.
    query = (1, 5, 5, 3)
    whole = int(re.search(r"\| (\d+)", ran(program, [f"n l {words(query)} 0 p99,99999"]))[1])             # type: ignore[index]
    for number in (whole + 1, 10 ** 30):
        got = ran(program, [f"o l 90 - {words(query)} {Place(print_, query, 0, number).text()} p1,9 a{whole - 1} p1,9 a1 p1,9"])
        if got != f"missing {number}\nmissing {number - whole + 1}\nmissing {number - whole + 1}\nno such number\nno such number\nno text\n":
            fail(f"{number}, and the search has {whole}: {got}")
    print(f"overruns: {whole + 1} and 10^30 are refused with the last of {whole} transitions, and no page is shown")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def damaged(text: str) -> dict[str, list[str]]:
    n = len(text)
    return {"one symbol changed": [text[:i] + s + text[i + 1:] for i in range(n) for s in SYMBOLS if s != text[i]],
            "two neighbours exchanged": [text[:i] + text[i + 1] + text[i] + text[i + 2:] for i in range(n - 1) if text[i] != text[i + 1]],
            "one symbol missing": [text[:i] + text[i + 1:] for i in range(n)],
            "one symbol more": [text[:i] + s + text[i:] for i in range(n + 1) for s in SYMBOLS]}


def judging(program: Path) -> None:
    print_, seed = print_of(program), random.Random(23)
    lines: list[str] = []
    wants: list[str] = []

    def ask(query: Coins, limit: int, wanted: int | None, text: str) -> str:
        lines.append(f"a {limit} {'-' if wanted is None else wanted} {words(query)} {text}")
        wants.append(judged(print_, query, limit, wanted, text))
        return wants[-1]
    passed: dict[str, list[int]] = {}
    for _ in range(60):
        size = 10 ** seed.randint(1, 5)
        place = Place(print_, (seed.randint(1, 2), seed.randint(0, 40), seed.randint(0, 40), seed.randint(0, 40)), seed.randint(0, 30), seed.randint(0, size))
        text = place.text()
        if ask(place.query, 90, None, text) != f"admitted {place.first} {place.transitions}":
            fail(f"the second implementation refuses {text}")
        for how, texts in damaged(text).items():
            count = passed.setdefault(how, [0, 0])
            for other in texts:
                if other != text:
                    count[0] += 1
                    count[1] += ask(place.query, 90, None, other).startswith("admitted")
        # Wrong, with a right check number.
        for other_place in (replace(place, format=2), replace(place, counting=2), replace(place, print_=print_ + 1), replace(place, query=(place.query[0], place.query[2], place.query[1] + 1, place.query[3])),
                            replace(place, transitions=place.transitions + 1)):
            ask(place.query, 90, None, other_place.text())
        for wanted in (place.first, place.first + 1):
            ask(place.query, 90, wanted, text)
        for limit in (0, len(text) - 1, len(text)):
            ask(place.query, limit, None, text)
    got = ran(program, lines).splitlines()
    for line, want, said in zip(lines, wants, got, strict=True):
        if want != said:
            fail(f"{line}: {said!r}; the second implementation says {want!r}")
    print(f"judging: {len(lines)} texts judged as by the second implementation")
    for how, (tried, taken) in passed.items():
        print(f"  {how}: {taken} of {tried} taken for another place")
        if taken and how in ("one symbol changed", "two neighbours exchanged"):
            fail(f"{how}, and still admitted")


# 4 ------------------------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Change:
    what: str
    file: str
    old: str
    new: str
    counts: bool        # whether the print should change


COINS: Final = "clients/CA11H/Workload.agda"
CHANGES: Final = [
    Change("a comment", COINS, "less zero    = failure", "less zero    = failure -- here", False),
    Change("the name of a variable", COINS, "program tied  t b c s = changeᴸ (left s) (numᴸ t)", "program tied  x b c s = changeᴸ (left s) (numᴸ x)", False),
    Change("the name of a function", COINS, "minus", "monus", False),
    Change("a function that isn't called", COINS, "search fuel []", "search (suc fuel) []", False),
    Change("a source function, reached through two others", COINS, "less (suc n) = n", "less (suc n) = suc n", True),
    Change("the inputs exchanged, in a line written by hand", COINS, "changeᴸ (left s) (numᴸ t) (numᴸ b) (numᴸ c)", "changeᴸ (left s) (numᴸ t) (numᴸ c) (numᴸ b)", True),
    Change("a function of a shared module, which makes the inputs", "src/Search/Programs.agda", "numᴸ (suc n) = sucᴸ (numᴸ n)", "numᴸ (suc n) = sucᴸ (sucᴸ (numᴸ n))", True),
    Change("the inputs exchanged in the numbers of the query", "clients/Saved/Coins.agda", "coin-numbers (payment t b c) = 1 ∷ t ∷ b", "coin-numbers (payment t b c) = 1 ∷ b ∷ t", True)]


def prints(root: Path) -> None:
    probe = root / "clients" / "Saved" / "Probe.agda"
    # Not of `coins`, whose proof `coins-back` a change can break.
    probe.write_text("""{-# OPTIONS --safe --cubical-compatible #-}
module Saved.Probe where
open import Kics.Base
open import Saved.Coins using (coin-numbers; search-of)
open import Saved.Print
taken-now : Print coin-numbers search-of
taken-now = print-it
shown : number-of-print taken-now ≡ 0
shown = refl
""")

    def now() -> int:
        done = subprocess.run(["agda", "clients/Saved/Probe.agda"], cwd=root, capture_output=True, text=True, timeout=600)
        found = re.search(r"\b(\d+) != 0 of type Nat", done.stdout)
        if not found:
            fail(f"no print: {done.stdout[-600:]}")
        return int(found[1])
    before = now()
    for change in CHANGES:
        path = root / change.file
        source = path.read_text()
        if change.old not in source:
            fail(f"{change.what}: {change.file} has changed, so this test has to change too")
        new = source.replace(change.old, change.new)
        if change.file.endswith("Coins.agda"):              # so that `coins-back` still holds
            new = new.replace("coins-of (1 ∷ t ∷ b ∷ c", "coins-of (1 ∷ b ∷ t ∷ c")
        path.write_text(new)
        if (now() != before) != change.counts:
            fail(f"{change.what}: the print {'stays' if change.counts else 'changes'}")
        path.write_text(source)
        print(f"print: {change.what}: {'another' if change.counts else 'the same'}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(program: Path, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    print_, query = print_of(program), (1, 30, 30, 15)
    made = int(re.search(r"\| (\d+)", ran(program, [f"n l {words(query)} 0 p9,20000"]))[1])                # type: ignore[index]
    texts = {"a text of this search": Place(print_, query, 0, made).text(), "a number of 1,000 digits": Place(print_, query, 0, 10 ** 999).text(),
             "the same, of another query": Place(print_, (1, 30, 30, 14), 0, 10 ** 999).text()}
    many = 2000
    loads = {"nothing": (1, [f"a 1 - {words(query)} 1."])}
    loads |= {f"judge {what}": (many, [f"a 2000 - {words(query)} {text}"] * many) for what, text in texts.items()}
    loads["only refuse 1,000 digits as too long"] = (many, [f"a 90 - {words(query)} {texts['a number of 1,000 digits']}"] * many)
    loads[f"judge it, and make its {made} transitions again"] = (20, [f"o l 90 - {words(query)} {texts['a text of this search']} a{made}"] * 20)
    times: dict[str, list[float]] = {load: [] for load in loads}
    rows = []
    for round_ in range(ROUNDS + 1):                            # the first is a warm-up
        at = round_ % len(loads)
        for load in [*loads][at:] + [*loads][:at]:
            began = time.perf_counter()
            ran(program, loads[load][1])
            took = 1000 * (time.perf_counter() - began)
            rows.append((load, round_, f"{took:.2f}"))
            if round_:
                times[load].append(took)
    start = statistics.median(times["nothing"])
    lines = ["load | requests in one process | median ms of the process (least to most) | ms for one request, without the start"]
    for load, t in times.items():
        each = (statistics.median(t) - start) / loads[load][0]
        lines.append(f"{load} | {loads[load][0]} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {each:.3f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("load", "round (0 is the warm-up)", "ms of the process"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("Saved/HeaderRight", "Saved/OpeningRight", "Saved/Controls", "CA22M/Exact", "CA22B/Right", "CA20J", "CA19J", "CA11J/RoundsCertified", "CA14G/Demand", "CA10A/Answers", "Cubical")


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        (root / "test" / "refused").mkdir(parents=True)
        shutil.copy(HERE / "cleap-agda.agda-lib", root)
        done = subprocess.run(["agda", "--compile", f"--compile-dir={root / 'out'}", "--ghc-flag=-rtsopts", "Main.agda"], cwd=root / "saved", capture_output=True, text=True)
        if done.returncode != 0:
            fail(f"the driver is not compiled: {done.stdout[-3000:]}{done.stderr}")
        program, code = root / "out" / "Main", root / "out" / "MAlonzo" / "Code"
        if sys.argv[1] == "measure":
            measure(program, Path(sys.argv[2]))
            return
        going_on(program)
        judging(program)
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        prints(root)


if __name__ == "__main__":
    main()
