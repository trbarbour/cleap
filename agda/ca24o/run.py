#!/usr/bin/env python3
"""Step CA24O: saved searches opened with a credit, compiled (doc/trace/CA24O.md). Run by hand; the study's check covers the Agda
files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca24o/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca24o/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

The transitions of a coin search are read from Saved's own compiled client, one page of one transition after the other. All that is
expected here follows from them and from three numbers: the place, the credit, and what is missing. The texts are written by the
second implementation in saved/run.py.

1. Texts of places in range and past the end, both policies for the first limit, all pairs of stores and many credits: the client
   prints what is expected, with the text to store at the end.
2. Where the credit covers all replays, Saved's own client prints the same for the same text and events.
3. A text that Saved refuses is refused with the same reason, whatever the credit, and before any transition.
4. No proof is compiled into the client. GHC counts, in a build without its optimiser, the transitions of both stores' searches: they
   are the charges and the pages' transitions. A client whose moves give the credit back is found by its text and by the count.
5. Time and allocation beside Saved's client. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from types import ModuleType
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True


def loaded(step: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(step, HERE / step / "run.py")
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[step] = module
    spec.loader.exec_module(module)
    return module


v = loaded("saved")          # its second implementation of the text
d = loaded("ca23d")          # its counting of GHC's entries
m = d.m                      # CA21A's samples
Coins = tuple[int, int, int, int]
PAIRS: Final = tuple(product("lc", "lc"))


def fail(message: str) -> NoReturn:
    sys.exit(f"ca24o: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Search:
    query: Coins
    first: int
    print_: int
    made: tuple[tuple[str, ...], ...]       # for each transition the answers that it gives, none or one

    def text(self, number: int) -> str:
        return v.Place(self.print_, self.query, self.first, number).text()


def search(saved: Path, print_: int, query: Coins, first: int) -> Search:
    size = 64
    while True:
        shown = v.pages(v.ran(saved, [f"n l {v.words(query)} {first} " + " ".join(["p1,1"] * size)]))[0]
        ends = [i for i, line in enumerate(shown) if line.endswith("exhausted")]
        if ends:
            made = tuple(tuple(line.split("|")[0].split()) for line in shown[:ends[0] + 1])
            if [int(line.split("|")[1].split()[0]) for line in shown[:len(made)]] != [*range(1, len(made) + 1)]:
                fail(f"{query} from {first}: a page of one transition doesn't make one")
            return Search(query, first, print_, made)
        size *= 4


@dataclass
class Told:
    text: str = ""
    replayed: int = 0
    paged: int = 0
    requests: int = 0
    short: bool = False         # whether the credit ever kept a call from its work


def expected(of: Search, number: int, credit: int, doings: str, renewed: bool = False) -> Told:
    given, missing, refused, told, end = credit, number, False, Told(), len(of.made)
    for word in doings.split():
        cost = 0
        if word[0] == "p" and not missing:
            wanted, quota = map(int, word[1:].split(","))
            answers, start = list[str](), number
            while len(answers) < wanted and number - start < quota and number < end:
                answers += of.made[number]
                number += 1
            told.paged += number - start
            told.requests += 1
            told.text += "".join(f"{a} " for a in answers) + f"| {number} {'cut' if number < end else 'exhausted'} | 0\n"
            continue
        if word[0] == "w" and missing and not refused:
            while cost < int(word[1:]) and credit and missing and number - missing < end:
                cost, credit, missing = cost + 1, credit - 1, missing - 1
            told.short |= cost < int(word[1:]) and not credit and missing > 0 and number - missing < end
            refused = missing > 0 and number - missing >= end
            told.requests += 1
        elif word in ("l", "c") and not refused:
            missing, credit = number, given if renewed else credit
        told.replayed += cost
        shown = "no such number" if refused else "there" if not missing else f"suspended {missing}" if credit else f"out of credit {missing}"
        told.text += f"{shown} | {cost}\n"
    told.text += "no text\n" if missing or refused else of.text(number) + "\n"
    return told


def without_credit(text: str) -> str:
    """What Saved's client prints for the same."""
    return "".join(re.sub(r"^(suspended|out of credit) ", "missing ", re.sub(r" \| \d+$", "", line)) + "\n" for line in text.splitlines())


# 1 and 2 ------------------------------------------------------------------------------------------------------------------------

QUERIES: Final[tuple[Coins, ...]] = ((1, 0, 0, 0), (1, 1, 1, 0), (1, 4, 3, 2), (1, 5, 5, 3), (2, 3, 2, 2), (1, 9, 2, 2))


def texts(program: Path, saved: Path, print_: int) -> None:
    rng, work, compared = random.Random(24), list[tuple[str, str, str]](), 0
    seen = dict.fromkeys(("exhausted", "there", "suspended", "out of credit", "no such number", "no text"), 0)
    for query, first in product(QUERIES, (0, 3)):
        of = search(saved, print_, query, first)
        end = len(of.made)
        for number, (one, other), policy in product(sorted({0, 1, end // 2, end - 1, end, end + 1, 10 ** 12}), PAIRS, ("-", str(first))):
            for credit in {max(min(number, end) - 1, 0), min(number, end), 2 * end + 3, 10 ** 30}:
                doings = " ".join(rng.choice((f"w{rng.randrange(end + 2)}", "w9999", one, other, f"p{rng.randrange(3)},{rng.randrange(9)}", "p1,9999")) for _ in range(8))
                want = expected(of, number, credit, doings)
                rest = f"{one} 90 {policy} {v.words(query)} {of.text(number)}"
                as_saved = f"o {rest} {re.sub(r'\bw', 'a', doings)}" if not want.short else ""
                compared += bool(as_saved)
                work.append((f"o {credit} {rest} {doings}", want.text, as_saved))
                for what in seen:
                    seen[what] += what in want.text

    def compare(item: tuple[str, str, str]) -> None:
        request, want, as_saved = item
        if (got := v.ran(program, [request])) != want:
            fail(f"{request}: prints {got!r}; expected {want!r}")
        if as_saved and (got := v.ran(saved, [as_saved])) != without_credit(want):
            fail(f"{as_saved}: Saved prints {got!r}; expected {without_credit(want)!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    if min(seen.values()) < 50 or compared == len(work):
        fail(f"the texts hardly reach some verdict: {seen}")
    print(f"texts: {len(work)} runs printed what is expected; runs that show each verdict: {seen}")
    print(f"agreement: in {compared} of them the credit covered all replays, and Saved's client printed the same")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def refusals(program: Path, saved: Path, print_: int) -> None:
    query, reasons = (1, 5, 5, 3), dict[str, int]()
    text = v.Place(print_, query, 0, 20).text()
    asked = [("90", "-", other) for others in v.damaged(text).values() for other in others if other != text]
    asked += [("90", "-", v.Place(*place).text()) for place in ((print_, query, 0, 20, 2), (print_, query, 0, 20, 1, 2), (print_ + 1, query, 0, 20), (print_, (1, 5, 5, 4), 0, 20))]
    asked += [("90", "3", text), ("9", "-", text)]
    lines = [f"{limit} {policy} {v.words(query)} {other}" for limit, policy, other in asked if other]
    judged = v.ran(saved, [f"a {line}" for line in lines]).splitlines()
    refused = [(line, why) for line, why in zip(lines, judged, strict=True) if not why.startswith("admitted")]
    for credit in (0, 20, 10 ** 30):
        got = v.ran(program, [f"o {credit} l {line} w5 p1,9" for line, _ in refused]).splitlines()
        if got != [why for _, why in refused]:
            fail(f"a text is refused in another way with the credit {credit}")
    for _, why in refused:
        reasons[why] = reasons.get(why, 0) + 1
    if set(reasons) != {"too long", "malformed", "other format", "damaged", "other counting", "other program", "other query", "other first limit"}:
        fail(f"a reason is missing: {reasons}")
    print(f"refusals: {len(refused)} texts refused as by Saved with each of three credits: {reasons}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    nine = next((of for query in product((1, 2), range(4), range(4), range(4)) for first in range(4) if len((of := search(saved, print_, query, first)).made) == 9), None)
    if nine is None:
        fail("no coin search has nine transitions")
    large = search(saved, print_, (1, 5, 5, 3), 0)
    end = len(large.made)
    eight, storm = "w8 {1} w8 {0} w8 w1 p1,9", f"w{end - 3} {{1}} w{end - 3} {{0}} " * 3 + "w99999 p9,99999"
    loads = ((nine, 10, (25, 12), "nine steps, number 10: eight and a move, twice, and nine", eight), (nine, 9, (25, 12), "nine steps, number 9: the same", eight),
             (large, end - 1, (10 * end, 2 * end), f"{end} steps, number {end - 1}: six replays, each abandoned", storm))
    print(f"the search of nine transitions is {nine.query} from {nine.first}\nwhat is done | credit | way | charges | transitions of pages | transitions that GHC counted | last verdict")
    for of, number, credits, what, doings in loads:
        for credit, way in ((credits[0], "o"), (credits[1], "o"), (credits[1], "r")):
            for (one, other), policy in product(PAIRS, ("-", str(of.first))):
                done = doings.format(one, other)
                want = expected(of, number, credit, done, way == "r")
                text, entries = d.profiled(program, f"{way} {credit} {one} 90 {policy} {v.words(of.query)} {of.text(number)} {done}")
                made = entries - want.requests
                if text != want.text or made != want.replayed + want.paged or (want.replayed > credit) != (way == "r"):
                    fail(f"{what}, {one}{other}, {credit}, {way}: {made} transitions, {text[-300:]!r}; expected {want}")
            print(f"{what} | {credit} | {'one credit' if way == 'o' else 'credit given back at a move'} | {want.replayed} | {want.paged} | {made} | {want.text.splitlines()[-2]}")
    text, entries = d.profiled(program, f"o 99 l 90 {nine.first + 1} {v.words(nine.query)} {nine.text(9)} w9 p1,9")
    if (text, entries) != ("other first limit\n", 0):
        fail(f"a refused text starts a search: {text!r}, {entries}")
    print("a refused text: no transition")


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query: Coins = (1, 120, 120, 60)
    number = int(v.ran(saved, [f"n l {v.words(query)} 0 p20,999999"]).split("|")[1].split()[0])
    rest = f"l 90 - {v.words(query)} {v.Place(print_, query, 0, number).text()}"
    once, storm = f"w{number} p1,1", f"w{number - 9} l " * 5 + f"w{number} p1,1"
    asked = {("one replay", "Saved, no credit"): (saved, f"o {rest} {once.replace('w', 'a')}"), ("one replay", "credit: the number"): (program, f"o {number} {rest} {once}")}
    asked |= {("five abandoned, and one", "Saved, no credit"): (saved, f"o {rest} {storm.replace('w', 'a')}")}
    asked |= {("five abandoned, and one", f"credit: {k} times the number"): (program, f"o {k * number} {rest} {storm}") for k in (6, 2, 1)}
    times: dict[tuple[str, str], list[float]] = {key: [] for key in asked}
    allocated, last = dict[tuple[str, str], float](), dict[tuple[str, str], str]()
    rows = []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(*asked[key])
            allocated[key], last[key] = sample.allocated, "page" if "| " in sample.output.splitlines()[-2] and "credit" not in sample.output.splitlines()[-2] else "out of credit"
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    lines = [f"the number is {number}", "what is done | client | median ms (least to most) | allocated MB | ends with"]
    lines += [f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {last[key]}" for key, t in times.items()]
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("what is done", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA24O/Right", "CA24O/Controls", "CA23D/Within", "CA23D/Controls", *v.PROOFS)


def build(root: Path, step: str, name: str, *flags: str) -> Path:
    done = subprocess.run(["agda", "--compile", f"--compile-dir={root / name}", "--ghc-flag=-rtsopts", *(f"--ghc-flag={flag}" for flag in flags), "Main.agda"],
                          cwd=root / step, capture_output=True, text=True)
    if done.returncode != 0:
        fail(f"the driver of {step} is not compiled: {done.stdout[-3000:]}{done.stderr}")
    return root / name / "Main"


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca24o"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = build(root, "saved", "saved-out"), build(root, "ca24o", "out")
        print_ = v.print_of(saved)
        if v.ran(program, ["n l 1 5 5 3 0"]) != v.Place(print_, (1, 5, 5, 3), 0, 0).text() + "\n":
            fail("the text of the beginning isn't Saved's")
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        texts(program, saved, print_)
        refusals(program, saved, print_)
        counts(build(root, "ca24o", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
