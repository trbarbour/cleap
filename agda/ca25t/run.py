#!/usr/bin/env python3
"""Step CA25T: saved searches opened with a credit and guarded moves, compiled (doc/trace/CA25T.md). Run by hand; the study's check
covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca25t/run.py check'               # parts 1 to 5
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25t/run.py measure DIRECTORY'   # part 6: raw.csv and measured.txt

The transitions of a coin search are read from Saved's own compiled client, one page of one transition after the other
(ca24o/run.py), and the texts are written by the second implementation in saved/run.py. The model here adds the guard.

1. Texts of numbers in range and past the end, both policies for the first limit, all pairs of stores and many credits: the client
   prints what is expected, with and without the guard, and the text to store at the end.
2. The events without the declined moves, given to the client without a guard, print the same but for the declined lines.
3. A text that is stored is opened again by the policy that asks for its first limit, with a new credit, three times on end.
4. A text that Saved refuses is refused with the same reason, whatever the credit.
5. No proof is compiled into the client. GHC counts, in a build without its optimiser, the transitions of both stores' searches: they
   are the charges and the pages' transitions. The guard that compares with the number in the text is found by its text and its count.
6. Time, allocation and live data, with and without the guard. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("ca24o", HERE / "ca24o" / "run.py")
assert spec and spec.loader
o = importlib.util.module_from_spec(spec)
sys.modules["ca24o"] = o
spec.loader.exec_module(o)          # the transitions of a coin search
v, d, m = o.v, o.d, o.m             # Saved's second implementation, CA23D's counting, CA21A's samples
PAIRS: Final = tuple(product("lc", "lc"))
GUARDED, FREE, STALE = "gfs"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca25t: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass
class Told:
    lines: list[str] = field(default_factory=list)
    accepted: list[str] = field(default_factory=list)       # the events that weren't declined
    replayed: int = 0
    paged: int = 0
    requests: int = 0
    stored: int | None = None                               # the number of the text at the end

    def text(self, of: "o.Search", way: str = GUARDED) -> str:     # type: ignore[name-defined]
        last = [] if way == STALE else ["no text" if self.stored is None else of.text(self.stored)]
        return "".join(f"{line}\n" for line in self.lines + last)


def expected(way: str, of: "o.Search", number: int, credit: int, doings: str) -> Told:     # type: ignore[name-defined]
    given, missing, refused, told, end = number, number, False, Told(), len(of.made)
    for word in doings.split():
        cost, line = 0, ""
        if word[0] == "p" and not missing:
            wanted, quota = map(int, word[1:].split(","))
            answers, start = list[str](), number
            while len(answers) < wanted and number - start < quota and number < end:
                answers += of.made[number]
                number += 1
            told.paged += number - start
            told.requests += 1
            line = "".join(f"{a} " for a in answers) + f"| {number} {'cut' if number < end else 'exhausted'}"
        elif word[0] == "w" and missing and not refused:
            while cost < int(word[1:]) and credit and missing and number - missing < end:
                cost, credit, missing = cost + 1, credit - 1, missing - 1
            refused = missing > 0 and number - missing >= end
            told.requests += 1
        elif word in ("l", "c") and not refused:
            if way == GUARDED and missing <= credit < number or way == STALE and not missing and credit < given:
                line = f"declined {number} {credit}"
            else:
                missing = number
        if not line.startswith("declined"):
            told.accepted.append(word)
        told.replayed += cost
        shown = "no such number" if refused else "there" if not missing else f"suspended {missing}" if credit else f"out of credit {missing}"
        told.lines.append(f"{line or shown} | {cost}")
    told.stored = None if missing or refused else number
    return told


# 1, 2 and 3 ---------------------------------------------------------------------------------------------------------------------

SEEN: Final = ("exhausted", "there", "suspended", "out of credit", "no such number", "no text", "declined")


def random_events(rng: random.Random, end: int, one: str, other: str, many: int) -> str:
    return " ".join(rng.choice((f"w{rng.randrange(end + 2)}", "w9999", one, other, other, f"p{rng.randrange(3)},{rng.randrange(9)}", "p1,9999")) for _ in range(many))


def texts(program: Path, saved: Path, print_: int) -> None:
    rng, work = random.Random(25), list[tuple[str, str]]()
    seen, recovered, differ = dict.fromkeys(SEEN, 0), 0, 0
    searches = [o.search(saved, print_, query, first) for query, first in product(o.QUERIES, (0, 3))]
    for of in searches:
        end = len(of.made)
        for number, (one, other), policy in product(sorted({0, 1, end // 2, end - 1, end, end + 1, 10 ** 12}), PAIRS, ("-", str(of.first))):
            near = min(number, end)
            for credit in {max(near - 1, 0), near, near + near // 2, 2 * near, 3 * near + 2, 10 ** 30}:
                doings = random_events(rng, end, one, other, 9)
                rest = f"{credit} {one} 90 {policy} {v.words(of.query)} {of.text(number)}"
                want, free = expected(GUARDED, of, number, credit, doings), expected(FREE, of, number, credit, doings)
                work += [(f"g {rest} {doings}", want.text(of)), (f"f {rest} {doings}", free.text(of))]
                differ += want.text(of) != free.text(of)
                if len(want.accepted) < len(want.lines):
                    recovered += 1
                    kept = "".join(f"{line}\n" for line in want.text(of).splitlines() if not line.startswith("declined"))
                    work.append((f"f {rest} {' '.join(want.accepted)}", kept))
                for what in seen:
                    seen[what] += what in want.text(of)

    def compare(item: tuple[str, str]) -> None:
        if (got := v.ran(program, [item[0]])) != item[1]:
            fail(f"{item[0]}: prints {got!r}; expected {item[1]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    if min(seen.values()) < 50:
        fail(f"the texts hardly reach some verdict: {seen}")
    print(f"texts: {len(work)} runs printed what is expected; guarded runs that show each verdict: {seen}; the guard makes a difference in {differ}")
    print(f"recovered: {recovered} guarded runs declined a move, and the client without a guard prints the rest of each on the other events")

    chains = again = 0
    for of, (one, other), _ in product(searches, PAIRS, range(6)):
        number, text = 0, of.text(0)
        chains += 1
        for _ in range(3):
            credit = rng.choice((number, number + number // 2, 2 * number))
            doings = f"w9999 {random_events(rng, len(of.made), one, other, 4)} w9999 p1,9999"
            want = expected(GUARDED, of, number, credit, doings)
            got = v.ran(program, [f"g {credit} {one} 90 {of.first} {v.words(of.query)} {text} {doings}"])
            if got != want.text(of):
                fail(f"a text stored before and opened again prints {got!r}; expected {want.text(of)!r}")
            if want.stored is None:                 # by CA24A.Right.decides
                fail("a credit that covers the number doesn't come back to it")
            number, text = want.stored, got.splitlines()[-1]
            again += 1
    print(f"stored again: {again} texts opened, each but the first of {chains} chains as the client had stored it, and always with a text to store at the end")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def refusals(program: Path, saved: Path, print_: int) -> None:
    query, reasons = (1, 5, 5, 3), dict[str, int]()
    text = v.Place(print_, query, 0, 20).text()
    asked = [("90", "-", other) for others in v.damaged(text).values() for other in others if other and other != text]
    asked += [("90", "-", v.Place(*place).text()) for place in ((print_, query, 0, 20, 2), (print_, query, 0, 20, 1, 2), (print_ + 1, query, 0, 20), (print_, (1, 5, 5, 4), 0, 20))]
    asked += [("90", "3", text), ("9", "-", text)]
    lines = [f"{limit} {policy} {v.words(query)} {other}" for limit, policy, other in asked]
    judged = v.ran(saved, [f"a {line}" for line in lines]).splitlines()
    refused = [(line, why) for line, why in zip(lines, judged, strict=True) if not why.startswith("admitted")]

    def compare(item: tuple[str, str]) -> None:
        for credit in (0, 20, 10 ** 30):
            if (got := v.ran(program, [f"g {credit} l {item[0]} w5 c p1,9"])) != item[1] + "\n":
                fail(f"{item[0]} is refused in another way with the credit {credit}: {got!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, refused))
    for _, why in refused:
        reasons[why] = reasons.get(why, 0) + 1
    if set(reasons) != {"too long", "malformed", "other format", "damaged", "other counting", "other program", "other query", "other first limit"}:
        fail(f"a reason is missing: {reasons}")
    print(f"refusals: {len(refused)} texts refused as by Saved with each of three credits: {reasons}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

WAYS: Final = {GUARDED: "guarded", FREE: "no guard (CA24O)", STALE: "compared with the text's number"}


def counts(program: Path, saved: Path, print_: int) -> None:
    nine = next((of for query in product((1, 2), range(4), range(4), range(4)) for first in range(4) if len((of := o.search(saved, print_, query, first)).made) == 9), None)
    if nine is None:
        fail("no coin search has nine transitions")
    large = o.search(saved, print_, (1, 5, 5, 3), 0)
    loads = ((nine, 10, 12, "nine steps, number 10: eight, a move, eight", "w8 {1} w8 p1,9"),
             (large, 40, 60, "one replay, and a move that isn't covered, a page", "w99 {1} w99 p1,99"),
             (large, 40, 80, "one replay and a move that is just covered, a second move, a page", "w99 {1} w99 {0} w99 p1,99"),
             (large, 40, 100, "a move, and another during its replay, a page", "w99 {1} w25 {0} w99 p1,99"),
             (large, 40, 100, "a page, and a move that covered only the number before it", "w99 p5,60 {1} w999 p1,99"))
    print(f"the search of nine transitions is {nine.query} from {nine.first}, and the other one has {len(large.made)}")
    print("what is done | credit | way | charges | transitions of pages | transitions that GHC counted | last seen | text to store")
    for (of, number, credit, what, doings), way in product(loads, WAYS):
        for (one, other), policy in product(PAIRS, ("-", str(of.first))):
            done = doings.format(one, other)
            want = expected(way, of, number, credit, done)
            text, entries = d.profiled(program, f"{way} {credit} {one} 90 {policy} {v.words(of.query)} {of.text(number)} {done}")
            made = entries - want.requests
            if text != want.text(of, way) or made != want.replayed + want.paged or want.replayed > credit:
                fail(f"{what}, {one}{other}, {credit}, {way}: {made} transitions, {text[-300:]!r}; expected {want}")
        print(f"{what} | {credit} | {WAYS[way]} | {want.replayed} | {want.paged} | {made} | {want.lines[-1].rsplit(' | ', 1)[0]} | {'none' if want.stored is None else want.stored}")
    of, number, credit, _, doings = loads[-1]
    if expected(STALE, of, number, credit, doings.format("l", "c")).lines == expected(GUARDED, of, number, credit, doings.format("l", "c")).lines:
        fail("the wrong guard isn't found")


# 6 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
FREQUENT: Final = ("-G1", "-A256k", "-F0.1")        # every collection sees all live data; not timed


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query = (1, 120, 120, 60)
    number = int(v.ran(saved, [f"n l {v.words(query)} 0 p8,999999"]).split("|")[1].split()[0])
    text = v.Place(print_, query, 0, number).text()
    asked: dict[tuple[str, str, str, str], str] = {}
    for (one, other), way in product(PAIRS, (GUARDED, FREE)):
        for what, credit, doings in (("opened, a page", "1", f"w{number} p1,1"), ("a move and a page", "2", f"w{number} {other} w{number} p1,1"),
                                     ("a move and a page", "3/2", f"w{number} {other} w{number} p1,1"), ("5,000 moves and a page", "3/2", f"w{number} " + f"{other} {one} " * 2500 + f"w{number} p1,1")):
            amount = {"1": number, "2": 2 * number, "3/2": 3 * number // 2}[credit]
            asked[what, credit, one + other, WAYS[way]] = f"{way} {amount} {one} 90 - {v.words(query)} {text} {doings}"
    times: dict[tuple[str, str, str, str], list[float]] = {key: [] for key in asked}
    allocated, last, charged, rows = {}, {}, {}, []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            *shown, stored = sample.output.splitlines()
            allocated[key], charged[key] = sample.allocated, sum(int(line.rsplit(" | ", 1)[1]) for line in shown)
            last[key] = "no text" if stored == "no text" else "a page"
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"the number is {number}, and the credit is given in multiples of it; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
             "what is done | credit | stores | client | median ms (least to most) | allocated MB | most live MB | transitions charged | ends with"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], FREQUENT).live
        lines.append(f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.1f} | {charged[key]} | {last[key]}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("what is done", "credit", "stores", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA25T/Right", "CA25T/Controls", "CA24A/Right", "CA24A/Controls", *o.PROOFS)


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
        for part in ("src", "clients", "saved", "ca25t"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = build(root, "saved", "saved-out"), build(root, "ca25t", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        texts(program, saved, print_)
        refusals(program, saved, print_)
        counts(build(root, "ca25t", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
