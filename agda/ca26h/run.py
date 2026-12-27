#!/usr/bin/env python3
"""Step CA26H: saved searches with a credit for replay and an allowance for new work, compiled (doc/trace/CA26H.md). Run by hand; the
study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26h/run.py check'               # parts 1 to 5
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26h/run.py measure DIRECTORY'   # part 6: raw.csv and measured.txt

The transitions of a coin search are read from Saved's own compiled client, one page of one transition after the other
(ca24o/run.py), and the texts are written by the second implementation in saved/run.py. The model here adds the allowance.

1. Texts of numbers in range and past the end, both policies for the first limit, all pairs of stores, many credits and allowances:
   the client prints what is expected, with both charges, and the text to store at the end.
2. CA24O's compiled client, which has no allowance, prints the same if the allowance covers its new work. If not, it does with each
   quota cut down to what was left, but for the name of a page that was stopped.
3. A search that is stored whenever its allowance ends, and opened again with a new one, gives all answers of the search, each once.
4. A text that Saved refuses is refused with the same reason, whatever the two numbers.
5. No proof is compiled into the client. GHC counts, in a build without its optimiser, the transitions of both stores' searches: they
   are the two charges. The client that charges a page with its quota is found by its text and its count.
6. Time, allocation and live data beside CA24O's client, printed by the same means. No threshold.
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
MADE, BY_QUOTA = "pq"
WAYS: Final = {MADE: "by transitions", BY_QUOTA: "by quota (wrong)"}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26h: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass
class Told:
    lines: list[str] = field(default_factory=list)
    clipped: list[str] = field(default_factory=list)        # the events with the quotas that were left
    replayed: int = 0
    paged: int = 0
    requests: int = 0
    stored: int | None = None                               # the number of the text at the end

    def text(self, of: "o.Search", way: str = MADE) -> str:     # type: ignore[name-defined]
        last = [] if way == BY_QUOTA else ["no text" if self.stored is None else of.text(self.stored)]
        return "".join(f"{line}\n" for line in self.lines + last)

    def plain(self, of: "o.Search") -> str:     # type: ignore[name-defined]
        """The same as CA24O prints it: without the new transitions, and a stopped page is a cut one."""
        return "".join(line.rsplit(" | ", 1)[0].replace("out of pages", "cut") + "\n" for line in self.lines) + self.text(of).splitlines()[-1] + "\n"


def expected(way: str, of: "o.Search", number: int, credit: int, allowance: int, doings: str) -> Told:     # type: ignore[name-defined]
    missing, refused, told, end = number, False, Told(), len(of.made)
    for word in doings.split():
        again = new = 0
        line, taken = "", 0
        if word[0] == "p":
            wanted, asked = map(int, word[1:].split(","))
            taken = min(asked, allowance)
            told.clipped.append(f"p{wanted},{taken}")
            if not missing:
                answers = list[str]()
                while len(answers) < wanted and new < taken and number < end:
                    answers += of.made[number]
                    number, new = number + 1, new + 1
                told.requests += 1
                status = "exhausted" if number == end else "out of pages" if asked > allowance and len(answers) < wanted else "cut"
                line = "".join(f"{a} " for a in answers) + f"| {number} {status}"
        else:
            told.clipped.append(word)
            if word[0] == "w" and missing and not refused:
                while again < int(word[1:]) and credit and missing and number - missing < end:
                    again, credit, missing = again + 1, credit - 1, missing - 1
                refused = missing > 0 and number - missing >= end
                told.requests += 1
            elif word in ("l", "c") and not refused:
                missing = number
        charged = taken if way == BY_QUOTA else new
        allowance -= charged
        told.replayed, told.paged = told.replayed + again, told.paged + new
        shown = "no such number" if refused else "there" if not missing else f"suspended {missing}" if credit else f"out of credit {missing}"
        told.lines.append(f"{line or shown} | {again} | {charged}")
    told.stored = None if missing or refused else number
    return told


# 1, 2 and 3 ---------------------------------------------------------------------------------------------------------------------

SEEN: Final = ("exhausted", "cut", "out of pages", "there", "suspended", "out of credit", "no such number", "no text")


def random_events(rng: random.Random, end: int, one: str, other: str, many: int) -> str:
    pages = (f"p{rng.randrange(3)},{rng.randrange(9)}" for _ in range(2 * many))
    return " ".join(rng.choice((f"w{rng.randrange(end + 2)}", "w9999", "w9999", one, other, next(pages), next(pages), "p1,9999")) for _ in range(many))


def texts(program: Path, funded: Path, saved: Path, print_: int) -> None:
    rng, work = random.Random(26), list[tuple[Path, str, str]]()
    seen, covered, last_unit = dict.fromkeys(SEEN, 0), 0, 0
    searches = [o.search(saved, print_, query, first) for query, first in product(o.QUERIES, (0, 3))]
    for of in searches:
        end = len(of.made)
        for number, (one, other), policy in product(sorted({0, 1, end // 2, end - 1, end, end + 1, 10 ** 12}), PAIRS, ("-", str(of.first))):
            near = min(number, end)
            for credit, many in product(sorted({max(near - 1, 0), 2 * near, 10 ** 30}), (0, 1, 3, max(end - near, 0), 10 ** 30)):
                doings = random_events(rng, end, one, other, 8)
                if rng.randrange(2):
                    doings = f"w9999 {doings}"
                rest = f"{one} 90 {policy} {v.words(of.query)} {of.text(number)}"
                want, free = (expected(MADE, of, number, credit, p, doings) for p in (many, 10 ** 40))
                work += [(program, f"p {credit} {many} {rest} {doings}", want.text(of)), (funded, f"o {credit} {rest} {' '.join(want.clipped)}", want.plain(of))]
                if want.replayed > credit or want.paged > many:
                    fail(f"the model spends too much: {want}")
                if free.paged <= many:
                    covered += 1
                    if free.text(of) != want.text(of):
                        fail("the allowance covers all, and the model's search differs")
                    work += [(funded, f"o {credit} {rest} {doings}", want.plain(of)), (program, f"f {credit} 0 {rest} {doings}", want.plain(of))]
                last_unit += 0 < want.paged == many and "out of pages" not in want.text(of)
                for what in seen:
                    seen[what] += what in want.text(of)

    def compare(item: tuple[Path, str, str]) -> None:
        if (got := v.ran(item[0], [item[1]])) != item[2]:
            fail(f"{item[1]}: prints {got!r}; expected {item[2]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    if min(*seen.values(), covered, last_unit) < 50:
        fail(f"the texts hardly reach some case: {seen}, {covered}, {last_unit}")
    print(f"texts: {len(work)} runs printed what is expected, some of them of CA24O's client; runs that show each verdict: {seen}; in {last_unit} the last unit was spent and no page stopped")
    print(f"agreement: in {covered} cases the allowance covered the new work, and CA24O's client printed the same for the same events")

    openings = 0
    for of, (one, other), many in product(searches, PAIRS, (1, 4, 7)):
        number, text, answers = 0, of.text(0), list[str]()
        while True:
            openings += 1
            shown = v.ran(program, [f"p {2 * number} {many} {one} 90 {of.first} {v.words(of.query)} {text} w9999 {other} w9999 p9999,9999"]).splitlines()
            page, text = shown[-2], shown[-1]
            answers += page.split("|")[0].split()
            if page.split("|")[1].split()[1] == "exhausted":
                break
            if "out of pages" not in page or text != of.text(number := number + many):
                fail(f"an allowance of {many} ends with {page!r} and the text {text!r}")
        if answers != [a for made in of.made for a in made]:
            fail(f"slices of {many} give other answers: {answers}")
    print(f"slices: {openings} openings, each on the text that the one before had stored when its allowance ended, gave all answers of {12 * len(PAIRS) * 3} searches in order")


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
        for credit, many in ((0, 0), (20, 0), (0, 20), (10 ** 30, 10 ** 30)):
            if (got := v.ran(program, [f"p {credit} {many} l {item[0]} w5 c p1,9"])) != item[1] + "\n":
                fail(f"{item[0]} is refused in another way with {credit} and {many}: {got!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, refused))
    for _, why in refused:
        reasons[why] = reasons.get(why, 0) + 1
    if set(reasons) != {"too long", "malformed", "other format", "damaged", "other counting", "other program", "other query", "other first limit"}:
        fail(f"a reason is missing: {reasons}")
    print(f"refusals: {len(refused)} texts refused as by Saved with each of four pairs of numbers: {reasons}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    nine = next((of for query in product((1, 2), range(4), range(4), range(4)) for first in range(4) if len((of := o.search(saved, print_, query, first)).made) == 9), None)
    if nine is None:
        fail("no coin search has nine transitions")
    large = o.search(saved, print_, (1, 5, 5, 3), 0)
    end = len(large.made)
    loads = ((nine, 8, 8, 1, "nine steps, number 8: the end on the last unit, and a page after it", "w9 p1,9 p1,9"),
             (large, 40, 40, 20, "a replay, and a page of up to 60", "w99 p9999,60"),
             (large, 40, 200, 40, "two pages of up to 20 with a move after each", "w99 p9999,20 {1} w99 p9999,20 {0} w99"),
             (large, 40, 40, 50, "one answer, twice, with a quota of 50 each", "w99 p1,50 p1,50"),
             (large, 40, 40, 0, "no allowance, a page", "w99 p1,50"),
             (large, 40, 39, 500, "one credit too few, much allowance", "w99 p1,50"),
             (large, 0, 0, end, "all of the search in one page", "p9999,99999"))
    print(f"the search of nine transitions is {nine.query} from {nine.first}, and the other one has {end}")
    print("what is done | credit | allowance | a page is charged | made again | new | transitions that GHC counted | last seen | text to store")
    for (of, number, credit, many, what, doings), way in product(loads, WAYS):
        for (one, other), policy in product(PAIRS, ("-", str(of.first))):
            done = doings.format(one, other)
            want = expected(way, of, number, credit, many, done)
            text, entries = d.profiled(program, f"{way} {credit} {many} {one} 90 {policy} {v.words(of.query)} {of.text(number)} {done}")
            made = entries - want.requests
            if text != want.text(of, way) or made != want.replayed + want.paged or want.replayed > credit or want.paged > many:
                fail(f"{what}, {one}{other}, {credit}, {many}, {way}: {made} transitions, {text[-300:]!r}; expected {want}")
        if way == MADE or want.lines != expected(MADE, of, number, credit, many, done).lines:
            print(f"{what} | {credit} | {many} | {WAYS[way]} | {want.replayed} | {want.paged} | {made} | {want.lines[-1].rsplit(' | ', 2)[0]} | {'none' if want.stored is None else want.stored}")
    of, number, credit, many, _, doings = loads[3]
    if expected(BY_QUOTA, of, number, credit, many, doings).paged >= expected(MADE, of, number, credit, many, doings).paged:
        fail("the wrong account isn't found")
    text, entries = d.profiled(program, f"p 99 99 l 90 {nine.first + 1} {v.words(nine.query)} {nine.text(9)} w9 p1,9")
    if (text, entries) != ("other first limit\n", 0):
        fail(f"a refused text starts a search: {text!r}, {entries}")
    print("a refused text: no transition")


# 6 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
FREQUENT: Final = ("-G1", "-A256k", "-F0.1")        # every collection sees all live data; not timed


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query = (1, 120, 120, 60)
    number = int(v.ran(saved, [f"n l {v.words(query)} 0 p8,999999"]).split("|")[1].split()[0])
    text = v.Place(print_, query, 0, number).text()
    small = " ".join(["p1,1"] * 5000)
    asked: dict[tuple[str, str, str], str] = {}
    for store, other in (("l", "c"), ("c", "l")):
        for what, many, doings in (("opened, a page of 1", 1, f"w{number} p1,1"), ("5,000 pages of 1", 5000, f"w{number} {small}"),
                                   ("the same, then a move", 5000, f"w{number} {small} {other} w{2 * number}"), ("a page of 50,000", 50000, f"w{number} p9999,50000")):
            rest = f"{store} 90 - {v.words(query)} {text} {doings}"
            asked[what, store, "no allowance (CA24O)"] = f"f {3 * number} 0 {rest}"
            asked[what, store, f"allowance {many}"] = f"p {3 * number} {many} {rest}"
        asked["the same page, half allowed", store, "allowance 25000"] = f"p {3 * number} 25000 {store} 90 - {v.words(query)} {text} w{number} p9999,50000"
    times: dict[tuple[str, str, str], list[float]] = {key: [] for key in asked}
    allocated, last, rows = dict[tuple[str, str, str], float](), dict[tuple[str, str, str], str](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            allocated[key], last[key] = sample.allocated, sample.output.splitlines()[-2].split(" | ", 1)[-1] if "| " in sample.output.splitlines()[-2] else ""
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"the number is {number}; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
             "what is done | store | client | median ms (least to most) | allocated MB | most live MB | the last line ends with"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], FREQUENT).live
        lines.append(f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.1f} | {last[key].replace(' | ', ', ')}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("what is done", "store", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA26H/Right", "CA26H/Quota", "CA26H/Controls", *o.PROOFS)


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
        for part in ("src", "clients", "saved", "ca24o", "ca26h"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, funded, program = build(root, "saved", "saved-out"), build(root, "ca24o", "funded-out"), build(root, "ca26h", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        texts(program, funded, saved, print_)
        refusals(program, saved, print_)
        counts(build(root, "ca26h", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
