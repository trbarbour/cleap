#!/usr/bin/env python3
"""Step CA28I: saved searches whose pages may be vetoed after they were made, compiled (doc/trace/CA28I.md). Run by hand; the study's
check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28i/run.py check'               # parts 1 to 5
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28i/run.py measure DIRECTORY'   # part 6: raw.csv and measured.txt

The transitions of a coin search are read from Saved's own compiled client, one page of one transition after the other
(ca24o/run.py), and the texts are written by the second implementation in saved/run.py. The model here judges the pages.

1. Random events with four kinds of admission, texts of numbers in range and past the end, all pairs of stores, many credits and
   allowances: the client prints what is expected, with both charges, and the text to store at the end. No model run attempts more new
   transitions than its allowance.
2. CA26H's opening, asked only for the admitted pages, each with the quota that was left then, and with an allowance for these
   alone, prints the same pages and the same text at the end.
3. With vetoes at random until the search ends, the pages passed on give all answers in order, each once, over moves and over new
   processes that open the last text. The client that goes on after a veto loses some.
4. No proof is compiled into the client. GHC counts, in a build without its optimiser, the transitions of both stores' searches: they
   are the two charges, vetoed pages included. The client that pays vetoed pages back exceeds its allowance.
5. A replay doesn't keep the session that it replaces, and small pages keep little: live data beside CA26H's opening.
6. Time, allocation and live data beside CA26H's opening, printed by the same means. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import shutil
import statistics
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("ca26h", HERE / "ca26h" / "run.py")
assert spec and spec.loader
h = importlib.util.module_from_spec(spec)
sys.modules["ca26h"] = h
spec.loader.exec_module(h)
o, v, d, m = h.o, h.v, h.d, h.m     # coin searches, Saved's second implementation, CA23D's counting, CA21A's samples
PAIRS: Final = h.PAIRS
JUDGED, REPAID, GONE_ON, FREE = "mbgf"
HUGE: Final = 10 ** 30


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28i: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass
class Told:
    lines: list[str] = field(default_factory=list)
    admitted: list[str] = field(default_factory=list)       # the events that were passed on, with the quotas that were left
    said: list[str] = field(default_factory=list)           # and their lines
    replayed: int = 0
    attempted: int = 0
    lost: int = 0
    vetoes: int = 0
    requests: int = 0
    stored: int | None = None

    def text(self, of: "o.Search") -> str:     # type: ignore[name-defined]
        return "".join(f"{line}\n" for line in [*self.lines, self.last(of)])

    def last(self, of: "o.Search") -> str:     # type: ignore[name-defined]
        return "no text" if self.stored is None else of.text(self.stored)


def expected(way: str, of: "o.Search", number: int, credit: int, allowance: int, doings: str) -> Told:     # type: ignore[name-defined]
    missing, refused, told, end = number, False, Told(), len(of.made)
    for word in doings.split():
        again = new = 0
        line, kept, admitted = "", number, True
        clipped = word
        if word[0] in "pvns":
            wanted, asked = map(int, word[1:].split(","))
            quota = min(asked, allowance)
            clipped = f"p{wanted},{quota}"
            answers = list[str]()
            status = ""
            if not missing:
                while len(answers) < wanted and new < quota and number < end:
                    answers += of.made[number]
                    number, new = number + 1, new + 1
                told.requests += 1
                status = "exhausted" if number == end else "out of pages" if asked > allowance and len(answers) < wanted else "cut"
                line = "".join(f"{a} " for a in answers) + f"| {number} {status}"
            admitted = way == FREE or word[0] == "p" or (word[0] == "n" and (missing > 0 or answers != [])) or (word[0] == "s" and status != "out of pages")
            if not admitted:
                number = number if way == GONE_ON else kept
                told.vetoes, told.lost = told.vetoes + 1, told.lost + new
            allowance -= 0 if way == REPAID and not admitted else new
        elif word[0] == "w" and missing and not refused:
            while again < int(word[1:]) and credit and missing and number - missing < end:
                again, credit, missing = again + 1, credit - 1, missing - 1
            refused = missing > 0 and number - missing >= end
            told.requests += 1
        elif word in ("l", "c") and not refused:
            missing = number
        shown = "no such number" if refused else "there" if not missing else f"suspended {missing}" if credit else f"out of credit {missing}"
        told.replayed, told.attempted = told.replayed + again, told.attempted + new
        told.lines.append(f"{(line or shown) if admitted else 'vetoed'} | {again} | {new}")
        if admitted:
            told.admitted.append(clipped)
            told.said.append(told.lines[-1])
    told.stored = None if missing or refused else number
    return told


# 1 to 3 -------------------------------------------------------------------------------------------------------------------------

SEEN: Final = ("exhausted", "cut", "out of pages", "there", "suspended", "out of credit", "no such number", "no text", "vetoed")


def random_events(rng: random.Random, end: int, one: str, other: str, many: int) -> str:
    def page() -> str:
        return f"{rng.choice('pvns')}{rng.randrange(3)},{rng.choice((rng.randrange(9), rng.randrange(9), 9999))}"
    return " ".join(rng.choice((f"w{rng.randrange(end + 2)}", "w9999", rng.choice((one, other)), page(), page(), page(), page())) for _ in range(many))


def passed_on(lines: list[str]) -> list[str]:
    """The answers on the lines of pages: `<answers> | <number> <status> | <made again> | <new>`."""
    return [a for line in lines[:-1] if line.count("|") == 3 for a in line.split("|")[0].split()]


def texts(program: Path, saved: Path, print_: int) -> None:
    rng, work = random.Random(28), list[tuple[str, str]]()
    seen, last_unit, last_page = dict.fromkeys(SEEN, 0), 0, 0
    searches = [o.search(saved, print_, query, first) for query, first in product(o.QUERIES, (0, 3))]
    for of in searches:
        end = len(of.made)
        for number, (one, other), policy in product(sorted({0, 1, end // 2, end - 1, end, end + 1}), PAIRS, ("-", str(of.first))):
            near = min(number, end)
            for credit, many in product(sorted({max(near - 1, 0), 2 * near, HUGE}), (0, 1, 3, max(end - near, 0), 3 * end, HUGE)):
                doings = f"w9999 {random_events(rng, end, one, other, 10)}"
                rest = f"{one} 90 {policy} {v.words(of.query)} {of.text(number)}"
                want = expected(JUDGED, of, number, credit, many, doings)
                if want.replayed > credit or want.attempted > many or sum(line.startswith("vetoed") and not line.endswith("| 0") for line in want.lines) > many:
                    fail(f"the model does too much: {want}")
                work.append((f"m {credit} {many} {rest} {doings}", want.text(of)))
                # part 2: the pages that were admitted, for what they alone need
                alone = "".join(f"{line.replace('out of pages', 'cut')}\n" for line in want.said) + want.last(of) + "\n"
                work.append((f"f {credit} {want.attempted - want.lost} {rest} {' '.join(want.admitted)}", alone))
                lines = [line for line in want.lines if line.startswith("vetoed")]
                last_unit += want.attempted == many > 0 and bool(lines)
                last_page += any(w[0] in "vns" and line.startswith("vetoed") and not line.endswith("| 0") and other_.startswith("|") and "exhausted" in other_
                                 for w, line, other_ in zip(doings.split(), want.lines, expected(FREE, of, number, credit, many, doings).lines))
                for what in seen:
                    seen[what] += what in want.text(of)

    def compare(item: tuple[str, str]) -> None:
        if (got := v.ran(program, [item[0]])) != item[1]:
            fail(f"{item[0]}: prints {got!r}; expected {item[1]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    if min(*seen.values(), last_unit, last_page) < 50:
        fail(f"the texts hardly reach some case: {seen}, {last_unit}, {last_page}")
    print(f"texts: {len(work)} runs printed what is expected, half of them of CA26H's opening on the admitted events alone; runs that show each verdict: {seen}")
    print(f"in {last_unit} of them the last unit of the allowance was spent and a page vetoed")

    vetoes = openings = losing = 0
    for of, (one, other), _ in product(searches, PAIRS, range(3)):
        number, text, answers, wrong = 0, of.text(0), list[str](), list[str]()
        end = len(of.made)
        while number < end:                         # a new process for each part
            doings = f"w9999 {random_events(rng, end, one, other, 12)} w9999"
            want = expected(JUDGED, of, number, HUGE, HUGE, doings)
            shown = v.ran(program, [f"m {HUGE} {HUGE} {one} 90 {of.first} {v.words(of.query)} {text} {doings}"]).splitlines()
            lost = v.ran(program, [f"g {HUGE} {HUGE} {one} 90 {of.first} {v.words(of.query)} {text} {doings}"]).splitlines()
            answers += passed_on(shown)
            wrong += passed_on(lost)
            vetoes, openings, text = vetoes + want.vetoes, openings + 1, shown[-1]
            number = want.stored if want.stored is not None else fail("the last text is missing")
            if text != of.text(number):
                fail(f"another text: {text}")
        if answers != [a for made in of.made for a in made]:
            fail(f"with vetoes there are other answers: {answers}")
        losing += wrong != answers
    if losing < 20 or vetoes < 500:
        fail(f"the wrong client is hardly found: {losing}, {vetoes}")
    print(f"all answers: {openings} openings, one after the other, with {vetoes} vetoes, gave all answers of {12 * len(searches)} searches in order; the client that goes on after a veto gave others in {losing}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = o.search(saved, print_, (1, 5, 5, 3), 0)
    end = len(of.made)
    loads = ((40, 40, 60, "from 40, a page of 20 vetoed, and again", "w99 v99,20 p99,20"),
             (40, 40, 30, "the same with an allowance of 30", "w99 v99,20 p99,20"),
             (40, 80, 60, "the same with a move between", "w99 v99,20 {1} w99 p99,20"),
             (0, 0, 50, "pages of 20 from 0, all six vetoed", " ".join(["v99,20"] * 6)),
             (0, 0, 0, "the same without an allowance", " ".join(["v99,20"] * 6)),
             (end - 5, end, 10, "the last page of 5 vetoed, and again", "w999 v99,99 p99,99"))
    print(f"the search of {of.query} has {end} transitions")
    print("what is done | credit | allowance | a vetoed page is | made again | new | of them vetoed | transitions that GHC counted | text for")
    for (number, credit, many, what, doings), way in product(loads, (JUDGED, REPAID)):
        results = set()
        for one, other in PAIRS:
            done = doings.format(one, other)
            want = expected(way, of, number, credit, many, done)
            text, entries = d.profiled(program, f"{way} {credit} {many} {one} 90 - {v.words(of.query)} {of.text(number)} {done}")
            made = entries - want.requests
            results.add((want.replayed, want.attempted, want.lost, made, want.stored))
            if text != want.text(of) or made != want.replayed + want.attempted:
                fail(f"{what}, {one}{other}, {way}: {made} transitions, {text[-300:]!r}; expected {want}")
        if len(results) != 1 or (way == JUDGED and want.attempted > many):
            fail(f"{what}: {results}")
        if way == JUDGED or want.attempted > many:
            print(" | ".join(map(str, (what, credit, many, "charged" if way == JUDGED else "paid back (wrong)", *results.pop()))))


# 5 and 6 ------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
FREQUENT: Final = h.FREQUENT                        # every collection sees all live data; not timed
QUERY: Final = (1, 120, 120, 60)


def number_of(saved: Path) -> int:
    return int(v.ran(saved, [f"n l {v.words(QUERY)} 0 p8,999999"]).split("|")[1].split()[0])


def memory(program: Path, saved: Path, print_: int) -> None:
    number = number_of(saved)
    for store in "lc":
        rest = f"{number} {HUGE} {store} 90 - {v.words(QUERY)} {v.Place(print_, QUERY, 0, number).text()} w{number}"
        for what, doings in (("a replay", "p1,1"), ("50 pages of 1,000", " ".join(["p9999,1000"] * 50))):
            free, judged = (m.sampled(program, f"{way} {rest} {doings}", FREQUENT).live for way in (FREE, JUDGED))
            if judged > free + 5:
                fail(f"{what}, {store}: {judged} MB are live, and in CA26H's opening {free}")
    print(f"memory: neither a replay of {number} transitions nor pages of 1,000 after it keep 5 MB more than in CA26H's opening")


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    number = number_of(saved)
    text = v.Place(print_, QUERY, 0, number).text()
    asked: dict[tuple[str, str, str], str] = {}
    for store in "lc":
        for what, page, times_ in (("a replay, a page of 1", "1,1", 1), ("5,000 pages of 1", "1,1", 5000), ("50 pages of 1,000", "9999,1000", 50), ("a page of 50,000", "9999,50000", 1)):
            start = f"{number} {HUGE} {store} 90 - {v.words(QUERY)} {text} w{number} "
            asked[what, store, "CA26H, not judged"] = f"{FREE} {start}" + " ".join([f"p{page}"] * times_)
            asked[what, store, "all admitted"] = f"{JUDGED} {start}" + " ".join([f"p{page}"] * times_)
            asked[what, store, "all vetoed"] = f"{JUDGED} {start}" + " ".join([f"v{page}"] * times_)
    times: dict[tuple[str, str, str], list[float]] = {key: [] for key in asked}
    allocated, sums, rows = dict[tuple[str, str, str], float](), dict[tuple[str, str, str], int](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            allocated[key], sums[key] = sample.allocated, sum(int(line.rsplit(" | ", 1)[1]) for line in sample.output.splitlines()[:-1])
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    begin = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"the number is {number}; the start of a process takes {statistics.median(begin):.0f} ms ({min(begin):.0f} to {max(begin):.0f})",
             "what is done | store | client | median ms (least to most) | allocated MB | most live MB | new transitions"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], FREQUENT).live
        lines.append(f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.1f} | {sums[key]}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("what is done", "store", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA28I/Right", "CA28I/Controls", *h.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca28i"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = h.build(root, "saved", "saved-out"), h.build(root, "ca28i", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        memory(program, saved, print_)
        texts(program, saved, print_)
        counts(h.build(root, "ca28i", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
