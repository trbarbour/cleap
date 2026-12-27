#!/usr/bin/env python3
"""Step CA25I: many openings of saved searches paid from one credit and one input, compiled (doc/trace/CA25I.md). Run by hand; the
study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca25i/run.py check'               # parts 1 to 3
    nix-shell agda/toolchain.nix --run 'python3 agda/ca25i/run.py measure DIRECTORY'   # part 4: raw.csv and measured.txt

The transitions of a coin search are read from Saved's own compiled client, one page of one transition after the other. Texts are
written and judged by the second implementation in saved/run.py. The model below adds two balances and the open places.

1. Random callers: openings of good, repeated, damaged and too long texts, interleaved with work, pages, moves, texts and closings,
   for all pairs of stores and with credits and inputs that suffice or don't. The client prints what the model expects.
2. No proof is compiled into the client.
3. GHC counts, in a build without its optimiser, the transitions of both stores' searches and the symbols looked at by the check of the
   length. They are the charges and the pages' transitions, and the symbols charged. A desk that gives each opening the credit anew
   is found by its text and by the count.
4. Time, allocation and live data. No threshold.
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
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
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
    sys.exit(f"ca25i: {message}")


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


@dataclass(frozen=True)
class Open:
    of: Search
    text: str
    limit: int = 90
    first: int | None = None        # the one that the caller insists on
    store: str = "l"

    def word(self) -> str:
        return f"o {self.store} {self.limit} {'-' if self.first is None else self.first} {v.words(self.of.query)} {self.text}"


@dataclass(frozen=True)
class Tell:
    place: int
    event: str

    def word(self) -> str:
        return f"t {self.place} {self.event}"


@dataclass(frozen=True)
class Text:
    place: int

    def word(self) -> str:
        return f"s {self.place}"


@dataclass(frozen=True)
class Close:
    place: int

    def word(self) -> str:
        return f"x {self.place}"


Command = Open | Tell | Text | Close


def request(way: str, credit: int, symbols: int, commands: list[Command]) -> str:
    return " ".join((way, str(credit), str(symbols), *(c.word() for c in commands)))


@dataclass
class Session:
    of: Search
    number: int
    missing: int
    refused: bool = False


@dataclass
class Told:
    lines: list[str] = field(default_factory=list)
    replayed: int = 0
    read: int = 0
    looked: int = 0             # at how many ends of texts or symbols the check of the length looks
    paged: int = 0
    requests: int = 0           # that were made of a store's search

    @property
    def text(self) -> str:
        return "".join(f"{line}\n" for line in self.lines)


def expected(way: str, credit: int, symbols: int, commands: list[Command]) -> Told:
    given, places, told = credit, list[Session | None](), Told()

    def event(s: Session, word: str) -> tuple[str, int]:
        nonlocal credit
        cost, end = 0, len(s.of.made)
        if word[0] == "p" and not s.missing:
            wanted, quota = map(int, word[1:].split(","))
            answers, start = list[str](), s.number
            while len(answers) < wanted and s.number - start < quota and s.number < end:
                answers += s.of.made[s.number]
                s.number += 1
            told.paged += s.number - start
            told.requests += 1
            return "".join(f"{a} " for a in answers) + f"| {s.number} {'cut' if s.number < end else 'exhausted'}", 0
        if word[0] == "w" and s.missing and not s.refused:
            while cost < int(word[1:]) and credit and s.missing and s.number - s.missing < end:
                cost, credit, s.missing = cost + 1, credit - 1, s.missing - 1
            s.refused = s.missing > 0 and s.number - s.missing >= end
            told.requests += 1
        elif word in ("l", "c") and not s.refused:
            s.missing = s.number
        return "no such number" if s.refused else "there" if not s.missing else f"suspended {s.missing}" if credit else f"out of credit {s.missing}", cost

    for c in commands:
        cost = read = 0
        if isinstance(c, Open):
            credit = given if way == "c" else credit
            read, fits = min(len(c.text), c.limit, symbols), len(c.text) <= min(c.limit, symbols)
            told.looked += 2 * (read + 1) if fits else read + 1         # Saved's `admit` checks the length again
            if fits:
                line = v.judged(c.of.print_, c.of.query, c.limit, c.first, c.text)
                if line.startswith("admitted"):
                    first, number = map(int, line.split()[1:])
                    if first != c.of.first:
                        fail("the model has the transitions of another first limit")
                    line = f"opened {len(places)} {number}"
                    places.append(Session(c.of, number, number))
            else:
                line = "out of input" if symbols < c.limit else "too long"
            symbols -= read
        elif c.place >= len(places) or (s := places[c.place]) is None:
            line = "nobody"
        elif isinstance(c, Close):
            places[c.place], line = None, "closed"
        elif isinstance(c, Text):
            line = "no text" if s.missing or s.refused else s.of.text(s.number)
        else:
            line, cost = event(s, c.event)
        told.replayed += cost
        told.read += read
        told.lines.append(f"{line} | {cost} | {read}")
    return told


# 1 ------------------------------------------------------------------------------------------------------------------------------

QUERIES: Final[tuple[Coins, ...]] = ((1, 0, 0, 0), (1, 1, 1, 0), (1, 4, 3, 2), (1, 5, 5, 3), (2, 3, 2, 2))
KINDS: Final = ("opened", "exhausted", "there", "suspended", "out of credit", "no such number", "no text", "closed", "nobody", "out of input",
                "too long", "malformed", "damaged", "other query", "other first limit", "other format")


def caller(rng: random.Random, searches: list[Search], pair: tuple[str, str]) -> list[Command]:
    commands, texts, opened = list[Command](), list[tuple[Search, str]](), 0
    for _ in range(rng.randrange(8, 30)):
        if not opened or rng.random() < 0.3:
            if texts and rng.random() < 0.4:                    # the same text again
                of, text = rng.choice(texts)
            else:
                of = rng.choice(searches)
                end = len(of.made)
                text = of.text(rng.choice((0, 1, end // 2, end - 1, end, end + 1, 10 ** 12)))
                texts.append((of, text))
            limit, first = 90, rng.choice((None, None, of.first))
            match rng.randrange(12):
                case 0: text = rng.choice(rng.choice([others for others in v.damaged(text).values() if others]))
                case 1: text = rng.choice([other for other in searches if other.query != of.query]).text(3)
                case 2: limit = rng.randrange(len(text) + 1)
                case 3: first = of.first + 1
                case 4: text = v.Place(of.print_, of.query, of.first, 3, 2).text()
            commands.append(Open(of, text, limit, first, rng.choice(pair)))
            opened += 1
        else:
            place, end = rng.randrange(opened + 1), 60
            commands.append(rng.choice((Tell(place, f"w{rng.randrange(end)}"), Tell(place, "w9999"), Tell(place, rng.choice(pair)), Tell(place, f"p{rng.randrange(3)},{rng.randrange(9)}"),
                                        Tell(place, "p1,9999"), Text(place), Close(place) if rng.random() < 0.5 else Tell(place, "w9999"))))
    return commands


def callers(program: Path, saved: Path, print_: int) -> None:
    rng = random.Random(25)
    searches = [search(saved, print_, query, first) for query, first in product(QUERIES, (0, 3))]
    work, seen, overspent = list[tuple[str, str]](), dict.fromkeys(KINDS, 0), 0
    for i in range(2400):
        commands = caller(rng, searches, PAIRS[i % 4])
        free = expected("b", 10 ** 30, 10 ** 30, commands)
        for credit, symbols in ((10 ** 30, 10 ** 30), (free.replayed, free.read), (rng.randrange(free.replayed + 1), 10 ** 30), (free.replayed // 2, rng.randrange(free.read + 1))):
            told = expected("b", credit, symbols, commands)
            if told.replayed > credit or told.read > symbols:
                fail("the model spends more than it has")
            overspent += expected("c", credit, symbols, commands).replayed > credit
            work.append((request("b", credit, symbols, commands), told.text))
            for what in seen:
                seen[what] += what in told.text

    def compare(item: tuple[str, str]) -> None:
        if (got := v.ran(program, [item[0]])) != item[1]:
            fail(f"{item[0]}: prints {got!r}; expected {item[1]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    if min(seen.values()) < 50 or not overspent:
        fail(f"the callers hardly reach some verdict: {seen}, {overspent}")
    print(f"callers: {len(work)} runs printed what is expected, of 2,400 callers; runs that show each verdict: {seen}")
    print(f"the credit anew for each opening would overspend in {overspent} of them")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def counted(program: Path, asked: str) -> tuple[str, int, int]:
    """What is printed, the entries of the two searches, and the entries of Saved's check of the length."""
    text, entries = d.profiled(program, asked)
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()
    found = [re.match(r"\s*du?_within_\d+\s+MAlonzo\.Code\.Saved\.Header\s.*?\s(\d+)\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
    return text, entries, sum(int(match[2]) for match in found if match)


def abandoned(of: Search, number: int, times: int, work: int, pair: tuple[str, str]) -> list[Command]:
    """The same text opened again and again, and left before its number is reached."""
    return [c for i in range(times) for c in (Open(of, of.text(number), store=pair[i % 2]), Tell(i, f"w{work}"), Close(i))]


def counts(program: Path, saved: Path, print_: int) -> None:
    of = search(saved, print_, (1, 5, 5, 3), 0)
    end, good = len(of.made), of.text(40)
    bad = good[:-2] + ("1" if good[-2] != "1" else "2") + "."
    if v.judged(print_, of.query, 90, None, bad) != "damaged":
        fail("the text isn't damaged")
    loads: list[tuple[str, int, int, Callable[[tuple[str, str]], list[Command]]]] = [
        (f"number {end + 1}, one past the end, opened five times", 2 * end + 7, 10 ** 6, lambda p: [c for i in range(5) for c in (Open(of, of.text(end + 1), store=p[i % 2]), Tell(i, "w9999"))]),
        ("number 40, opened ten times and left after 39", 100, 10 ** 6, lambda p: abandoned(of, 40, 10, 39, p)),
        ("ten damaged texts, a good one, a page", 40, 10 ** 6, lambda p: [Open(of, bad)] * 10 + [Open(of, good, store=p[0]), Tell(0, "w99"), Tell(0, "p1,99")]),
        ("one kept open while another is opened, left and closed, a page of the first", 79, 10 ** 6,
         lambda p: [Open(of, good, store=p[0]), Tell(0, "w20"), Open(of, good, store=p[1]), Tell(1, "w39"), Close(1), Tell(0, "w99"), Tell(0, "p1,99")]),
        ("the input for two texts and a half, four opened", 80, 5 * len(good) // 2, lambda p: [Open(of, good, store=p[i % 2]) for i in range(4)] + [Tell(0, "w99"), Tell(1, "w99")]),
        ("a text of 3,000 symbols with the limit 90, five times", 80, 10 ** 6, lambda p: [Open(of, good * (3000 // len(good)))] * 5)]
    print(f"the search {of.query} from 0 has {end} transitions, and the text of number 40 has {len(good)} symbols")
    print("what is done | credit | input | balance | charges | transitions of pages | transitions that GHC counted | symbols charged | calls of the length check")
    for (what, credit, symbols, doings), way in product(loads, "bc"):
        results = set()
        for pair in PAIRS:
            commands = doings(pair)
            want = expected(way, credit, symbols, commands)
            text, entries, looked = counted(program, request(way, credit, symbols, commands))
            made = entries - want.requests
            results.add((want.replayed, want.paged, made, want.read, looked))
            if text != want.text or made != want.replayed + want.paged or looked != want.looked or (way == "b" and want.replayed > credit) or want.read > symbols:
                fail(f"{what}, {pair}, {way}: {made} transitions, {looked} calls, {text[-300:]!r}; expected {want}")
        if len(results) != 1:
            fail(f"{what}: the stores differ: {results}")
        charges, paged, made, read, looked = results.pop()
        if way == "b" or charges > credit:
            print(f"{what} | {credit} | {symbols} | {'one' if way == 'b' else 'the credit anew for each opening'} | {charges} | {paged} | {made} | {read} | {looked}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
FREQUENT: Final = ("-G1", "-A256k", "-F0.1")        # every collection sees all live data; not timed


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query: Coins = (1, 120, 120, 60)
    number = int(v.ran(saved, [f"n l {v.words(query)} 0 p8,999999"]).split("|")[1].split()[0])
    of = Search(query, 0, print_, ())               # the model isn't run here
    text = of.text(number)
    asked: dict[tuple[str, str], str] = {("nothing (the start of the process)", "0"): request("b", 0, 0, [])}
    for store in "lc":
        name = {"l": "lists", "c": "compressed"}[store]
        kept = [c for i in range(10) for c in (Open(of, text, store=store), Tell(i, f"w{number}"))]
        left = [c for i in range(10) for c in (Open(of, text, store=store), Tell(i, f"w{number}"), Close(i))]
        asked |= {(f"{name}: one opening", "1"): request("b", number, 10 ** 6, kept[:2] + [Text(0)]),
                  (f"{name}: ten openings, each closed", "10"): request("b", 10 * number, 10 ** 6, left),
                  (f"{name}: ten openings, all kept", "10"): request("b", 10 * number, 10 ** 6, kept + [Text(i) for i in range(10)]),
                  (f"{name}: ten openings, each closed", "2"): request("b", 2 * number, 10 ** 6, left),
                  (f"{name}: ten openings, the credit of 2 anew for each", "2"): request("c", 2 * number, 10 ** 6, left)}
    asked |= {("5,000 damaged texts", "1"): request("b", number, 10 ** 6, [Open(of, text[:-2] + ("1" if text[-2] != "1" else "2") + ".")] * 5000)}
    charged: dict[tuple[str, str], tuple[int, int]] = {}
    times: dict[tuple[str, str], list[float]] = {key: [] for key in asked}
    allocated, rows = dict[tuple[str, str], float](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            shown = [line.rsplit(" | ", 2) for line in sample.output.splitlines()]
            if any(len(line) != 3 for line in shown):
                fail(f"{key}: prints {sample.output[-200:]!r}")
            charged[key] = sum(int(line[1]) for line in shown), sum(int(line[2]) for line in shown)
            allocated[key] = sample.allocated
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    lines = [f"the number is {number}, the text has {len(text)} symbols, the credit is given in multiples of the number",
             "what is done | credit | median ms (least to most) | allocated MB | most live MB | transitions charged | symbols charged"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], FREQUENT).live
        lines.append(f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.1f} | {charged[key][0]} | {charged[key][1]}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("what is done", "credit", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA25I/Right", "CA25I/Controls", "CA23D/Within", "CA23D/Controls", *v.PROOFS)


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
        for part in ("src", "clients", "saved", "ca25i"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = build(root, "saved", "saved-out"), build(root, "ca25i", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        callers(program, saved, print_)
        counts(build(root, "ca25i", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
