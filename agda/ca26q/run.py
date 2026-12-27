#!/usr/bin/env python3
"""Step CA26Q: many saved searches that share one credit, with a reservation for each, compiled (doc/trace/CA26Q.md). Run by hand; the
study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca26q/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca26q/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

The transitions of a coin search are read from Saved's own compiled client, and the callers are made as in ca25i/run.py. The model below
has the free credit, the input, the slots, the commands, and for each open search what is missing.

1. Random callers with several searches open at a time, all pairs of stores, both policies, and limits that suffice or don't. The client
   prints what the model expects.
2. With the reservation no search is ever out of credit, and each that is left replaying comes to a verdict by one call at the end.
   With the shared credit many don't.
3. No proof is compiled into the client.
4. GHC counts, in a build without its optimiser, the transitions of both walks and both stores' searches. They are the charges and the
   pages' transitions.
5. Time, allocation and live data beside CA25I's desk. No threshold.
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
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("ca25i", HERE / "ca25i" / "run.py")
assert spec and spec.loader
i = importlib.util.module_from_spec(spec)
sys.modules["ca25i"] = i
spec.loader.exec_module(i)          # commands, callers, and the transitions of a coin search
v, m = i.v, i.m                     # Saved's second implementation of the text, and CA21A's samples
Open, Tell, Text, Close = i.Open, i.Tell, i.Text, i.Close
PAIRS: Final = i.PAIRS
RESERVING, SHARING = "rs"
WAYS: Final = {RESERVING: "reserving", SHARING: "sharing"}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca26q: {message}")


def request(way: str, credit: int, symbols: int, slots: int, most: int, commands: list["i.Command"]) -> str:      # type: ignore[name-defined]
    return " ".join((way, str(credit), str(symbols), str(slots), str(most), *(c.word() for c in commands)))


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass
class Told:
    lines: list[str] = field(default_factory=list)
    replayed: int = 0
    read: int = 0
    paged: int = 0
    requests: int = 0           # walks and pages
    free: int = 0
    names: int = 0
    replaying: list[int] = field(default_factory=list)          # those that are left so at the end
    most_open: int = 0

    @property
    def text(self) -> str:
        return "".join(f"{line}\n" for line in self.lines)


def expected(way: str, credit: int, symbols: int, slots: int, most: int, commands: list["i.Command"]) -> Told:    # type: ignore[name-defined]
    free, table, told = credit, dict[int, i.Session](), Told()

    def part(s: "i.Session") -> int:                              # type: ignore[name-defined]
        return s.missing if way == RESERVING and not s.refused else 0

    def event(s: "i.Session", word: str) -> tuple[str, int]:      # type: ignore[name-defined]
        nonlocal free
        have, cost, end, line = free + part(s), 0, len(s.of.made), ""
        if word[0] == "p" and not s.missing:
            wanted, quota = map(int, word[1:].split(","))
            answers, start = list[str](), s.number
            while len(answers) < wanted and s.number - start < quota and s.number < end:
                answers += s.of.made[s.number]
                s.number += 1
            told.paged += s.number - start
            told.requests += 1
            line = "".join(f"{a} " for a in answers) + f"| {s.number} {'cut' if s.number < end else 'exhausted'}"
        elif word[0] == "w" and s.missing and not s.refused:
            while cost < int(word[1:]) and have and s.missing and s.number - s.missing < end:
                cost, have, s.missing = cost + 1, have - 1, s.missing - 1
            s.refused = s.missing > 0 and s.number - s.missing >= end
            told.requests += 1
        elif word in ("l", "c") and not s.refused:
            if s.missing <= have < s.number:
                line = f"declined {s.number} {have}"
            else:
                s.missing = s.number
        free = have - part(s)
        return line or ("no such number" if s.refused else "there" if not s.missing else f"suspended {s.missing}" if have else f"out of credit {s.missing}"), cost

    for at, c in enumerate(commands):
        cost = read = 0
        if at == most:
            told.lines.append("out of commands | 0 | 0")
            break
        if isinstance(c, Open):
            if len(table) == slots:
                line = "no slot"
            else:
                read = min(len(c.text), c.limit, symbols)
                if len(c.text) <= min(c.limit, symbols):
                    line = v.judged(c.of.print_, c.of.query, c.limit, c.first, c.text)
                    if line.startswith("admitted"):
                        first, number = map(int, line.split()[1:])
                        if first != c.of.first:
                            fail("the model has the transitions of another first limit")
                        if number > free:
                            line = f"unfunded {number} {free}"
                        else:
                            line = f"opened {told.names} {number}"
                            table[told.names] = i.Session(c.of, number, number)
                            free -= part(table[told.names])
                            told.names += 1
                else:
                    line = "out of input" if symbols < c.limit else "too long"
                symbols -= read
        elif (s := table.get(c.place)) is None:
            line = "nobody"
        elif isinstance(c, Close):
            free, line = free + part(s), "closed"
            del table[c.place]
        elif isinstance(c, Text):
            line = "no text" if s.missing or s.refused else s.of.text(s.number)
        else:
            line, cost = event(s, c.event)
        told.replayed += cost
        told.read += read
        told.most_open = max(told.most_open, len(table))
        told.lines.append(f"{line} | {cost} | {read}")
        if told.replayed + free + sum(map(part, table.values())) != credit or free < 0:
            fail("the model's account doesn't add up")
    told.free = free
    told.replaying = [name for name, s in table.items() if s.missing and not s.refused]
    return told


# 1 and 2 ------------------------------------------------------------------------------------------------------------------------

KINDS: Final = ("opened", "exhausted", "there", "suspended", "no such number", "declined", "unfunded", "no slot", "out of commands", "no text", "closed", "nobody",
                "out of input", "too long", "malformed", "damaged", "other query", "other first limit", "other format")


def callers(program: Path, saved: Path, print_: int) -> None:
    rng = random.Random(26)
    searches = [i.search(saved, print_, query, first) for query, first in product(i.QUERIES, (0, 3))]
    work, seen, differ, decided, lost, tight = list[tuple[str, str]](), dict.fromkeys(KINDS, 0), 0, 0, 0, 0
    for n in range(2000):
        commands = i.caller(rng, searches, PAIRS[n % 4])
        free = expected(SHARING, 10 ** 30, 10 ** 30, 99, 10 ** 6, commands)
        for credit, symbols, slots, most in ((10 ** 30, 10 ** 30, 99, 10 ** 6), (rng.randrange(free.replayed + 200), 10 ** 30, 99, 10 ** 6), (rng.randrange(free.replayed + 200), 10 ** 30, 99, 10 ** 6),
                                             (free.replayed // 2 + 60, rng.randrange(free.read + 1), rng.randrange(4), rng.randrange(len(commands) + 2))):
            both = {way: expected(way, credit, symbols, slots, most, commands) for way in WAYS}
            differ += both[RESERVING].text != both[SHARING].text
            for way, told in both.items():
                if told.replayed > credit or told.read > symbols or told.most_open > slots or len(told.lines) > most + 1:
                    fail("the model exceeds a limit")
                work.append((request(way, credit, symbols, slots, most, commands), told.text))
                if most == 10 ** 6 and told.replaying:          # one call for each at the end
                    more = commands + [Tell(name, "w9999") for name in told.replaying]
                    end = expected(way, credit, symbols, slots, most, more)
                    verdicts = [line.split(" | ")[0] in ("there", "no such number") for line in end.lines[len(commands):]]
                    if way == RESERVING:
                        decided += len(verdicts)
                        tight += told.free == 0
                        if not all(verdicts):
                            fail("a reserved replay doesn't come to a verdict")
                    else:
                        lost += verdicts.count(False)
                    work.append((request(way, credit, symbols, slots, most, more), end.text))
            if "out of credit" in both[RESERVING].text:
                fail("a reserving desk is out of credit")
            for what in seen:
                seen[what] += what in both[RESERVING].text

    def compare(item: tuple[str, str]) -> None:
        if (got := v.ran(program, [item[0]])) != item[1]:
            fail(f"{item[0]}: prints {got!r}; expected {item[1]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    if min(*seen.values(), differ, decided, lost) < 50 or tight < 20:
        fail(f"the callers hardly reach some case: {seen}, {differ}, {decided}, {lost}, {tight}")
    print(f"callers: {len(work)} runs printed what is expected, of 2,000 callers; runs that show each verdict with the reservation: {seen}; the policies differ for {differ} inputs")
    print(f"promises: with the reservation all {decided} replays under way came to a verdict by one call at the end, {tight} times with nothing free before; with the shared credit {lost} didn't")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def profiled(program: Path, asked: str) -> tuple[str, int]:
    """What is printed, and the entries of the walks and of the stores' searches: one for each transition, and one for each request."""
    done = subprocess.run([str(program), "+RTS", "-p", "-RTS"], input=asked + "\n", cwd=program.parent, capture_output=True, text=True, timeout=300)
    if done.returncode != 0:
        fail(f"'{asked}' failed when profiled: {done.stderr[-300:]}")
    lines = (program.parent / "Main.prof").read_text().split("COST CENTRE")[-1].splitlines()
    names = r"(?:walk'(?:737|7580)'_\d+\s+MAlonzo\.Code\.CA25J\.Frugal|ask'45'counted\S*_\d+\s+MAlonzo\.Code\.CA2(?:0I|1A)\.Counting)"
    found = [re.match(rf"\s*du?_{names}\s.*?\s\d+\s+(\d+)\s+[\d.]+\s+[\d.]+\s+[\d.]+\s+[\d.]+\s*$", line) for line in lines]
    return done.stdout, sum(int(match[1]) for match in found if match)


def counts(program: Path, saved: Path, print_: int) -> None:
    of = i.search(saved, print_, (1, 5, 5, 3), 0)
    end = len(of.made)
    loads: list[tuple[str, int, int, Callable[[tuple[str, str]], list["i.Command"]]]] = [                          # type: ignore[name-defined]
        ("numbers 40 and 60: a move of the first, and then the second is opened", 100, 2,
         lambda p: [Open(of, of.text(40), store=p[0]), Tell(0, "w99"), Tell(0, p[1]), Open(of, of.text(60), store=p[1]), Tell(1, "w99"), Tell(0, "w99"), Tell(0, "p1,99")]),
        ("the same, the second opened before the move", 100, 2,
         lambda p: [Open(of, of.text(40), store=p[0]), Tell(0, "w99"), Open(of, of.text(60), store=p[1]), Tell(0, p[1]), Tell(1, "w99"), Tell(0, "w99"), Tell(0, "p1,99")]),
        (f"number {end + 1}, one past the end, opened five times and closed", 2 * end + 7, 1,
         lambda p: [c for n in range(5) for c in (Open(of, of.text(end + 1), store=p[n % 2]), Tell(n, "w9999"), Close(n))]),
        ("number 40, opened ten times, left after 9 and closed", 100, 1,
         lambda p: [c for n in range(10) for c in (Open(of, of.text(40), store=p[n % 2]), Tell(n, "w9"), Close(n))])]
    print(f"the search {of.query} from 0 has {end} transitions")
    print("what is done | credit | slots | policy | charges | transitions of pages | transitions that GHC counted | last seen")
    for (what, credit, slots, doings), way in product(loads, WAYS):
        results = set()
        for pair in PAIRS:
            commands = doings(pair)
            want = expected(way, credit, 10 ** 6, slots, 99, commands)
            text, entries = profiled(program, request(way, credit, 10 ** 6, slots, 99, commands))
            made = entries - want.requests
            results.add((want.replayed, want.paged, made, want.lines[-1].rsplit(" | ", 2)[0]))
            if text != want.text or made != want.replayed + want.paged or want.replayed > credit:
                fail(f"{what}, {pair}, {way}: {made} transitions, {text[-300:]!r}; expected {want}")
        if len(results) != 1:
            fail(f"{what}: the stores differ: {results}")
        print(" | ".join(map(str, (what, credit, slots, WAYS[way], *results.pop()))))


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
FREQUENT: Final = ("-G1", "-A256k", "-F0.1")        # every collection sees all live data; not timed


def measure(program: Path, before: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)

    def number_of(query: "i.Coins", page: str) -> int:           # type: ignore[name-defined]
        return int(v.ran(saved, [f"n l {v.words(query)} 0 {page}"]).split("|")[1].split()[0])
    few, many = (1, 120, 120, 60), (2, 60, 60, 60)
    number, large = number_of(few, "p8,999999"), number_of(many, "p99999,9999999") - 1
    of, dense = i.Search(few, 0, print_, ()), i.Search(many, 0, print_, ())           # the model isn't run here
    text = of.text(number)
    asked: dict[tuple[str, str, str], tuple[Path, str]] = {}
    for store in "lc":
        name = {"l": "lists", "c": "compressed"}[store]
        left = [c for n in range(10) for c in (Open(of, text, store=store), Tell(n, f"w{number}"), Close(n))]
        kept = [Open(of, text, store=store) for _ in range(10)] + [Tell(n, f"w{number}") for n in range(10)] + [Text(n) for n in range(10)]
        pages = [Open(of, text, store=store), Tell(0, f"w{number}")] + [Tell(0, "p1,1")] * 5000
        loads: dict[str, tuple[int, list["i.Command"]]] = {                          # type: ignore[name-defined]
            "one opening": (number, [Open(of, text, store=store), Tell(0, f"w{number}"), Text(0)]),
            "ten openings, each closed": (10 * number, left), "ten openings, all kept": (10 * number, kept), "one opening, 5,000 pages of 1": (number, pages),
            "one opening, many answers passed": (large, [Open(dense, dense.text(large), store=store), Tell(0, f"w{large}"), Text(0)])}
        for what, (credit, commands) in loads.items():
            asked[name, what, "CA25I"] = before, i.request("b", credit, 10 ** 7, commands)
            for way in WAYS:
                asked[name, what, WAYS[way]] = program, request(way, credit, 10 ** 7, 10, 10 ** 6, commands)
    first = [Open(of, of.text(0)) for _ in range(300)]
    asked["lists", "300 openings of number 0, and a page of the last", "CA25I"] = before, i.request("b", 0, 10 ** 7, first + [Tell(299, "p1,1")] * 300)
    asked["lists", "300 openings of number 0, and a page of the last", "reserving"] = program, request(RESERVING, 0, 10 ** 7, 300, 10 ** 6, first + [Tell(299, "p1,1")] * 300)
    times: dict[tuple[str, str, str], list[float]] = {key: [] for key in asked}
    allocated, charged, rows = dict[tuple[str, str, str], float](), dict[tuple[str, str, str], int](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(*asked[key])
            shown = [line.rsplit(" | ", 2) for line in sample.output.splitlines()]
            if any(len(line) != 3 for line in shown):
                fail(f"{key}: prints {sample.output[-200:]!r}")
            charged[key], allocated[key] = sum(int(line[1]) for line in shown), sample.allocated
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"the number is {number}, and {large} where many answers are passed; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
             "stores | what is done | desk | median ms (least to most) | allocated MB | most live MB | transitions charged"]
    for key, t in times.items():
        live = m.sampled(*asked[key], FREQUENT).live
        lines.append(f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.2f} | {charged[key]}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("stores", "what is done", "desk", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA26Q/Right", "CA26Q/Controls", "CA25J/Right", "CA25J/Controls", "CA24A/Right", *i.PROOFS)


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
        for part in ("src", "clients", "saved", "ca25i", "ca26q"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = build(root, "saved", "saved-out"), build(root, "ca26q", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, build(root, "ca25i", "before"), saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        callers(program, saved, print_)
        counts(build(root, "ca26q", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
