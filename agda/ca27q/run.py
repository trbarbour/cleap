#!/usr/bin/env python3
"""Step CA27Q: many saved searches with one credit for replays, one allowance for new work, and their texts at the end of the commands,
compiled (doc/trace/CA27Q.md). Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27q/run.py check'               # parts 1 to 5
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27q/run.py measure DIRECTORY'   # part 6: raw.csv and measured.txt

The transitions of a coin search are read from Saved's own compiled client, and the callers are made as in ca25i/run.py. The model below
has both balances, the input, the slots, the commands, and for each open search what is missing.

1. Random callers with several searches open at a time, all pairs of stores, both policies, and limits that suffice or don't. The client
   prints what the model expects.
2. With the reservation every search that is open at the cap ends with its text or as a wrong number. Each text is opened again by a
   new process, which comes to its number and goes on with the next transitions. With the shared credit some aren't paid.
3. No proof is compiled into the client.
4. GHC counts, in a build without its optimiser, the transitions of the walks and of both stores' searches: the replays, those at the
   cap included, and the new ones. They are the two sums that are printed.
5. Neither a replay, nor one at the cap, nor a long page keeps an old session: live data, beside CA26Q's desk.
6. Time, allocation and live data beside CA26Q's desk, printed by the same function. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import shutil
import statistics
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
spec = importlib.util.spec_from_file_location("ca26q", HERE / "ca26q" / "run.py")
assert spec and spec.loader
b = importlib.util.module_from_spec(spec)
sys.modules["ca26q"] = b
spec.loader.exec_module(b)          # builds, and GHC's counts
i, v, m = b.i, b.v, b.m             # commands and callers, Saved's second implementation of the text, and CA21A's samples
Open, Tell, Text, Close = i.Open, i.Tell, i.Text, i.Close
PAIRS: Final = i.PAIRS
RESERVING, SHARING, BEFORE = "rso"
WAYS: Final = {RESERVING: "reserving", SHARING: "sharing"}
HUGE: Final = 10 ** 30


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27q: {message}")


@dataclass(frozen=True)
class Limits:
    credit: int = HUGE
    allowance: int = HUGE
    symbols: int = HUGE
    slots: int = 99
    most: int = 10 ** 6


def request(way: str, limits: Limits, commands: list["i.Command"]) -> str:      # type: ignore[name-defined]
    return " ".join((way, *map(str, (limits.credit, limits.allowance, limits.symbols, limits.slots, limits.most)), *(c.word() for c in commands)))


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass
class Told:
    lines: list[str] = field(default_factory=list)
    replayed: int = 0
    added: int = 0
    read: int = 0
    requests: int = 0                                           # walks and pages
    ends: list[tuple["i.Search", int, str]] = field(default_factory=list)       # type: ignore[name-defined]  # at the cap: search, number, what is said

    @property
    def text(self) -> str:
        return "".join(f"{line}\n" for line in self.lines)


def expected(way: str, limits: Limits, commands: list["i.Command"]) -> Told:    # type: ignore[name-defined]
    free, left, symbols, table, told, names = limits.credit, limits.allowance, limits.symbols, dict[int, i.Session](), Told(), 0

    def part(s: "i.Session") -> int:                              # type: ignore[name-defined]
        return s.missing if way == RESERVING and not s.refused else 0

    def replay(s: "i.Session", allowed: int, have: int) -> int:   # type: ignore[name-defined]
        end = len(s.of.made)
        reached = s.number - s.missing
        cost = min(allowed, have, s.missing, end - reached)
        s.missing -= cost
        s.refused = s.missing > 0 and reached + cost == end
        told.requests += 1
        return cost

    def page(s: "i.Session", wanted: int, quota: int) -> tuple[str, int]:       # type: ignore[name-defined]
        answers, start, end = list[str](), s.number, len(s.of.made)
        while len(answers) < wanted and s.number - start < min(quota, left) and s.number < end:
            answers += s.of.made[s.number]
            s.number += 1
        told.requests += 1
        short = quota > left and len(answers) < wanted and s.number < end
        return ("out of pages " if short else "") + "".join(f"{a} " for a in answers) + f"| {s.number} {'cut' if s.number < end else 'exhausted'}", s.number - start

    def event(s: "i.Session", word: str) -> tuple[str, int, int]:               # type: ignore[name-defined]
        nonlocal free
        have, cost = free + part(s), 0
        if word[0] == "p" and not s.missing:
            wanted, quota = map(int, word[1:].split(","))
            line, new = page(s, wanted, quota)
            return line, 0, new
        if word[0] == "w" and s.missing and not s.refused:
            cost = replay(s, int(word[1:]), have)
        elif word in ("l", "c") and not s.refused:
            if s.missing <= have < s.number:
                return f"declined {s.number} {have}", 0, 0
            s.missing = s.number
        have -= cost
        free = have - part(s)
        return "no such number" if s.refused else "there" if not s.missing else f"suspended {s.missing}" if have else f"out of credit {s.missing}", cost, 0

    def say(line: str, cost: int, new: int, read: int) -> None:
        told.lines.append(f"{line} | {cost} | {new} | {read}")
        told.replayed, told.added, told.read = told.replayed + cost, told.added + new, told.read + read

    for at, c in enumerate(commands):
        cost = new = read = 0
        if at == limits.most:
            say("out of commands", 0, 0, 0)
            for name, s in reversed(table.items()):             # the newest first
                have = free + part(s)
                cost = replay(s, s.missing, have) if s.missing and not s.refused else 0
                free = have - cost
                line = "wrong number" if s.refused else f"unpaid {s.missing}" if s.missing else s.of.text(s.number)
                told.ends.append((s.of, s.number, line))
                say(f"end {name} {line}", cost, 0, 0)
            break
        if isinstance(c, Open):
            if len(table) == limits.slots:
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
                            line, table[names] = f"opened {names} {number}", i.Session(c.of, number, number)
                            free -= part(table[names])
                            names += 1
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
            line, cost, new = event(s, c.event)
            left -= new
        say(line, cost, new, read)
        if told.replayed + free + sum(map(part, table.values())) != limits.credit or told.added + left != limits.allowance or min(free, left) < 0:
            fail("the model's accounts don't add up")
    if told.replayed > limits.credit or told.added > limits.allowance or told.read > limits.symbols or len(told.lines) > limits.most + 1 + limits.slots:
        fail("the model exceeds a limit")
    return told


# 1 and 2 ------------------------------------------------------------------------------------------------------------------------

KINDS: Final = ("opened", "exhausted", "there", "suspended", "no such number", "declined", "unfunded", "no slot", "out of commands", "no text", "closed", "nobody",
                "out of input", "too long", "out of pages")


def callers(program: Path, saved: Path, print_: int) -> None:
    rng = random.Random(27)
    searches = [i.search(saved, print_, query, first) for query, first in product(i.QUERIES, (0, 3))]
    work, seen = list[tuple[str, str]](), dict.fromkeys(KINDS, 0)
    ends, unpaid, again, late = {"texts": 0, "wrong numbers": 0}, 0, set[tuple[int, int, str]](), 0
    for n in range(2000):
        commands = i.caller(rng, searches, PAIRS[n % 4])
        free = expected(SHARING, Limits(), commands)
        credit, allowance = rng.randrange(free.replayed + 200), rng.randrange(free.added + 1)
        for limits in (Limits(), Limits(credit, allowance), Limits(credit, allowance, most=rng.randrange(len(commands))), Limits(credit, free.added, most=rng.randrange(len(commands))),
                       Limits(free.replayed // 2 + 60, allowance, rng.randrange(free.read + 1), rng.randrange(4), rng.randrange(len(commands) + 2))):
            both = {way: expected(way, limits, commands) for way in WAYS}
            work += [(request(way, limits, commands), told.text) for way, told in both.items()]
            for of, number, line in both[RESERVING].ends:
                if line.startswith("unpaid"):
                    fail("the model leaves a reserved replay unpaid")
                ends["wrong numbers" if line == "wrong number" else "texts"] += 1
                if (number <= len(of.made)) == (line == "wrong number"):
                    fail("the model gives a text for a wrong number, or none for a right one")
                if line != "wrong number":
                    again.add((searches.index(of), number, line))
            late += both[RESERVING].ends != [] and sum(int(line.split(" | ")[-3]) for line in both[RESERVING].lines[-len(both[RESERVING].ends):]) > 0
            unpaid += sum(line.startswith("unpaid") for _, _, line in both[SHARING].ends)
            for what in seen:
                seen[what] += what in both[RESERVING].text
    runs = len(work)
    for at, number, text in sorted(again):                      # a new process goes on where the text says
        of = searches[at]
        rest = [Open(of, text, store=rng.choice("lc")), Tell(0, f"w{number}"), Tell(0, "p2,40"), Text(0)]
        told = expected(RESERVING, Limits(number, 40, len(text), 1, 3), rest)
        if not told.lines[1].startswith("there") or not told.lines[-1].startswith("end 0"):
            fail("the model doesn't come back to a text")
        work.append((request(RESERVING, Limits(number, 40, len(text), 1, 3), rest), told.text))

    def compare(item: tuple[str, str]) -> None:
        if (got := v.ran(program, [item[0]])) != item[1]:
            fail(f"{item[0]}: prints {got!r}; expected {item[1]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    if min(*seen.values(), *ends.values(), unpaid, late, len(again)) < 50:
        fail(f"the callers hardly reach some case: {seen}, {ends}, {unpaid}, {late}, {len(again)}")
    print(f"callers: {runs} runs printed what is expected, of 2,000 callers; runs that show each verdict with the reservation: {seen}")
    print(f"at the cap: with the reservation {ends}, and none unpaid; {late} runs still had to replay there; with the shared credit {unpaid} weren't paid")
    print(f"again: each of the {len(again)} different texts from a cap was opened by a new process, which came to its number and went on")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = i.search(saved, print_, (1, 5, 5, 3), 0)
    end = len(of.made)
    two = lambda p: [Open(of, of.text(40), store=p[0]), Open(of, of.text(60), store=p[1])]                         # noqa: E731
    loads: list[tuple[str, Limits, Callable[[tuple[str, str]], list["i.Command"]]]] = [                            # type: ignore[name-defined]
        ("two opened, 40 and 60, and no command left", Limits(100, 9, 10 ** 6, 2, 2), lambda p: [*two(p), Text(0)]),
        ("the same, one of them after 25", Limits(100, 9, 10 ** 6, 2, 3), lambda p: [*two(p), Tell(1, "w25"), Text(0)]),
        ("both come there, pages of 30 and 30 with 50 left, a move, and no command left", Limits(170, 50, 10 ** 6, 2, 7),
         lambda p: [*two(p), Tell(0, "w99"), Tell(1, "w99"), Tell(0, "p99,30"), Tell(1, "p99,30"), Tell(0, p[1]), Tell(0, "w99")]),
        ("the same with one less, so the move is declined", Limits(169, 50, 10 ** 6, 2, 7),
         lambda p: [*two(p), Tell(0, "w99"), Tell(1, "w99"), Tell(0, "p99,30"), Tell(1, "p99,30"), Tell(0, p[1]), Tell(0, "w99")]),
        (f"{end + 1}, one past the end, and no command left", Limits(end + 1, 9, 10 ** 6, 1, 1), lambda p: [Open(of, of.text(end + 1), store=p[0]), Text(0)])]
    print(f"the search {of.query} from 0 has {end} transitions")
    print("what is done | credit | allowance | commands | made again | of them at the cap | new | transitions that GHC counted")
    for what, limits, doings in loads:
        results = set()
        for pair in PAIRS:
            commands = doings(pair)
            want = expected(RESERVING, limits, commands)
            text, entries = b.profiled(program, request(RESERVING, limits, commands))
            made = entries - want.requests
            at_cap = sum(int(line.split(" | ")[-3]) for line in want.lines[-len(want.ends):])
            results.add((want.replayed, at_cap, want.added, made))
            if text != want.text or made != want.replayed + want.added:
                fail(f"{what}, {pair}: {made} transitions, {text[-300:]!r}; expected {want}")
        if len(results) != 1:
            fail(f"{what}: the stores differ: {results}")
        print(" | ".join(map(str, (what, limits.credit, limits.allowance, limits.most, *results.pop()))))


# 5 and 6 ------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
FREQUENT: Final = b.FREQUENT                        # every collection sees all live data; not timed
QUERY: Final = (1, 120, 120, 60)


def number_of(saved: Path, page: str) -> int:
    return int(v.ran(saved, [f"n l {v.words(QUERY)} 0 {page}"]).split("|")[1].split()[0])


def loads(number: int, text: str, store: str, of: "i.Search") -> dict[str, tuple[Limits, list["i.Command"]]]:      # type: ignore[name-defined]
    open_, there = Open(of, text, store=store), Tell(0, f"w{number}")
    kept = [c for n in range(5) for c in (open_, Tell(n, f"w{number}"))]
    return {"one opening and its replay": (Limits(number, 0, 10 ** 7, 1), [open_, there, Text(0)]),
            "a page of 50,000": (Limits(number, 50000, 10 ** 7, 1), [open_, there, Tell(0, "p99999,50000"), Text(0)]),
            "5,000 pages of 1": (Limits(number, HUGE, 10 ** 7, 1), [open_, there] + [Tell(0, "p1,1")] * 5000),
            "five openings, all kept": (Limits(5 * number, 0, 10 ** 7, 5), kept + [Text(n) for n in range(5)])}


def memory(program: Path, saved: Path, print_: int) -> None:
    number = number_of(saved, "p8,999999")
    of = i.Search(QUERY, 0, print_, ())                         # the model isn't run here
    for store in "lc":
        for what, (limits, commands) in loads(number, of.text(number), store, of).items():
            before, now = (m.sampled(program, request(way, limits, commands), FREQUENT).live for way in (BEFORE, RESERVING))
            if now > before + 5:
                fail(f"{what}, {store}: {now} MB are live, and at CA26Q's desk {before}")
        limits, commands = Limits(number, 0, 10 ** 7, 1, 1), [Open(of, of.text(number), store=store), Text(0)]
        if (now := m.sampled(program, request(RESERVING, limits, commands), FREQUENT).live) > 5:
            fail(f"a replay at the cap, {store}: {now} MB are live")
    print(f"memory: with a number of {number} no load has 5 MB more live than at CA26Q's desk, and a replay at the cap has less than 5 MB")


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    number = number_of(saved, "p8,999999")
    of = i.Search(QUERY, 0, print_, ())
    text = of.text(number)
    asked: dict[tuple[str, str, str], str] = {}
    for store, name in (("l", "lists"), ("c", "compressed")):
        for what, (limits, commands) in loads(number, text, store, of).items():
            asked[name, what, "CA26Q"] = request(BEFORE, limits, commands)
            asked[name, what, "both limits"] = request(RESERVING, limits, commands)
        asked[name, "one opening and its replay", "both limits, the replay at the cap"] = request(RESERVING, Limits(number, 0, 10 ** 7, 1, 1), [Open(of, text, store=store), Text(0)])
        asked[name, "five openings, all kept", "both limits, the replays at the cap"] = request(RESERVING, Limits(5 * number, 0, 10 ** 7, 5, 5), [Open(of, text, store=store)] * 5 + [Text(0)])
    times: dict[tuple[str, str, str], list[float]] = {key: [] for key in asked}
    allocated, sums, rows = dict[tuple[str, str, str], float](), dict[tuple[str, str, str], tuple[int, int]](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            shown = [line.rsplit(" | ", 3) for line in sample.output.splitlines()]
            if any(len(line) != 4 for line in shown):
                fail(f"{key}: prints {sample.output[-200:]!r}")
            sums[key], allocated[key] = (sum(int(line[1]) for line in shown), sum(int(line[2]) for line in shown)), sample.allocated
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"the number is {number}; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f}); CA26Q's desk doesn't show new transitions",
             "stores | what is done | desk | median ms (least to most) | allocated MB | most live MB | made again | new"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], FREQUENT).live
        lines.append(f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.2f} | {sums[key][0]} | {'-' if key[2] == 'CA26Q' else sums[key][1]}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("stores", "what is done", "desk", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA27Q/Right", "CA27Q/Controls", "CA26H/Right", "CA26H/Quota", *b.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca27q"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = b.build(root, "saved", "saved-out"), b.build(root, "ca27q", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        memory(program, saved, print_)
        callers(program, saved, print_)
        counts(b.build(root, "ca27q", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
