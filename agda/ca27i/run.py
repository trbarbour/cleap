#!/usr/bin/env python3
"""Step CA27I: saved searches whose whole output is bounded, compiled (doc/trace/CA27I.md). Run by hand; the study's check covers the
Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca27i/run.py check'               # parts 1 to 5
    nix-shell agda/toolchain.nix --run 'python3 agda/ca27i/run.py measure DIRECTORY'   # part 6: raw.csv and measured.txt

The transitions of a coin search are read from Saved's own compiled client, one page of one transition after the other
(ca24o/run.py), and the texts are written by the second implementation in saved/run.py. The model here adds CA25T's guard, the way
replies are written, and the room.

1. Texts of numbers in range and past the end, both policies for the first limit, all pairs of stores, some credits and many rooms:
   the client prints what is expected, once for people and once as the bare output, whose length is then counted.
2. CA25T's client prints the same if the room is enough. For each such history the least room is found, and one symbol less isn't enough.
3. A search that is stored whenever its room ends, and opened again with a new one, gives all answers of the search, each once. With the
   client that goes on after a page it didn't send, answers are missing; and the one that keeps no room for the text loses its place.
4. A text that Saved refuses is refused with the same reason, whatever the room, and one that is longer than the room isn't opened.
5. No proof is compiled into the client. GHC counts, in a build without its optimiser, the transitions of both stores' searches: they
   are the charges and the transitions of all pages, those that weren't sent included. A replay doesn't hold the search that it replaces.
6. Time, allocation and live data beside CA25T's client, which writes its replies in the same way. No threshold.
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
from dataclasses import dataclass, field, replace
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
BARE, PEOPLE, SKIPPING, GREEDY, FREE = "bskuf"
NOTICE: Final = "8."
HUGE: Final = 10 ** 30
FREQUENT: Final = ("-G1", "-A256k", "-F0.1")        # every collection sees all live data; not timed


def fail(message: str) -> NoReturn:
    sys.exit(f"ca27i: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class At:
    """A search: its number, what is missing (0 if it is ready), whether the number was refused, and the credit."""
    number: int
    missing: int
    refused: bool
    credit: int


@dataclass(frozen=True)
class Reply:
    wire: str
    shown: str
    charge: int
    new: int = 0            # the transitions of a page
    requests: int = 0


def written(*numbers: int | str) -> str:
    return "".join(f"{n}." for n in numbers)


def step(of: "o.Search", at: At, word: str) -> tuple[Reply, At]:     # type: ignore[name-defined]
    end = len(of.made)
    if word[0] == "p" and not at.missing:
        wanted, quota = map(int, word[1:].split(","))
        answers, number = list[str](), at.number
        while len(answers) < wanted and number - at.number < quota and number < end:
            answers += of.made[number]
            number += 1
        parts = [part for a in answers for part in a.split(",")]
        shown = "".join(f"{a} " for a in answers) + f"| {number} {'cut' if number < end else 'exhausted'}"
        return Reply(written(2, number, int(number == end), len(answers), *parts), shown, 0, number - at.number, 1), replace(at, number=number)
    cost = requests = 0
    if word[0] == "w" and at.missing and not at.refused:
        cost = min(int(word[1:]), at.credit, at.missing, end - (at.number - at.missing))
        requests, missing = 1, at.missing - cost
        at = At(at.number, missing, missing > 0 and at.number - missing >= end, at.credit - cost)
    elif word in ("l", "c") and not at.refused:
        if at.missing <= at.credit < at.number:
            return Reply(written(7, at.number, at.credit), f"declined {at.number} {at.credit}", 0), at
        at = replace(at, missing=at.number)
    if at.refused:
        wire, shown = written(6), "no such number"
    elif not at.missing:
        wire, shown = written(3), "there"
    else:
        wire, shown = (written(4, at.missing), f"suspended {at.missing}") if at.credit else (written(5, at.missing), f"out of credit {at.missing}")
    return Reply(wire, shown, cost, 0, requests), at


@dataclass
class Told:
    output: str = ""
    lines: list[str] = field(default_factory=list)
    replayed: int = 0
    paged: int = 0
    requests: int = 0
    withheld: int = 0
    pages_withheld: int = 0
    taken: int = 0
    stored: int | None = None

    def people(self) -> str:
        return "".join(f"{line}\n" for line in self.lines)


def expected(of: "o.Search", number: int, credit: int, room: int, doings: str, way: str = BARE) -> Told:     # type: ignore[name-defined]
    told, at, known = Told(), At(number, number, False, credit), number == 0
    for word in doings.split():
        if way in (BARE, SKIPPING) and room < len(NOTICE) + len(of.text(at.number)):
            told.lines.append("not taken")
            break
        reply, then = step(of, at, word)
        told.taken += 1
        told.replayed, told.paged, told.requests = told.replayed + reply.charge, told.paged + reply.new, told.requests + reply.requests
        kept = 0 if way == GREEDY else len(of.text(then.number))
        if way != FREE and room < len(reply.wire) + kept:
            if way == GREEDY:
                break
            told.withheld += 1
            told.pages_withheld += word[0] == "p"
            if word[0] != "p" or way == SKIPPING:
                at = then
            sent, shown = NOTICE, "withheld"
        else:
            at, sent, shown = then, reply.wire, reply.shown
        known |= not at.missing
        room -= len(sent)
        told.output += sent
        told.lines.append(f"{shown} | {reply.charge}")
    if way == FREE:
        known = not at.missing
    if known and not (way == GREEDY and room < len(of.text(at.number))):
        told.stored = at.number
        told.output += of.text(at.number)
    told.lines += [f"{room} left", "no text" if told.stored is None else of.text(told.stored)]
    return told


# A second reader of the output, which knows nothing of the room -----------------------------------------------------------------

@dataclass
class Heard:
    answers: list[str] = field(default_factory=list)
    over: bool = False
    notices: int = 0
    text: str = ""


def heard(output: str) -> Heard:
    numbers, told, i = output.split("."), Heard(), 0
    if numbers.pop() != "":
        fail(f"the output ends within a number: {output!r}")
    while i < len(numbers):
        kind = int(numbers[i])
        if kind == 1:
            told.text = written(*numbers[i:])
            break
        if kind == 2:
            many = int(numbers[i + 3])
            told.over = numbers[i + 2] == "1"
            told.answers += [",".join(numbers[j:j + 2]) for j in range(i + 4, i + 4 + 2 * many, 2)]
            i += 4 + 2 * many
        else:
            told.notices += kind == 8
            i += {3: 1, 4: 2, 5: 2, 6: 1, 7: 3, 8: 1}[kind]
    return told


# 1 and 2 ------------------------------------------------------------------------------------------------------------------------

SEEN: Final = ("exhausted", "cut", "there", "suspended", "out of credit", "no such number", "declined", "withheld", "not taken", "no text", "\n| ")


def random_events(rng: random.Random, end: int, one: str, other: str, many: int) -> str:
    pages = (f"p{rng.randrange(4)},{rng.randrange(12)}" for _ in range(2 * many))
    return " ".join(rng.choice((f"w{rng.randrange(end + 2)}", "w9999", "w9999", one, other, next(pages), next(pages), "p1,9999", "p9999,9999")) for _ in range(many))


def texts(program: Path, saved: Path, print_: int) -> None:
    rng, work = random.Random(27), list[tuple[str, str, int | None]]()
    seen, covered, least, shorter, gained, filled = dict.fromkeys(SEEN, 0), 0, 0, 0, 0, 0
    searches = [o.search(saved, print_, query, first) for query, first in product(o.QUERIES, (0, 3))]
    for of in searches:
        end = len(of.made)
        for number, (one, other) in product(sorted({0, min(9, end), end // 2, end - 1, end, end + 1, 10 ** 12}), PAIRS):
            near, length = min(number, end), len(of.text(number))
            for credit in sorted({max(near - 1, 0), 2 * near, HUGE}):
                policy = rng.choice(("-", str(of.first)))
                doings = random_events(rng, end, one, other, 8)
                if rng.randrange(3):
                    doings = f"w9999 {doings}"
                rest = f"{one} 90 {policy} {v.words(of.query)} {of.text(number)} {doings}"
                free = expected(of, number, credit, HUGE, doings, FREE)
                all_of_it = expected(of, number, credit, HUGE, doings)
                need = next((r for r in range(length, length + 2000) if expected(of, number, credit, r, doings).lines[:-2] == free.lines[:-2]), None)
                if need is None:
                    fail("no room is enough")
                least += 1
                if any(expected(of, number, credit, r, doings).lines[:-2] == free.lines[:-2] for r in range(length, need)):
                    fail("the least room isn't the least")
                shorter += need > len(all_of_it.output)
                for room in sorted({length, length + 1, length + 2, length + rng.randrange(3, 60), need - 1, need, need + rng.randrange(40)} - set(range(length))):
                    want = expected(of, number, credit, room, doings)
                    if len(want.output) > room or want.replayed > credit:
                        fail(f"the model spends too much: {want}")
                    covered += room >= need
                    filled += len(want.output) == room
                    gained += want.stored is not None and len(str(want.stored)) > len(str(number))
                    work += [(f"{PEOPLE} {credit} {room} {rest}", want.people(), None), (f"{BARE} {credit} {room} {rest}", want.output, room)]
                    for what in seen:
                        seen[what] += what in "\n" + want.people()
                work.append((f"{FREE} {credit} {HUGE} {rest}", free.output, None))
                if free.stored is not None and free.output != all_of_it.output:
                    fail("with much room the model isn't CA25T's")

    def compare(item: tuple[str, str, int | None]) -> None:
        asked, want, room = item
        if (got := v.ran(program, [asked])) != want:
            fail(f"{asked}: prints {got!r}; expected {want!r}")
        if room is not None and len(got) > room:
            fail(f"{asked}: prints {len(got)} symbols")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    if min(*seen.values(), gained, filled) < 50:
        fail(f"the texts hardly reach some case: {seen}, {gained}, {filled}")
    seen = {what.strip().replace("|", "a page without answers"): many for what, many in seen.items()}
    print(f"texts: {len(work)} runs printed what is expected, and none of its bounded ones more than its room; runs that show each case: {seen}; in {filled} the last symbol of the room was used, and in {gained} the number gained a digit")
    print(f"agreement: in {covered} of the rooms nothing had to be withheld; the least such room was found for {least} histories, and in {shorter} it is more than what is printed in the end")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def slices(program: Path, saved: Path, print_: int) -> None:
    rng, openings, notices, chains, lost = random.Random(28), 0, 0, 0, dict.fromkeys((SKIPPING, GREEDY), 0)
    for query, first, (one, other), extra in product(o.QUERIES, (0, 3), PAIRS, (14, 25, 60)):
        of = o.search(saved, print_, query, first)
        every = [a for made in of.made for a in made]
        for way in (BARE, SKIPPING, GREEDY):
            text, answers = of.text(0), list[str]()
            for _ in range(10 ** 4):
                room = len(text) + extra + rng.randrange(6)
                doings = " ".join(["w9999", f"p{rng.randrange(1, 9)},{rng.randrange(1, 40)}", other, "w9999", "p1,7", "p1,9999"])
                shown = v.ran(program, [f"{way} {HUGE} {room} {one} 90 {first} {v.words(query)} {text} {doings}"])
                if len(shown) > room and way != SKIPPING:
                    fail(f"{way} prints {len(shown)} symbols into a room of {room}")
                told = heard(shown)
                answers += told.answers
                if way == BARE:
                    openings, notices = openings + 1, notices + told.notices
                if told.over or not told.text:
                    break
                text = told.text
            if way == BARE and answers != every:
                fail(f"slices give other answers: {answers}")
            if way == BARE:
                chains += 1
            else:
                lost[way] += answers != every
    if not all(lost.values()) or notices < 100:
        fail(f"a wrong client isn't found, or nothing was withheld: {lost}, {notices}")
    print(f"slices: {openings} openings, each on the text at the end of the output before, gave all answers of {chains} searches in order; {notices} notices were sent")
    print(f"wrong clients: of the same {chains} searches, answers are missing in {lost[SKIPPING]} if the search goes on after a page that wasn't sent, and in {lost[GREEDY]} if no room is kept for the text")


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
        for credit, room in ((0, 0), (20, 0), (20, 50), (HUGE, HUGE)):
            if (got := v.ran(program, [f"b {credit} {room} l {item[0]} w5 c p1,9"])) != item[1] + "\n":
                fail(f"{item[0]} is refused in another way with {credit} and {room}: {got!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, refused))
    for _, why in refused:
        reasons[why] = reasons.get(why, 0) + 1
    if set(reasons) != {"too long", "malformed", "other format", "damaged", "other counting", "other program", "other query", "other first limit"}:
        fail(f"a reason is missing: {reasons}")
    print(f"refusals: {len(refused)} texts refused as by Saved with each of four pairs of a credit and a room: {reasons}")
    for room in range(len(text)):
        if (got := v.ran(program, [f"b 20 {room} l 90 - {v.words(query)} {text} w20 p1,9"])) != f"no room for {len(text)}\n":
            fail(f"a room of {room} is enough for {len(text)} symbols: {got!r}")
    print(f"no room: the text of {len(text)} symbols isn't opened with any smaller room")


# 5 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = o.search(saved, print_, (1, 5, 5, 3), 0)
    end = len(of.made)
    small = next((n for n in range(end) if len(str(n)) == 1 and len(of.text(n)) < len(of.text(10))), None)
    if small is None:
        fail("no number of one digit has a shorter text than 10")
    long, page, whole = len(of.text(40)), "w99 p9999,60", expected(of, 0, 0, HUGE, "p9999,99999")
    enough = len(expected(of, 40, 40, HUGE, page).output)
    gaining = f"w99 p9999,{10 - small}"
    gain = len(expected(of, small, small, HUGE, gaining).output)
    loads = ((40, 40, enough, "a page of up to 60, a room that is just enough", page),
             (40, 40, enough - 1, "the same, one symbol less", page),
             (40, 40, len(expected(of, 40, 40, HUGE, "w99 p9999,99999").output) - 1, "all of the rest in one page, which is one symbol too long, and then one answer", "w99 p9999,99999 p1,60"),
             (40, 80, long + 6, "a move whose reply has no room, and the replay after it", "w99 {1} w99 p9999,60"),
             (40, 40, long, "no room but for the text", page),
             (small, small, gain, f"a page from {small} to 10, just enough", gaining),
             (small, small, gain - 1, "the same, one symbol less", gaining),
             (0, 0, len(whole.output), "all of the search in one page", "p9999,99999"))
    print(f"the search has {end} transitions; the text at 40 has {long} symbols, at {small} {len(of.text(small))}, and at 10 {len(of.text(10))}")
    print("what is done | number | credit | room | symbols printed | replies withheld | made again | transitions of pages | transitions that GHC counted | text to store")
    for number, credit, room, what, doings in loads:
        for (one, other), policy in product(PAIRS, ("-", str(of.first))):
            done = doings.format(one, other)
            want = expected(of, number, credit, room, done)
            text, entries = d.profiled(program, f"b {credit} {room} {one} 90 {policy} {v.words(of.query)} {of.text(number)} {done}")
            made = entries - want.requests
            if text != want.output or made != want.replayed + want.paged or want.replayed > credit or len(text) > room:
                fail(f"{what}, {one}{other}, {credit}, {room}: {made} transitions, {text[-300:]!r}; expected {want}")
        if ("too long" in what or "less" in what or "move" in what) != (want.withheld == 1):
            fail(f"{what}: {want.withheld} replies are withheld")
        print(f"{what} | {number} | {credit} | {room} | {len(text)} | {want.withheld} | {want.replayed} | {want.paged} | {made} | {'none' if want.stored is None else want.stored}")
    text, entries = d.profiled(program, f"b 99 {long - 1} l 90 - {v.words(of.query)} {of.text(40)} w99 p1,9")
    if entries:
        fail(f"a text that has no room starts a search: {text!r}, {entries}")
    print("a text longer than the room: no transition")


def memory(program: Path, saved: Path, print_: int) -> None:
    """A replay must not hold the search that it replaces. It did in an earlier version, with all results right."""
    query = (1, 120, 120, 60)
    number = int(v.ran(saved, [f"n l {v.words(query)} 0 p8,999999"]).split("|")[1].split()[0])
    rest = f"{number} {HUGE} l 90 - {v.words(query)} {v.Place(print_, query, 0, number).text()} w{number} p1,1"
    free, bounded = (m.sampled(program, f"{way} {rest}", FREQUENT).live for way in (FREE, BARE))
    if bounded > free + 5:
        fail(f"a replay of {number} transitions keeps {bounded} MB, and without a bound {free}")
    print(f"memory: at most {bounded:.1f} MB were live in a replay of {number} transitions, and without a bound {free:.1f}")


# 6 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    query = (1, 120, 120, 60)
    number = int(v.ran(saved, [f"n l {v.words(query)} 0 p8,999999"]).split("|")[1].split()[0])
    text = v.Place(print_, query, 0, number).text()
    small = " ".join(["p1,1"] * 5000)
    asked: dict[tuple[str, str, str], str] = {}
    for store, other in (("l", "c"), ("c", "l")):
        for what, doings in (("opened, a page of 1", f"w{number} p1,1"), ("5,000 pages of 1", f"w{number} {small}"), ("the same, then a move", f"w{number} {small} {other} w{2 * number}"),
                             ("a page of 50,000", f"w{number} p9999,50000"), ("50 pages of 1,000", f"w{number} " + " ".join(["p9999,1000"] * 50))):
            rest = f"{store} 90 - {v.words(query)} {text} {doings}"
            asked[what, store, "no bound (CA25T)"] = f"f {3 * number} {HUGE} {rest}"
            asked[what, store, "enough room"] = f"b {3 * number} {10 ** 7} {rest}"
        asked["a page of 50,000", store, "room for notices only"] = f"b {number} {len(text) + 9} {store} 90 - {v.words(query)} {text} w{number} p9999,50000"
    times: dict[tuple[str, str, str], list[float]] = {key: [] for key in asked}
    allocated, last, rows = dict[tuple[str, str, str], float](), dict[tuple[str, str, str], int](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            allocated[key], last[key] = sample.allocated, len(sample.output)
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"the number is {number}; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
             "what is done | store | client | median ms (least to most) | allocated MB | most live MB | symbols printed"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], FREQUENT).live
        lines.append(f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.1f} | {last[key]}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("what is done", "store", "client", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA27I/Right", "CA27I/Controls", "CA25T/Right", "CA25T/Controls", *o.PROOFS)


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
        for part in ("src", "clients", "saved", "ca27i"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = build(root, "saved", "saved-out"), build(root, "ca27i", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [p for p in PROOFS if (code / p).exists() or (code / f"{p}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        texts(program, saved, print_)
        slices(program, saved, print_)
        refusals(program, saved, print_)
        memory(program, saved, print_)
        counts(build(root, "ca27i", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
