#!/usr/bin/env python3
"""Step CA28R: saved searches with a credit, an allowance and a room, compiled (doc/trace/CA28R.md). Run by hand; the study's check
covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca28r/run.py check'               # parts 1 to 5
    nix-shell agda/toolchain.nix --run 'python3 agda/ca28r/run.py measure DIRECTORY'   # part 6: raw.csv and measured.txt

The model is CA27I's (ca27i/run.py), which has the search, the credit, and the way replies are written. The allowance is added here,
and that a withheld page is paid for.

1. Texts of numbers in range and past the end, all pairs of stores, some credits, allowances and rooms: the client prints what is
   expected, once for people and once as the bare output, whose length is then counted.
2. With an allowance that covers all, the bare output is that of CA27I's client.
3. A search that is stored whenever its room or its allowance ends, and opened again with new ones, gives all answers of the search,
   each once. With the client that goes on after a page it didn't send, answers are missing.
4. A refused text is told as a reply, with a number for each of Saved's reasons, or not at all if the room is too small for that.
5. No proof is compiled into the client. GHC counts, in a build without its optimiser, the transitions of both stores' searches: they
   are the two charges together, withheld pages included. A replay and many tries don't add up in memory.
6. Time, allocation and live data beside CA25T's and CA27I's clients, which write their replies in the same way. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import re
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
spec = importlib.util.spec_from_file_location("ca27i", HERE / "ca27i" / "run.py")
assert spec and spec.loader
b = importlib.util.module_from_spec(spec)
sys.modules["ca27i"] = b
spec.loader.exec_module(b)          # the model without an allowance
o, v, d, m = b.o, b.v, b.d, b.m     # the coin searches, Saved's second implementation, CA23D's counting, CA21A's samples
PAIRS: Final = b.PAIRS
BARE, PEOPLE, REFUNDING, PASSING, ROOM_ONLY, FREE = "bsrkif"
NOTICE, HUGE, FREQUENT = b.NOTICE, b.HUGE, b.FREQUENT
REASONS: Final = ("too long", "malformed", "other format", "damaged", "other counting", "other program", "other query", "other first limit")


def fail(message: str) -> NoReturn:
    sys.exit(f"ca28r: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

@dataclass
class Told:
    output: str = ""
    lines: list[str] = field(default_factory=list)
    replayed: int = 0
    tried: int = 0
    lost: int = 0           # those of withheld pages
    requests: int = 0
    withheld: int = 0
    stored: int | None = None

    def people(self) -> str:
        return "".join(f"{line}\n" for line in self.lines)


def step(of: "o.Search", at: "b.At", allowance: int, word: str) -> tuple["b.Reply", "b.At"]:     # type: ignore[name-defined]
    """CA27I's step with the quota cut down, and the page called by another name if that is what ended it."""
    if word[0] != "p" or at.missing:
        return b.step(of, at, word)
    wanted, quota = map(int, word[1:].split(","))
    reply, then = b.step(of, at, f"p{wanted},{min(quota, allowance)}")
    kind, number, over, many, *_ = reply.wire.split(".")
    if quota > allowance and over == "0" and int(many) < wanted:
        head = f"{kind}.{number}."
        reply = b.replace(reply, wire=f"{head}2.{reply.wire[len(head) + 2:]}", shown=reply.shown.removesuffix("cut") + "out of pages")
    return reply, then


def expected(of: "o.Search", number: int, credit: int, allowance: int, room: int, doings: str, way: str = BARE) -> Told:     # type: ignore[name-defined]
    told, at, known = Told(), b.At(number, number, False, credit), number == 0
    for word in doings.split():
        if room < len(NOTICE) + len(of.text(at.number)):
            told.lines.append("not taken")
            break
        reply, then = step(of, at, allowance, word)
        told.replayed, told.tried, told.requests = told.replayed + reply.charge, told.tried + reply.new, told.requests + reply.requests
        fits = room >= len(reply.wire) + len(of.text(then.number))
        if fits or way != REFUNDING:
            allowance -= reply.new
        if not fits:
            told.withheld, told.lost = told.withheld + 1, told.lost + reply.new
        if fits or word[0] != "p" or way == PASSING:
            at = then
        sent = reply.wire if fits else NOTICE
        known, room = known or not at.missing, room - len(sent)
        told.output += sent
        told.lines.append(f"{reply.shown if fits else 'withheld'} | {reply.charge} {reply.new}")
    if known:
        told.stored = at.number
        told.output += of.text(at.number)
    told.lines += [f"{allowance} and {room} left", of.text(at.number) if known else "no text"]
    return told


# A second reader of the output, which knows none of the numbers ------------------------------------------------------------------

@dataclass
class Heard:
    answers: list[str] = field(default_factory=list)
    over: bool = False
    notices: int = 0
    ended: int = 0
    text: str = ""


def heard(output: str) -> Heard:
    numbers, told, i = output.split("."), Heard(), 0
    if numbers.pop() != "":
        fail(f"the output ends within a number: {output!r}")
    while i < len(numbers):
        kind = int(numbers[i])
        if kind == 1:
            told.text = b.written(*numbers[i:])
            break
        if kind == 2:
            many = int(numbers[i + 3])
            told.over, told.ended = numbers[i + 2] == "1", told.ended + (numbers[i + 2] == "2")
            told.answers += [",".join(numbers[j:j + 2]) for j in range(i + 4, i + 4 + 2 * many, 2)]
            i += 4 + 2 * many
        else:
            told.notices += kind == 8
            i += {3: 1, 4: 2, 5: 2, 6: 1, 7: 3, 8: 1}[kind]
    return told


# 1 and 2 ------------------------------------------------------------------------------------------------------------------------

SEEN: Final = ("exhausted", "cut", "out of pages", "there", "suspended", "out of credit", "no such number", "declined", "withheld", "not taken", "no text")


def texts(program: Path, saved: Path, print_: int) -> None:
    rng, work = random.Random(28), list[tuple[str, str, int | None]]()
    seen, filled, gained, lost, spent = dict.fromkeys(SEEN, 0), 0, 0, 0, 0
    searches = [o.search(saved, print_, query, first) for query, first in product(o.QUERIES, (0, 3))]
    for of in searches:
        end = len(of.made)
        for number, (one, other) in product(sorted({0, min(9, end), end // 2, end - 1, end, end + 1, 10 ** 12}), PAIRS):
            near, length = min(number, end), len(of.text(number))
            for credit in sorted({max(near - 1, 0), 2 * near, HUGE}):
                policy = rng.choice(("-", str(of.first)))
                doings = b.random_events(rng, end, one, other, 8)
                if rng.randrange(3):
                    doings = f"w9999 {doings}"
                rest = f"{one} 90 {policy} {v.words(of.query)} {of.text(number)} {doings}"
                most = expected(of, number, credit, HUGE, HUGE, doings)
                need = len(most.output)
                for allowance, room in {(a, r) for a in (0, 1, rng.randrange(2, 12), max(most.tried - 1, 0), most.tried, HUGE) for r in (length + rng.randrange(3), length + rng.randrange(3, 40), need - 1, need + 2)
                                        if r >= length}:
                    want = expected(of, number, credit, allowance, room, doings)
                    if len(want.output) > room or want.replayed > credit or want.tried > allowance:
                        fail(f"the model spends too much: {want}")
                    filled += len(want.output) == room
                    gained += want.stored is not None and len(str(want.stored)) > len(str(number))
                    lost += want.lost > 0
                    spent += want.lost > 0 and want.tried == allowance
                    head = f"{credit} {allowance} {room} {rest}"
                    work += [(f"{PEOPLE} {head}", want.people(), None), (f"{BARE} {head}", want.output, room)]
                    if allowance == HUGE:
                        if (old := b.expected(of, number, credit, room, doings).output) != want.output:
                            fail("with much allowance the model isn't CA27I's")
                        work.append((f"{ROOM_ONLY} {head}", old, room))
                    for what in seen:
                        seen[what] += what in want.people()

    def compare(item: tuple[str, str, int | None]) -> None:
        asked, want, room = item
        if (got := v.ran(program, [asked])) != want:
            fail(f"{asked}: prints {got!r}; expected {want!r}")
        if room is not None and len(got) > room:
            fail(f"{asked}: prints {len(got)} symbols")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    if min(*seen.values(), gained, filled, lost, spent) < 50:
        fail(f"the texts hardly reach some case: {seen}, {gained}, {filled}, {lost}, {spent}")
    print(f"texts: {len(work)} runs printed what is expected, and none of the bare ones more than its room; runs that show each case: {seen}")
    print(f"in {lost} a withheld page did some work, in {spent} of these the whole allowance was used; in {filled} the last symbol of the room was, and in {gained} the number gained a digit")


# 3 ------------------------------------------------------------------------------------------------------------------------------

PAGE: Final = re.compile(r"^((?:\d+,\d+ )*)\| \d+ (cut|exhausted|out of pages) \| \d+ \d+$")


def slices(program: Path, saved: Path, print_: int) -> None:
    rng, openings, notices, ended, chains, lost = random.Random(29), 0, 0, 0, 0, 0
    for query, first, (one, other), extra in product(o.QUERIES, (0, 3), PAIRS, (14, 25, 60)):
        of = o.search(saved, print_, query, first)
        every = [a for made in of.made for a in made]
        for way in (BARE, PASSING):
            text, answers = of.text(0), list[str]()
            for _ in range(10 ** 4):
                room, allowance = len(text) + extra + rng.randrange(6), rng.randrange(1, 60)
                doings = " ".join(["w9999", f"p{rng.randrange(1, 9)},{rng.randrange(1, 40)}", other, "w9999", "p1,7", "p1,9999"])
                shown = v.ran(program, [f"{way} {HUGE} {allowance} {room} {one} 90 {first} {v.words(query)} {text} {doings}"])
                if way == BARE:
                    if len(shown) > room:
                        fail(f"{len(shown)} symbols are printed into a room of {room}")
                    told = heard(shown)
                    openings, notices, ended = openings + 1, notices + told.notices, ended + told.ended
                else:
                    told, *_, last = Heard(), *shown.splitlines()
                    for page in filter(None, map(PAGE.match, shown.splitlines())):
                        told.answers, told.over = told.answers + page[1].split(), page[2] == "exhausted"
                    told.text = "" if last == "no text" else last
                    told.over |= f".{len(of.made)}." in told.text and told.text == of.text(len(of.made))
                answers += told.answers
                if told.over or not told.text:
                    break
                text = told.text
            if way == BARE and answers != every:
                fail(f"slices give other answers: {answers}")
            chains, lost = chains + (way == BARE), lost + (way == PASSING and answers != every)
    if lost < 20 or min(notices, ended) < 100:
        fail(f"the wrong client is hardly found, or little was withheld: {lost}, {notices}, {ended}")
    print(f"slices: {openings} openings, each on the text at the end of the output before, gave all answers of {chains} searches in order; {notices} notices were sent, and the allowance ended {ended} pages")
    print(f"the client that goes on after a page that wasn't sent gave others in {lost} of them")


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
        for numbers, room in product(("0 0", "20 20"), (0, 3, 4, 50)):
            want = b.written(9, REASONS.index(item[1])) if room >= 4 else ""
            if (got := v.ran(program, [f"b {numbers} {room} l {item[0]} w5 c p1,9"])) != want:
                fail(f"{item[0]} is refused in another way with {numbers} {room}: {got!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, refused))
    for _, why in refused:
        reasons[why] = reasons.get(why, 0) + 1
    if set(reasons) != set(REASONS):
        fail(f"a reason is missing: {reasons}")
    print(f"refusals: {len(refused)} texts refused with the number of Saved's reason, in 4 symbols, and in silence with less room: {reasons}")
    frame = b.written(10, len(text))
    for room in range(len(text)):
        if (got := v.ran(program, [f"b 20 20 {room} l 90 - {v.words(query)} {text} w20 p1,9"])) != (frame if room >= len(frame) else ""):
            fail(f"a room of {room}, with {len(text)} symbols needed: {got!r}")
    print(f"no room: a text of {len(text)} symbols isn't opened with any smaller room, and {frame} is sent if that fits")


# 5 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = o.search(saved, print_, (1, 5, 5, 3), 0)
    end, long, page = len(of.made), len(of.text(40)), "p9999,60"
    enough = len(expected(of, 40, 40, HUGE, HUGE, f"w99 {page}").output)
    small = next(n for n in range(10) if len(of.text(n)) < len(of.text(10)))
    gaining = f"w99 p9999,{10 - small}"
    gain = len(expected(of, small, small, HUGE, HUGE, gaining).output)
    loads = ((BARE, 40, 40, 200, enough, "a page of 60, the room just enough", f"w99 {page}"),
             (BARE, 40, 40, 200, enough - 1, "the same, one symbol less", f"w99 {page}"),
             (BARE, 40, 40, 200, enough - 1, "the same, and then a page of 5", f"w99 {page} p9999,5"),
             (BARE, 40, 40, 200, enough - 1, "the same page four times", f"w99 {page} {page} {page} {page}"),
             (REFUNDING, 40, 40, 200, enough - 1, "the same page four times", f"w99 {page} {page} {page} {page}"),
             (BARE, 40, 40, 200, long + 11, "a move that is declined, and a page of one answer", "w99 {1} p1,60"),
             (BARE, 40, 40, 200, long + 5, "the same, with room for notices only", "w99 {1} p1,60"),
             (BARE, 40, 80, 30, long + 40, "a move, and a page that the allowance ends", "w99 {1} w99 p9999,60"),
             (BARE, small, small, 200, gain - 1, f"a page from {small} to 10, one symbol too long", gaining))
    print(f"the search has {end} transitions; the text at 40 has {long} symbols, at {small} {len(of.text(small))}, and at 10 {len(of.text(10))}")
    print("what is done | withheld pages are | credit | allowance | room | symbols | replies withheld | made again | new | of withheld pages | counted by GHC | text for")
    for way, number, credit, allowance, room, what, doings in loads:
        for (one, other), policy in product(PAIRS, ("-", str(of.first))):
            done = doings.format(one, other)
            want = expected(of, number, credit, allowance, room, done, way)
            text, entries = d.profiled(program, f"{way} {credit} {allowance} {room} {one} 90 {policy} {v.words(of.query)} {of.text(number)} {done}")
            made = entries - want.requests
            if text != (want.output if way == BARE else want.people()) or made != want.replayed + want.tried or want.replayed > credit or (want.tried > allowance) != (way == REFUNDING):
                fail(f"{what}, {one}{other}: {made} transitions, {text[-300:]!r}; expected {want}")
        print(f"{what} | {'charged' if way == BARE else 'paid back (wrong)'} | {credit} | {allowance} | {room} | {len(want.output)} | {want.withheld} | {want.replayed} | {want.tried} | {want.lost} | {made} | {'none' if want.stored is None else want.stored}")
    text, entries = d.profiled(program, f"b 99 99 {long - 1} l 90 - {v.words(of.query)} {of.text(40)} w99 p1,9")
    if entries:
        fail(f"a text that has no room starts a search: {text!r}, {entries}")
    print("a text longer than the room: no transition")


def large(saved: Path, print_: int) -> tuple[int, str, str]:
    query = (1, 120, 120, 60)
    number = int(v.ran(saved, [f"n l {v.words(query)} 0 p8,999999"]).split("|")[1].split()[0])
    return number, v.words(query), v.Place(print_, query, 0, number).text()


def memory(program: Path, saved: Path, print_: int) -> None:
    """A replay must not hold the search that it replaces, nor a try the one before it."""
    number, query, text = large(saved, print_)
    free, ours = (m.sampled(program, f"{way} {number} {HUGE} {HUGE} l 90 - {query} {text} w{number} p1,1", FREQUENT).live for way in (FREE, BARE))
    if ours > free + 5:
        fail(f"a replay of {number} transitions keeps {ours} MB, and with a credit alone {free}")
    few, many = (m.sampled(program, f"{BARE} {number} {HUGE} {len(text) + 500} l 90 - {query} {text} w{number} {' '.join(['p9999,2000'] * n)}", FREQUENT).live for n in (1, 60))
    if many > few + 2:
        fail(f"60 withheld pages keep {many} MB, and one {few}")
    print(f"memory: at most {ours:.1f} MB were live in a replay of {number} transitions, and with a credit alone {free:.1f}; {few:.1f} with one withheld page of 2,000, and {many:.1f} with 60")


# 6 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    number, query, text = large(saved, print_)
    pages = (("a replay, and a page of 1", "p1,1", 1), ("5,000 pages of 1", " ".join(["p1,1"] * 5000), 1), ("50 pages of 1,000", " ".join(["p9999,1000"] * 50), 1000), ("a page of 50,000", "p9999,50000", 50000))
    asked: dict[tuple[str, str, str], str] = {}
    for store, (what, doings, _) in product("lc", pages):
        rest = f"{store} 90 - {query} {text} w{number} {doings}"
        for way, client in ((FREE, "a credit alone (CA25T)"), (ROOM_ONLY, "with a room (CA27I)"), (BARE, "all three")):
            asked[what, store, client] = f"{way} {number} {10 ** 7} {10 ** 7} {rest}"
        if what.endswith("000"):
            asked[what, store, "all three, no page sent"] = f"{BARE} {number} {10 ** 7} {len(text) + 104} {rest}"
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

PROOFS: Final = ("CA28R/Right", "CA28R/Controls", "CA26H/Right", *b.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca28r"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = b.build(root, "saved", "saved-out"), b.build(root, "ca28r", "out")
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
        counts(b.build(root, "ca28r", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
