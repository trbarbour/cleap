#!/usr/bin/env python3
"""Step CA29L: other ways to make a page of a saved search, compiled (doc/trace/CA29L.md). Run by hand; the study's check covers the
Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca29l/run.py check'               # parts 1 to 4
    nix-shell agda/toolchain.nix --run 'python3 agda/ca29l/run.py measure DIRECTORY'   # part 5: raw.csv and measured.txt

The model is CA28R's (ca28r/run.py), which has the search, the credit, the allowance and the frames. What each way does beyond that is
added here: which search is left after a page that didn't fit, what is made twice, and the requests that chunks take.

1. Texts of numbers in range and past the end, all pairs of stores, some credits, allowances, rooms and chunks: each way prints what is
   expected, for people and as the bare output, whose length is then counted.
2. A search that is stored whenever its room or its allowance ends, and opened again with new ones, gives all its answers, each once.
3. No proof is compiled into the client. GHC counts, in a build without its optimiser, the transitions of both stores' searches: they
   are the two charges together. For `measuring` this has both times and each replay.
4. Live data of a page of 50,000 transitions, sent and withheld, and of one with 933 answers. Only the ways that let the old search go
   keep little.
5. Time, allocation and live data of all ways. No threshold.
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
from dataclasses import replace
from itertools import product
from pathlib import Path
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("ca28r", HERE / "ca28r" / "run.py")
assert spec and spec.loader
k = importlib.util.module_from_spec(spec)
sys.modules["ca28r"] = k
spec.loader.exec_module(k)
b, o, v, d, m = k.b, k.o, k.v, k.d, k.m     # CA27I's model, the coin searches, Saved's second implementation, counting, samples
BARE, PEOPLE, PAIRS, NOTICE, HUGE, FREQUENT = k.BARE, k.PEOPLE, k.PAIRS, k.NOTICE, k.HUGE, k.FREQUENT
WAYS: Final = {"o": "CA28R", "k": "by chunks", "r": "not kept", "c": "not kept, by chunks", "m": "measured first"}


def fail(message: str) -> NoReturn:
    sys.exit(f"ca29l: {message}")


# What is expected ---------------------------------------------------------------------------------------------------------------

def by_chunks(of: "o.Search", at: "b.At", wanted: int, quota: int, size: int) -> tuple[int, "b.At"]:     # type: ignore[name-defined]
    """How many requests it takes to make the page by pages of `size`, and where that ends."""
    requests = 0
    while True:
        reply, then = b.step(of, at, f"p{wanted},{min(quota, size)}")
        _, _, over, many, *_ = reply.wire.split(".")
        requests, wanted, quota, at = requests + 1, wanted - int(many), quota - (then.number - at.number), then
        if over == "1" or not wanted or not quota:
            return requests, at


def expected(of: "o.Search", number: int, credit: int, allowance: int, room: int, doings: str, way: str, chunk: int) -> "k.Told":     # type: ignore[name-defined]
    told, at, known = k.Told(), b.At(number, number, False, credit), number == 0
    for word in doings.split():
        if room < len(NOTICE) + len(of.text(at.number)):
            told.lines.append("not taken")
            break
        paged, dear = word[0] == "p" and not at.missing, at.credit < at.number
        back = at                                               # the search after a page that is withheld
        if way == "m" and paged and dear:
            reply, then = b.Reply(b.written(7, at.number, at.credit), f"declined {at.number} {at.credit}", 0), at
        else:
            reply, then = k.step(of, at, allowance // 2 if way == "m" else allowance, word)
        if paged and way in "kc":
            wanted, quota = map(int, word[1:].split(","))
            requests, end = by_chunks(of, at, wanted, min(quota, allowance), chunk + 1)
            if end != then:
                fail(f"chunks of {chunk + 1} end the page {word} from {at} at {end}, and not at {then}")
            reply = replace(reply, requests=requests)
        if paged and way in "rc" and not dear:
            back = replace(at, missing=at.number)
        fits = room >= len(reply.wire) + len(of.text(then.number))
        if paged and way == "m" and not dear:
            back, then = replace(at, credit=at.credit - at.number), replace(then, credit=at.credit - at.number)
            reply = replace(reply, charge=at.number, new=reply.new * (1 + fits), requests=(at.number > 0) + 1 + fits)
        told.replayed, told.tried, told.requests = told.replayed + reply.charge, told.tried + reply.new, told.requests + reply.requests
        allowance -= reply.new
        if not fits:
            told.withheld, told.lost = told.withheld + 1, told.lost + reply.new
        at = then if fits or word[0] != "p" else back
        sent = reply.wire if fits else NOTICE
        known, room = known or not at.missing, room - len(sent)
        told.output += sent
        told.lines.append(f"{reply.shown if fits else 'withheld'} | {reply.charge} {reply.new}")
    if known:
        told.stored = at.number
        told.output += of.text(at.number)
    told.lines += [f"{allowance} and {room} left", of.text(at.number) if known else "no text"]
    return told


# 1 ------------------------------------------------------------------------------------------------------------------------------

def texts(program: Path, saved: Path, print_: int) -> None:
    rng, work = random.Random(29), list[tuple[str, str, int | None]]()
    seen = {way: dict.fromkeys((*k.SEEN,), 0) for way in WAYS}
    withheld, other, shrunk, filled = dict.fromkeys(WAYS, 0), dict.fromkeys(WAYS, 0), 0, 0
    searches = [o.search(saved, print_, query, first) for query, first in product(o.QUERIES, (0, 3))]
    for of in searches:
        end = len(of.made)
        for number, (one, another) in product(sorted({0, min(9, end), end // 2, end - 1, end, end + 1, 10 ** 12}), PAIRS):
            near, length = min(number, end), len(of.text(number))
            for credit in sorted({max(near - 1, 0), 2 * near, 2 * near + rng.randrange(2 * end + 1), HUGE}):
                doings = b.random_events(rng, end, one, another, 8)
                if rng.randrange(4):
                    doings = f"w9999 {doings}"
                rest = f"{one} 90 {rng.choice(('-', str(of.first)))} {v.words(of.query)} {of.text(number)} {doings}"
                most = expected(of, number, credit, HUGE, HUGE, doings, "o", 0)
                need = len(most.output)
                limits = [(a, r) for a in (1, rng.randrange(2, 12), max(most.tried - 1, 0), 2 * most.tried, HUGE) for r in (length + rng.randrange(3, 40), need - 1, need + 2) if r >= length]
                for allowance, room in rng.sample(limits, min(4, len(limits))):
                    chunk = rng.choice((0, 1, 4, 16))
                    first = expected(of, number, credit, allowance, room, doings, "o", 0)
                    if first != k.expected(of, number, credit, allowance, room, doings):
                        fail("the model of CA28R's way isn't CA28R's model")
                    for way in WAYS:
                        want = expected(of, number, credit, allowance, room, doings, way, chunk)
                        if len(want.output) > room or want.replayed > credit or want.tried > allowance:
                            fail(f"the model spends too much: {want}")
                        if way == "k" and want.lines != first.lines:
                            fail("the model of chunks differs")
                        other[way] += want.lines != first.lines
                        withheld[way] += want.lost > 0
                        filled += len(want.output) == room
                        head = f"{way} {chunk} {credit} {allowance} {room} {rest}"
                        work += [(f"{PEOPLE} {head}", want.people(), None), (f"{BARE} {head}", want.output, room)]
                        for what in seen[way]:
                            seen[way][what] += what in want.people()
        shrunk += sum(len(of.text(n + 1)) < len(of.text(n)) for n in range(end))

    def compare(item: tuple[str, str, int | None]) -> None:
        asked, want, room = item
        if (got := v.ran(program, [asked])) != want:
            fail(f"{asked}: prints {got!r}; expected {want!r}")
        if room is not None and len(got) > room:
            fail(f"{asked}: prints {len(got)} symbols")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, work))
    least = min(n for way in WAYS for n in seen[way].values())
    if min(least, *withheld.values(), other["r"], other["m"], filled) < 40:
        fail(f"the texts hardly reach some case: {seen}, {withheld}, {other}, {filled}")
    print(f"texts: {len(work)} runs printed what is expected, and none of the bare ones more than its room; the last symbol of it was used in {filled}")
    for way, name in WAYS.items():
        print(f"  {name}: {withheld[way]} withhold a page that did some work; {other[way]} say something else than CA28R's session; runs that show each case: {seen[way]}")
    print(f"in these searches there are {shrunk} numbers whose text is longer than the next one's")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def slices(program: Path, saved: Path, print_: int) -> None:
    rng = random.Random(30)
    for way in "rcm":
        openings = notices = ended = chains = 0
        for query, first, (one, other), extra in product(o.QUERIES, (0, 3), PAIRS, (14, 25, 60)):
            of = o.search(saved, print_, query, first)
            text, answers = of.text(0), list[str]()
            for _ in range(10 ** 4):
                room, allowance = len(text) + extra + rng.randrange(6), rng.randrange(1, 60)
                doings = f"w9999 p{rng.randrange(1, 9)},{rng.randrange(1, 40)} {other} w9999 p1,7 w9999 p1,9999"
                shown = v.ran(program, [f"{BARE} {way} {rng.randrange(9)} {HUGE} {allowance} {room} {one} 90 {first} {v.words(query)} {text} {doings}"])
                if len(shown) > room:
                    fail(f"{len(shown)} symbols are printed into a room of {room}")
                told = k.heard(shown)
                openings, notices, ended, answers = openings + 1, notices + told.notices, ended + told.ended, answers + told.answers
                if told.over or not told.text:
                    break
                text = told.text
            if answers != [a for made in of.made for a in made]:
                fail(f"slices give other answers: {answers}")
            chains += 1
        if min(notices, ended) < 100:
            fail(f"little was withheld: {notices}, {ended}")
        print(f"slices, {WAYS[way]}: {openings} openings, each on the text at the end of the output before, gave all answers of {chains} searches in order; {notices} notices were sent, and the allowance ended {ended} pages")


# 3 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = o.search(saved, print_, (1, 5, 5, 3), 0)
    page = "p9999,60"
    enough = len(expected(of, 40, HUGE, HUGE, HUGE, f"w99 {page}", "o", 0).output)
    loads = ((enough, 200, "a page of 60, the room just enough", f"w99 {page}"),
             (enough - 1, 200, "the same, one symbol less", f"w99 {page}"),
             (enough - 1, 200, "the same, a replay, and a page of 5", f"w99 {page} w99 p9999,5"),
             (enough - 1, 90, "the allowance is 90", f"w99 {page}"))
    print("what is done | way | credit | allowance | room | symbols | replies withheld | made again | new | requests | counted by GHC")
    for room, allowance, what, doings in loads:
        for way, name in WAYS.items():
            for one, _ in PAIRS:
                want = expected(of, 40, 200, allowance, room, doings, way, 6)
                text, entries = d.profiled(program, f"{BARE} {way} 6 200 {allowance} {room} {one} 90 - {v.words(of.query)} {of.text(40)} {doings}")
                made = entries - want.requests
                if text != want.output or made != want.replayed + want.tried:
                    fail(f"{what}, {name}, {one}: {made} transitions, {text[-300:]!r}; expected {want}")
            print(f"{what} | {name} | 200 | {allowance} | {room} | {len(want.output)} | {want.withheld} | {want.replayed} | {want.tried} | {want.requests} | {made}")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def requests(saved: Path, print_: int) -> tuple[int, dict[tuple[str, str, str], str]]:
    """What is measured: pages from one large number on, in both stores and all ways."""
    number, query, text = k.large(saved, print_)
    loads = (("10 pages of 1,000", " ".join(["p9999,1000"] * 10), HUGE),
             ("a page of 50,000", "p9999,50000", HUGE),
             ("the same, withheld", "p9999,50000", len(text) + 30),
             ("the same, withheld, and a page of 1", f"p9999,50000 w{number} p1,1", len(text) + 30))
    return number, {(what, store, way): f"{BARE} {way} 999 {20 * number} 1000000 {room} {store} 90 - {query} {text} w{number} {doings}"
                    for what, doings, room in loads for store in "lc" for way in WAYS}


def memory(program: Path, saved: Path, print_: int) -> None:
    _, asked = requests(saved, print_)
    for what in ("a page of 50,000", "the same, withheld"):
        for store in "lc":
            live = {way: m.sampled(program, asked[what, store, way], FREQUENT).live for way in WAYS}
            if min(live["o"], live["k"]) < 50 or max(live["r"], live["c"], live["m"]) > 8:
                fail(f"{what}, {store}: other amounts of live data than are reported: {live}")
            print(f"memory, {what}, {store}: " + ", ".join(f"{name} {live[way]:.1f} MB" for way, name in WAYS.items()))
    query = (2, 60, 60, 30)
    text = v.Place(print_, query, 0, 0).text()
    asked = {(way, room): f"{BARE} {way} 999 0 1000000 {room} l 90 - {v.words(query)} {text} p9999,50000" for way in WAYS for room in (HUGE, len(text) + 30)}
    samples = {key: m.sampled(program, line, FREQUENT) for key, line in asked.items()}
    for (way, room), sample in samples.items():
        if sample.output.startswith("2.50000.0.933.") != (room == HUGE) or (sample.live < 20) != (way in "rcm"):
            fail(f"a page with 933 answers, {WAYS[way]}: {sample.live} MB, {sample.output[:40]}")
    print("memory, 50,000 transitions with 933 answers, sent and withheld, l: " + ", ".join(f"{name} {samples[way, HUGE].live:.1f} and {samples[way, len(text) + 30].live:.1f} MB" for way, name in WAYS.items()))


# 5 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    number, asked = requests(saved, print_)
    times: dict[tuple[str, str, str], list[float]] = {key: [] for key in asked}
    allocated, rows = dict[tuple[str, str, str], float](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            allocated[key] = sample.allocated
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"the number is {number}; the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f}); each run has a replay first; chunks are of 1,000",
             "what is done | store | way | median ms (least to most) | allocated MB | most live MB"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], FREQUENT).live
        what, store, way = key
        lines.append(f"{what} | {store} | {WAYS[way]} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.1f}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("what is done", "store", "way", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA29L/Right", "CA29L/Controls", *k.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca29l"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = b.build(root, "saved", "saved-out"), b.build(root, "ca29l", "out")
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
        memory(program, saved, print_)
        counts(b.build(root, "ca29l", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
