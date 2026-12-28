#!/usr/bin/env python3
"""Step CA31M: saved searches whose small pages come between large ones, at a desk that adds the number instead of working out a third part,
compiled (doc/trace/CA31M.md). Run by hand; the study's check covers the Agda files only.

    nix-shell agda/toolchain.nix --run 'python3 agda/ca31m/run.py check'               # parts 1 to 5
    nix-shell agda/toolchain.nix --run 'python3 agda/ca31m/run.py measure DIRECTORY'   # part 6: raw.csv and measured.txt

What is expected comes from the models of ca30m/run.py (what is said) and ca30s/run.py (all sums, each by a scan of all searches).

1. Callers with three to five stored searches: they are opened and replayed, small pages go round, and there are large pages of one of them.
   The credit is around the number of that search, one less included, and the rooms are around what the long page needs. Also the
   callers of ca30s/run.py. The client prints what is expected, for both ways to deal with a lack of credit, and so does CA30S's desk.
   The desks that are wrong on purpose print something else.
2. Three searches are saved whenever the room or the commands end, and opened again by a new process: all answers come, each once.
3. No proof is compiled into the client.
4. GHC counts, in a build without its optimiser, how often the part of one search is worked out, and the transitions.
5. How often a growing number has a page declined, when the credit is fixed.
6. Time, allocation and live data beside CA30S's desk. No threshold.
Needs `agda` of the study's pin on the PATH, and works on a copy.
"""
import csv
import importlib.util
import random
import shutil
import statistics
import sys
import tempfile
from collections.abc import Iterable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from functools import cache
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


j: Final = loaded("ca30s")                  # the desk that works out a third part, with a model of the sums
p, k, counted = j.p, j.k, j.counted
b, i, v, m = k.b, k.i, k.v, k.m
Open, Tell, Text, Close, Limits = k.Open, k.Tell, k.Text, k.Close, k.Limits
PAIRS: Final = k.PAIRS
HUGE: Final = k.HUGE
KEEPING, DECLINING = j.KEEPING, j.DECLINING     # the letters are the same, with CA30S's desk where that file has CA30M's
TWICE, ONTO_REST = "xy"
v.Place.text = cache(v.Place.text)           # the models ask for the same texts again and again
ALL: Final = "p9999,9999"


def fail(message: str) -> NoReturn:
    sys.exit(f"ca31m: {message}")


# 1 ------------------------------------------------------------------------------------------------------------------------------

CALLERS: Final = 150


def mixed(rng: random.Random, searches: list["i.Search"], pair: tuple[str, str]) -> tuple[list["i.Command"], list[int], int]:         # type: ignore[name-defined]
    """The commands, where the long pages stand, and what the openings need."""
    long = [of for of in searches if len(of.made) > 9]
    some = [rng.choice(long) for _ in range(rng.randrange(3, 6))]
    numbers = [rng.randrange(1, len(of.made)) for of in some]
    commands: list["i.Command"] = [Open(of, of.text(at), store=rng.choice(pair)) for of, at in zip(some, numbers, strict=True)]          # type: ignore[name-defined]
    commands += [Tell(n, "w9999") for n in range(len(some))]
    where = list[int]()
    def small() -> list["i.Command"]:           # type: ignore[name-defined]
        return [Tell(n % len(some), f"p1,{rng.randrange(1, 6)}") for n in range(rng.randrange(2, 9))]
    for n in range(rng.randrange(1, 3)):
        # The first long page is mostly of the search that is furthest on, so that its number decides.
        large = numbers.index(max(numbers)) if n == 0 and rng.random() < 0.8 else rng.randrange(len(some))
        commands += small()
        where.append(len(commands))
        commands += [Tell(large, ALL), *([Tell(large, ALL)] if rng.random() < 0.3 else []), *([Tell(large, "w9999"), Tell(large, ALL)] if rng.random() < 0.6 else [])]
    return [*commands, *small(), Text(0)], where, sum(numbers)


def numbers_to(commands: list["i.Command"], at: int) -> list[int]:             # type: ignore[name-defined]
    """Where the search of each page up to that one is, when nothing is short."""
    desk, numbers = k.Desk(HUGE, HUGE, HUGE, 99), list[int]()
    for c in commands[:at + 1]:
        if isinstance(c, Tell) and c.event[0] == "p":
            numbers.append(desk.find(c.place).number)
        desk = k.one(c, desk).desk
    return numbers


def callers(program: Path, saved: Path, print_: int) -> None:
    rng = random.Random(41)
    searches = [i.search(saved, print_, query, first) for query, first in product(i.QUERIES, (0, 3))]
    work, wrong = set[tuple[str, str]](), {TWICE: set[tuple[str, str]](), ONTO_REST: set[tuple[str, str]]()}
    seen = dict.fromkeys(("a page not sent and its search replayed", "kept", "declined", "the notice is the last reply", "a page not sent, twice", "sent where one symbol less is too few",
                          "covered, and with one credit less not"), 0)
    pairs = 0

    def ask(limits: "k.Limits", commands: list["i.Command"]) -> dict["j.Way", "p.Told"]:                # type: ignore[name-defined]
        nonlocal pairs
        heard = {}
        for way in (KEEPING, DECLINING):
            told, now = p.expected(way.model, limits, commands), j.books(way, limits, commands)
            if told.output != now.output or told.back != now.back:
                fail(f"the models differ: {told.output}, {now.output}")
            work.update({(k.request(way.bare, limits, commands), now.output), (k.request(way.people, limits, commands), told.people),
                         (k.request(way.scanning, limits, commands), now.output), (k.request(way.sums, limits, commands), j.printed(now.sums))})
            pairs += len(now.sums)
            seen["kept"] += told.kept > 0
            seen["declined"] += told.declined > 0
            seen["a page not sent, twice"] += told.back > 1
            heard[way] = told
            if way is KEEPING and now.back:
                wrong[TWICE].add((k.request(TWICE, limits, commands), j.printed(now.sums)))
                wrong[ONTO_REST].add((k.request(ONTO_REST, limits, commands), now.output))
        return heard

    for n in range(CALLERS):
        commands, where, opened = mixed(rng, searches, PAIRS[n % 4])
        at = where[0]
        *others, number = numbers_to(commands, at)
        decides = max(others, default=0) < number           # all pages before the long one are paid with one credit less
        # The room that the long page needs, and one symbol less, when the commands end right after it and when they go on.
        for most in (at + 1, 10 ** 6):
            need = len(k.expected(Limits(most=at + 1), commands).output)
            for room, credit in product((need, need - 1), (opened + number, opened + number - 1, opened + rng.randrange(3 * number + 1), HUGE)):
                told = ask(Limits(credit, room=room, most=most), commands)
                back = told[DECLINING].back > 0
                seen["a page not sent and its search replayed"] += back and told[DECLINING].replayed > told[DECLINING].late
                if decides and most == at + 1 and credit == opened + number:
                    if back != (room == need - 1):
                        fail(f"at the number, with room for {room} of {need}: {told[DECLINING].people}")
                    seen["the notice is the last reply" if back else "sent where one symbol less is too few"] += 1
                if decides and most == at + 1 and credit == opened + number - 1 and room == need - 1:
                    if told[KEEPING].back or not told[KEEPING].kept or not told[DECLINING].declined:
                        fail(f"with one credit less: {told[KEEPING].people}")
                    seen["covered, and with one credit less not"] += 1
        commands = p.goes_on(rng, (i.caller if n % 3 == 0 else k.busy)(rng, searches, PAIRS[n % 4]))
        free = k.expected(Limits(), commands)
        limits = Limits(sum(int(line.split()[2]) for line in free.lines if line.startswith("opened")) + rng.randrange(60), most=rng.choice((99, rng.randrange(len(commands) + 1))), slots=rng.choice((99, 2)))
        need = len(k.expected(limits, commands).output)
        for room in (rng.randrange(need // 2, need + 1), need):
            ask(replace(limits, room=room), commands)

    def differs(item: tuple[str, str]) -> bool:
        return v.ran(program, [item[0]]) != item[1]

    def compare(item: tuple[str, str]) -> None:
        if differs(item):
            fail(f"{item[0]}: prints {v.ran(program, [item[0]])!r}; expected {item[1]!r}")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(compare, sorted(work)))
        other = {way: sum(pool.map(differs, sorted(asked))) for way, asked in wrong.items()}
    if min(seen.values()) < 20 or other[TWICE] < 100 or other[ONTO_REST] < 5:
        fail(f"the callers hardly reach some case: {seen}, {other}")
    print(f"callers: {len(work)} runs printed what is expected, and {pairs} pairs of sums were those of a scan; runs that show each case: {seen}")
    print(f"the wrong desks: of {len(wrong[TWICE])} runs with a page after which the search has to be replayed, {other[TWICE]} had other sums if the number is added twice (the others are at 0), "
          f"and {other[ONTO_REST]} sent something else if the last frame of that search is forgotten")


# 2 ------------------------------------------------------------------------------------------------------------------------------

def slices(program: Path, saved: Path, print_: int) -> None:
    """As in ca30m/run.py, with three searches, small pages in turn, and a long page of one of them."""
    rng, runs, notices, declined, chains = random.Random(42), 0, 0, 0, 0
    for way, pair, shift in product((KEEPING, DECLINING), PAIRS, range(4)):
        three = [i.search(saved, print_, (i.QUERIES[2:] * 2)[(shift + n) % 6], (0, 3, 0)[n]) for n in range(3)]
        texts, answers, over = [of.text(0) for of in three], [list[str]() for _ in three], [False] * 3
        for _ in range(10 ** 4):
            commands: list[i.Command] = [Open(of, text, store=pair[n % 2]) for n, (of, text) in enumerate(zip(three, texts, strict=True))]          # type: ignore[name-defined]
            commands += [Tell(n, "w9999") for n in range(3)]
            commands += [Tell(n % 3, f"p1,{rng.randrange(1, 6)}") for n in range(rng.randrange(2, 8))]
            large = rng.randrange(3)
            commands += [Tell(large, f"p{rng.randrange(1, 8)},9999"), Tell(large, "w9999"), *(Tell((large + n) % 3, "p1,5") for n in range(3)), Text(0)]
            room = 100 + sum(map(len, texts)) + rng.randrange(60)
            opened = sum(int(o[2]) for o in k.heard(v.ran(program, [k.request(way.bare, Limits(), commands[:3])])) if o[0] == "14")
            shown = v.ran(program, [k.request(way.bare, Limits(opened + rng.randrange(2 * opened + 1), room=room, most=len(commands) - rng.randrange(1, 6)), commands)])
            frames = k.heard(shown)
            if len(shown) > room:
                fail(f"{len(shown)} symbols are printed into a room of {room}")
            runs += 1
            end = next(n for n, frame in enumerate(frames) if frame[0] in ("19", "20"))
            for command, frame in zip(commands, frames[:end]):
                notices += frame[0] == "8"
                declined += frame[0] == "7"
                if frame[0] == "2":
                    answers[command.place] += [",".join(frame[n:n + 2]) for n in range(4, len(frame), 2)]
                    over[command.place] = frame[2] == "1"
            if [(frame[0], frame[1]) for frame in frames[end + 1:]] != [("21", "2"), ("21", "1"), ("21", "0")]:
                fail(f"the last frames aren't those of all three searches: {shown!r}")
            texts = [frame[2] for frame in reversed(frames[end + 1:])]
            if all(over):
                break
        if answers != [[a for made in of.made for a in made] for of in three]:
            fail(f"slices give other answers: {answers}")
        chains += 1
    if min(notices, declined) < 100:
        fail(f"little was withheld or declined: {notices}, {declined}")
    print(f"slices: {runs} runs, each from the last frames of the one before, gave all answers of three searches in {chains} chains, each once; {notices} notices were sent, and {declined} pages declined")


# 4 ------------------------------------------------------------------------------------------------------------------------------

def counts(program: Path, saved: Path, print_: int) -> None:
    of = i.search(saved, print_, (1, 5, 5, 3), 0)
    print("open searches, and commands | desk | parts worked out | made again | new | transitions that GHC counted")
    for open_ in (1, 4, 16):
        opening = [c for n in range(open_) for c in (Open(of, of.text(20), store="lc"[n % 2]), Tell(n, "w20"))]
        # The long page is one symbol too long, and its search is replayed. The last one isn't sent either, and is replayed at the end.
        asked = [*opening, *[Tell(n % open_, "p1,1") for n in range(16)], Tell(0, "p99,60"), Tell(0, "w99"), Close(open_ - 1), Tell(0, "p99,60"), Text(0)]
        roomy = Limits(most=len(asked) - 1)
        backs = 2 if open_ > 1 else 1
        room = next(r for r in range(len(k.expected(roomy, asked).output), 0, -1) if j.books(KEEPING, replace(roomy, room=r), asked).back == backs)
        limits = replace(roomy, room=room)
        told, now = p.expected(p.KEEPING, limits, asked), j.books(KEEPING, limits, asked)
        pages = now.back + sum(frame[0] == "2" for frame in k.heard(told.output))         # of a ready search, each with a third part there
        for desk, way, parts_then in (("CA30S", KEEPING.scanning, now.parts), ("here", KEEPING.bare, now.parts - pages)):
            text, count = counted(program, k.request(way, limits, asked))
            parts, made = count("for-one", r"CA29K\.Room"), b.profiled(program, k.request(way, limits, asked))[1] - told.requests
            if text != told.output or parts != parts_then or made != told.replayed + told.new:
                fail(f"{open_} open, {desk}: {parts} parts, {made} transitions; expected {parts_then}, {told.replayed + told.new}")
            print(f"{open_}, {len(asked) - 1} | {desk} | {parts} | {told.replayed} | {told.new} | {made}")


# 5 ------------------------------------------------------------------------------------------------------------------------------

def outgrown(program: Path, saved: Path, print_: int) -> None:
    """Three searches go on in turn from a tenth of their length, each until it is over or a page of it is declined."""
    of = i.search(saved, print_, (1, 5, 5, 3), 0)
    end = len(of.made)
    start = end // 10
    print(f"three searches of {end} transitions, opened at {start}; what is free beside their replays | transitions in a page | pages sent | of so many | reached")
    for part, size in product((10, 25, 50, 75, 100), (1, 10, 50)):
        free, at, live, sent, stopped = end * part // 100, [start] * 3, {0, 1, 2}, 0, 0
        commands = [*(Open(of, of.text(start)) for _ in range(3)), *(Tell(n, "w9999") for n in range(3))]
        while live:
            for n in sorted(live):
                commands.append(Tell(n, f"p9999,{size}"))
                if at[n] > free:
                    stopped += 1
                    live.discard(n)
                else:
                    sent, at[n] = sent + 1, min(end, at[n] + size)
                    if at[n] == end:
                        live.discard(n)
        kinds = [frame[0] for frame in k.heard(v.ran(program, [k.request(DECLINING.bare, Limits(3 * start + free), commands)]))[6:]]
        if (kinds.count("2"), kinds.count("7"), len(kinds)) != (sent, stopped, sent + stopped):
            fail(f"{part}, {size}: {kinds.count('2')} pages sent and {kinds.count('7')} declined; expected {sent}, {stopped}")
        print(f"{free} ({part}%) | {size} | {sent} | {3 * -(-(end - start) // size)} | {min(at)}")


# 6 ------------------------------------------------------------------------------------------------------------------------------

ROUNDS: Final = 7
DESKS: Final = {"CA30S": KEEPING.scanning, "here": KEEPING.bare}


def loads(of: "i.Search", store: str, number: int) -> dict[str, tuple["k.Limits", list["i.Command"]]]:         # type: ignore[name-defined]
    def opened(n: int) -> list["i.Command"]:            # type: ignore[name-defined]
        return [c for name in range(n) for c in (Open(of, of.text(100), store=store), Tell(name, "w100"))]
    def small(names: Iterable[int], times: int) -> list["i.Command"]:             # type: ignore[name-defined]
        return [Tell(name, "p1,1") for _ in range(times) for name in names]
    large, again = Tell(0, "p99999,50000"), Tell(0, f"w{number}")
    unsent = p.loads(number, of.text(number), store, of)["a page of 50,000, not sent, and the end"]
    eight = [Open(of, of.text(number), store=store), again, *(c for name in range(1, 8) for c in (Open(of, of.text(100), store=store), Tell(name, "w100")))]
    turns = [*small(range(8), 60), large, *small(range(8), 60), large, *small(range(8), 60)]
    return {"one open, and 1,000 pages of 1": (Limits(), [*opened(1), *small((0,), 1000)]),
            "100 open, and 1,000 pages of 1": (Limits(), [*opened(100), *small(range(100), 10)]),
            "a page of 50,000 that isn't sent, and the end": (unsent.limits, unsent.commands),
            "eight open, small pages in turn, and two of 50,000 between them": (Limits(), [*eight, *turns])}


def measure(program: Path, saved: Path, print_: int, target: Path) -> None:
    target.mkdir(parents=True, exist_ok=True)
    of, number = i.Search(k.QUERY, 0, print_, ()), k.q.number_of(saved, "p8,999999")         # the model isn't run here
    asked = {(name, what, desk): k.request(way, limits, commands) for store, name in (("l", "lists"), ("c", "compressed")) for what, (limits, commands) in loads(of, store, number).items() for desk, way in DESKS.items()}
    times: dict[tuple[str, str, str], list[float]] = {key: [] for key in asked}
    allocated, outputs, rows = dict[tuple[str, str, str], float](), dict[tuple[str, str, str], str](), []
    for round_ in range(ROUNDS + 1):                    # the first is a warm-up
        for key in list(asked)[::1 if round_ % 2 else -1]:
            sample = m.sampled(program, asked[key])
            allocated[key], outputs[key] = sample.allocated, sample.output
            rows.append((*key, round_, f"{1000 * sample.elapsed:.2f}", f"{1000 * sample.cpu:.2f}", f"{sample.allocated:.3f}"))
            if round_:
                times[key].append(1000 * sample.elapsed)
    for (name, what, desk), output in outputs.items():
        if output != outputs[name, what, "here"]:
            fail(f"{name}, {what}: the desks print different things")
    start = [1000 * m.sampled(program, "x").elapsed for _ in range(ROUNDS)]
    lines = [f"the start of a process takes {statistics.median(start):.0f} ms ({min(start):.0f} to {max(start):.0f})",
             "stores | what is done | desk | median ms (least to most) | allocated MB | most live MB | symbols sent"]
    for key, t in times.items():
        live = m.sampled(program, asked[key], j.FREQUENT if allocated[key] < 1000 else j.SELDOM).live
        lines.append(f"{' | '.join(key)} | {statistics.median(t):.0f} ({min(t):.0f} to {max(t):.0f}) | {allocated[key]:.1f} | {live:.2f} | {len(outputs[key])}")
    with (target / "raw.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("stores", "what is done", "desk", "round (0 is the warm-up)", "elapsed ms", "cpu ms", "allocated MB"))
        writer.writerows(rows)
    (target / "measured.txt").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))


# -------------------------------------------------------------------------------------------------------------------------------

PROOFS: Final = ("CA31M/Right", "CA31M/Controls", *j.PROOFS)


def main() -> None:
    if sys.argv[1:] != ["check"] and not (len(sys.argv) == 3 and sys.argv[1] == "measure"):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as name:
        root = Path(name)
        for part in ("src", "clients", "saved", "ca31m"):
            shutil.copytree(HERE / part, root / part, ignore=shutil.ignore_patterns("_build", "__pycache__"))
        saved, program = b.build(root, "saved", "saved-out"), b.build(root, "ca31m", "out")
        print_ = v.print_of(saved)
        if sys.argv[1] == "measure":
            measure(program, saved, print_, Path(sys.argv[2]))
            return
        code = root / "out" / "MAlonzo" / "Code"
        if proofs := [x for x in PROOFS if (code / x).exists() or (code / f"{x}.hs").exists()]:
            fail(f"proofs are compiled into the client: {proofs}")
        print("no proof is compiled into the client")
        outgrown(program, saved, print_)
        slices(program, saved, print_)
        callers(program, saved, print_)
        counts(b.build(root, "ca31m", "counted", "-O0", "-prof", "-fprof-auto-top"), saved, print_)


if __name__ == "__main__":
    main()
